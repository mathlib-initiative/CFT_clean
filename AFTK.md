# AFTK — field notes and a comparison with the dashboard

**What this is.** Notes from a first day with [`aftk`](https://github.com/mathlib-initiative/aftk)
(`ed58892`, 2026-08-21; 3.7 k lines of Lean: `Dependency.lean` 683, `TechDebt.lean` 699,
`Server.lean` 2338), run against this repository at `bb682550`/`v4.34.0-rc2`, and a side-by-side
with our own tracker (`dashboard/generate.py`). Everything below was measured here, on a 16-core /
30 GB machine; commands are given verbatim so they can be re-run.

**One-paragraph verdict.** aftk is three tools in one binary: a *semantic* technical-debt scanner
(elaborator info trees, not regexes), a *declaration-level* dependency oracle (`deps`/`rdeps`), and
a persistent Lean worker daemon (`diagnostics`/`goals`/`probe`) that makes proof experiments cost
~1 s instead of a cold elaboration. Against the dashboard it agrees at *position level* on 443 of
446 transparency flags, 22/22 heartbeat overrides, 7/7 recursion-depth overrides and 2/2 `sorry`s;
the disagreements are two scanner bugs (one ours — fixed — one theirs) and one module aftk cannot
elaborate. The dashboard still does five things aftk does not (scope, declaration attribution,
dependency level, annotations, trend), and aftk does one thing the dashboard cannot and should
adopt: a **real blast radius** — 64 of our 404 flagged declarations have *no dependents at all*.

---

## 1. Setup

```toml
[[require]]
name = "aftk"
git = "https://github.com/mathlib-initiative/aftk"
rev = "main"
```

`lake exe aftk --help` builds the executable on first use (a few minutes; `supportInterpreter`).
Run every command from the project root — aftk discovers the Lake workspace from the cwd
(`Server.findProjectRoot`) and puts daemon state in `.lake/aftk/`.

## 2. Commands, as actually run

### `tech-debt` — semantic marker scan

```bash
lake exe aftk tech-debt --all-markers --jsonl module CFT.Foundations.Tate
lake exe aftk tech-debt --markers backwardOption,erw,sorry library CFT     # see §3 before using this
```

Output: one finding per line, `<file>:<line>:<col>\t<kind>\t<description>` or JSON with a 1-based
start/end range. Markers must be selected explicitly (`--markers` or `--all-markers`). 22 kinds; the
ones that matter here are `backwardOption` (any `backward.*` option, so `respectTransparency` *and*
`defeqAttrib.useBackward`), `maxHeartbeats` (which also covers `synthInstance.maxHeartbeats`),
`maxRecDepth`, `erw`, `sorry`. It finds `set_option` in all three syntactic positions — command,
term, tactic — including the `… in` wrappers, because it walks `CommandInfo`/`TacticInfo`/`TermInfo`
nodes rather than lines.

**Cost, per module, fresh process (155 modules):** min 5 s, median 7 s, p90 22 s, max 96 s
(`AcyclicResolution`); 2 119 s of CPU total, **13 min wall at 4 in parallel**. Each process
re-elaborates the module from source against the built `.olean`s of its imports, so the build must
be up to date.

**Markers with zero findings in CFT** (worth knowing — these are the kinds that *would* appear
after a careless bump): `unlockLimits`, all four `linter*` kinds, `simpVarHead`,
`developmentOption`, `longFile`, `simp/dsimp +instances`, `adaptationNote`, `simpNF`,
`exposePublic`, `finCommRing`, `finNatCast`, `deprecated`, `axiom`.

### `rdeps` / `deps` — declaration-level dependency graph

```bash
lake exe aftk rdeps CFT CFT.Foundations.standardCochain --modules 'CFT.*'      # 362 rows, 45 modules, 4.0 s, 3.4 GB
lake exe aftk deps  CFT.Foundations.StandardResolution CFT.Foundations.standardAug_comp_d --modules 'CFT.*'
```

Dependencies come from `ConstantInfo.getUsedConstantsAsSet` on type *and* value — a lemma used
inside a proof term counts — with a transitive closure over the environment; internal names
(`_proof_n`, matchers, …) are traversed but not printed; private names are printed with their
user-facing name. Output is sorted by module then name, TSV or `--jsonl`. ~3–4 s and ~3 GB per
query for a CFT-sized environment.

### The daemon — `diagnostics`, `goals`, `probe`, `status`, `shutdown`

```bash
lake exe aftk diagnostics CFT/Foundations/HomotopyEquivSingle.lean          # cold: starts daemon + worker
lake exe aftk diagnostics CFT/Foundations/HomotopyEquivSingle.lean          # warm: 1.1 s
lake exe aftk goals CFT.Foundations.HomotopyEquivSingle 53 3                # tactic state at a position
printf 'simp [e.hom_f_eq_zero hn]' | lake exe aftk probe CFT.Foundations.HomotopyEquivSingle \
    --range 61:3-61:37 --stdin --goals-at 61:3                              # accepted: true, restored: true
printf 'exact rfl' | lake exe aftk probe CFT.Foundations.HomotopyEquivSingle --range 61:3-61:37 --stdin
    # accepted: false, diagnostics: [Type mismatch … expected e.hom.f n ≫ e.inv.f n = 0]
lake exe aftk status        # workers, RSS/PSS, leases, resource config
lake exe aftk shutdown
```

A cold `diagnostics --transient` on `StandardResolution.lean` took 16 s (daemon start + worker +
Mathlib import); once a worker is warm, diagnostics/goals/probe answer in about a second. The
worker for `HomotopyEquivSingle` sat at 2.0 GB RSS / 0.55 GB PSS — well under the 6.5 GB the
daemon budgets per worker. `probe` never touches the disk (verified with `git status` after both
probes) and serialises requests per file, so a probe cannot leak into a concurrent `goals`.

This is the "read the goal, don't guess it" step of `TechDebt.md` Part II §13 as a CLI, and the
right substrate for a future version of the flag sweep (§6).

## 3. Gotchas — every one of these cost real time

1. **`tech-debt` elaborates with `Options.empty`.** `moduleInfoTrees` calls `processHeader … Options.empty`;
   the lakefile's `[leanOptions]` are not applied. `CFT.Foundations.ContinuousExtensionClass` needs
   `maxSynthPendingDepth = 3` and therefore **fails to elaborate under aftk** (`failed to synthesize
   HasQuotient …`) — its 3 flags are invisible to it. This is the same blind spot our sweep tool had
   in its first version (Part III §F10). There is no `-D` pass-through; it needs an upstream fix.
2. **`library`/`package` scope leaks one environment per module.** `moduleInfoTrees` uses
   `leakEnv := true` and scans modules serially in one process. On `library CFT` the process was at
   **22.8 GB RSS after ~40 of 155 modules** and would have exhausted the machine; it also aborts
   entirely on the first module that fails to elaborate (`ensureNoErrors` throws). **Use `module`
   scope, one process per module, in parallel** — it is faster anyway (13 min vs. a projected 90).
3. **`rdeps <module> <decl>` only sees the import closure of `<module>`.** The environment is
   built by importing exactly that module. `rdeps CFT.Foundations.StandardResolution standardCochain`
   returned 16 rows, all inside that file; `rdeps CFT …` (the root module) returned **362 rows in
   45 modules**. For reverse dependencies always name the root of the library.
4. **Conv-mode `erw` is not counted.** `isCoreErwSyntax` matches only `Lean.Parser.Tactic.tacticErw___`;
   `erw` inside `conv_rhs =>` / `slice_lhs … =>` is a separate macro (`Init/Conv.lean:294`) and is
   skipped. Five of our 170 `erw` sites are of this kind. (Similarly, `erw` hidden behind a
   user macro is dropped because the expanded syntax has no canonical range — by design; see their
   `tests/tech_debt.sh`.)
5. **`probe --range` is end-exclusive and must stay inside the line.** `61:3-61:41` on a 36-character
   line is `invalid probe range end 61:41`; `61:3-61:37` is right. Get the length first.
6. **File paths vs. module names.** `diagnostics`/`open`/`restart`/`close` take a *file path*;
   `goals` and `probe` accept either a module name or a `.lean` path. Positions are 1-based line
   *and* column — and the daemon's columns are **UTF-16 code units** (LSP), while `tech-debt`
   columns are code points; on a line containing `𝟙`-style symbols, bash `${#L}` is one short per
   symbol.
7. **`xargs` and Lean names.** A declaration name containing `'` makes plain `xargs` stop at that
   line with `xargs: unmatched single quote` (exit 1) *after* running the names before it, so every
   later name is missing from results that otherwise look complete. NUL-delimit
   (`tr '\n' '\0' | xargs -0 -r`); `xargs -d '\n'` also works but is GNU-only.
8. **Name qualification is on you.** aftk resolves the *full* name you give it; the dashboard's
   short `decl` field is not enough for declarations in nested namespaces. Resolving 22 stragglers
   by suffix-matching the environment from a 6-line `run_cmd` was more reliable than tracking
   `namespace`/`end` textually.

## 4. Comparison with the dashboard

### 4.1 Marker coverage

| what | aftk `tech-debt` | `dashboard/generate.py` |
|---|---|---|
| method | elaborator info trees (semantic) | line regexes over source (textual) |
| `set_option` kinds | `backward.*`, heartbeats, recdepth, 4 named linters, `pp/debug/trace/profiler`, `longFile` | **every** `set_option` (also `maxSynthPendingDepth`, `linter.unused*`) |
| `erw` | core tactic only (misses conv mode) | all textual `erw [` (170) |
| `sorry` | term + tactic, real occurrences only | textual, comment-aware |
| also | `deprecated`, `axiom`, `adaptationNote`, `simp +instances`, `exposePublic`, `unlockLimits`, … | — |
| scope (file-level vs `… in`) | not distinguished | yes |
| attached declaration | no | yes (heuristic) |
| dependency level / blast radius | **`rdeps` gives the real one** (§4.3) | import-graph proxy |
| annotations, severity, fix queue, trend | no | yes |
| needs an up-to-date build | yes (elaborates) | no (text) |
| cost, whole repo | 13 min wall (4-way parallel) | < 1 s |

### 4.2 Position-level reconciliation (this repo, 2026-08-25)

| kind | aftk | dashboard | both | aftk-only | dashboard-only | cause |
|---|---|---|---|---|---|---|
| `backwardOption` | 445 | 446 → **448** | 443 | 2 | 3 | aftk-only: one-line `set_option … in rw […]` our regex missed (**fixed**, now 495 flags total); dashboard-only: the 3 flags in the module aftk cannot elaborate |
| `maxHeartbeats` (+`synthInstance.`) | 22 | 22 | 22 | 0 | 0 | |
| `maxRecDepth` | 7 | 7 | 7 | 0 | 0 | |
| `erw` | 165 | 170 | 165 | 0 | 5 | conv-mode `erw` (§3.4) |
| `sorry` | 2 | 2 | 2 | 0 | 0 | |
| `linter.unused{SectionVars,DecidableInType,SimpArgs,FintypeInType}` | — | 18 | | | 18 | no aftk marker |

So: **on the markers both tools know, the two agree exactly once each tool's one bug is
accounted for.** The cross-check paid for itself immediately — it found a scanner bug that had
hidden two flags through every count in `SUMMARY.md`'s trend table (the table recomputes history,
so the fix corrects it retroactively, as Part I §12 intended).

### 4.3 Blast radius — where aftk changes the picture

The dashboard's "blast" for an item is the number of modules that transitively *import its
file*. aftk's `rdeps` counts declarations that transitively *use the declaration*. Computed for
all 425 flagged declarations that resolved (one `rdeps CFT <decl> --modules 'CFT.*'` each, 3–4 s):

- **Correlation between the two measures: 0.30.** The file-level proxy is a poor predictor of
  who actually depends on a flagged declaration.
- **64 of 404 joined declarations have zero dependents anywhere in CFT** — 15 of them at level 0.
  Their flags can be attacked (or the declarations retired) with no downstream risk at all. E.g.
  `standardCochainInvariantsIso` — documented as "the load-bearing fixed-point identification" —
  has dashboard blast 85 and **no user**; likewise all six `tate*_naturality` lemmas in
  `TateGroupIso`.
- **The real heavyweights are few and specific:** `completeSeam_comp_dual_d` and
  `standardComplex_d_comp_completeSeam` (391 dependent declarations in 52 modules each),
  `standardCochain_forget₂_homotopyEquiv_inv_f_zero` (331 / 44), `pre_app_hom_apply'` (277 / 40),
  `dualStandardComplex_xIso_conj_d` (275 / 39). `conj_mul` has 190 dependents in only 5 modules —
  a level-0 flag whose removal would be felt by a lot of proofs in very few files.

The 64 leaves, with module and level, are in the session record (`leaves.txt`) and are the
natural first queue for the next campaign; they should become a column in the dashboard (§6).

## 5. What each tool is for

- **Dashboard**: the living tracker — scope, attribution, annotations, priority, trend, and the
  kinds aftk does not model (`linter.unused*`, `maxSynthPendingDepth`). Cheap enough to run on
  every regeneration.
- **aftk `tech-debt`**: a periodic *semantic* cross-check of the tracker (catches what regexes miss;
  would catch `deprecated`/`axiom`/`adaptationNote` creeping in after a bump). Per module, parallel.
- **aftk `rdeps`**: the blast-radius oracle; also the answer to "does anything still use X?"
  before deleting or restructuring a declaration.
- **aftk daemon**: interactive proof work (`goals`, `probe`) — and, potentially, a much faster
  flag sweep.

## 6. Recommendations

1. **Adopt declaration-level blast radius in `generate.py`** (an optional `--rdeps` pass: one
   `rdeps CFT <decl>` per flagged declaration, ~25 min at 4-way parallel, cached by commit), and
   surface a **leaf** badge. Ordering the fix queue by *real* dependents instead of the import
   proxy changes the queue substantially (correlation 0.30).
2. **Run `tech-debt` per module as a CI cross-check** against the scanner; alert on any
   position-level disagreement and on any finding of a kind the scanner cannot see.
3. **Report upstream** (mathlib-initiative/aftk): (a) `Options.empty` — honour the workspace's
   `leanOptions` (or accept `-D`); (b) `library` scope memory — one process or `leakEnv := false`
   per module, and continue past a failing module; (c) conv-mode `erw`. *Done, 2026-08-25:*
   filed with reproductions and code-level proposed fixes as
   [aftk#6](https://github.com/mathlib-initiative/aftk/issues/6) (`Options.empty` — the daemon
   path honours the options, `tech-debt` does not),
   [aftk#7](https://github.com/mathlib-initiative/aftk/issues/7) (conv-mode `erw`, kind
   `Lean.Parser.Tactic.Conv.convErw__`) and
   [aftk#8](https://github.com/mathlib-initiative/aftk/issues/8) (markers for
   `maxSynthPendingDepth`/`linter.unused*`/`autoImplicit`, a generic `--option` selector, and the
   option name on each finding); the remaining suggestions are in the description of
   [aftk PR #5](https://github.com/mathlib-initiative/aftk/pull/5), a draft that contributes a
   generic agent skill (`skills/aftk/SKILL.md` + the per-module scan and batched-`rdeps` scripts
   used for the numbers in this file, hardened by a 30-finding source review).
4. **Rebuild the flag sweep on `probe`.** Today `sweep_set_options.py` cold-elaborates a temp
   copy per candidate (7–60 s each, 414 compiles for 91 files). A warm worker per file plus
   `probe --range <the set_option line> --text ''` would answer in ~1 s. The signature-hash drift
   check (Part II §14) can ride along by probing the appended `run_cmd` block; per-declaration
   timing cannot (no profiler in the worker path), so keep the cold path for the timing gate.

---

## Postscript (2026-08-29) — four days later, upstream had fixed all of it

The maintainers' agent closed [#6](https://github.com/mathlib-initiative/aftk/issues/6),
[#7](https://github.com/mathlib-initiative/aftk/issues/7) and
[#8](https://github.com/mathlib-initiative/aftk/issues/8) and went on to implement most of
PR #5's suggestion list as #9–#14 (isolated `--jobs` scans, `rdeps --stdin --jsonl` batching with
per-query `status`, `probe --line/--lines/--to-eol`, `--resolve-suffix`/`--defined-in`, semantic
`key`/`keyVersion` on findings, effective-user process scoping), then requested changes on #5
because the skill now documented fixed bugs as current behaviour. Re-measured here against
`main` (`7fbee03`, now the pinned dependency):

| | before (`ed58892`) | after (`7fbee03`) |
|---|---|---|
| `tech-debt` on all 155 modules | per-module wrapper, 13 min; 1 module unscannable | `--jobs 4 library CFT`: **667 findings, 0 failures**, 20 min (batch-barrier scheduling, [#16](https://github.com/mathlib-initiative/aftk/issues/16)) |
| agreement with the dashboard | 2 + 5 + 18 disagreements (§4.2) | **exact on every kind**: `backwardOption` 448/448, `erw` 170/170, `linterUnused` 18/18, heartbeats 22, recdepth 7, `sorry` 2 |
| `rdeps` for the 460 flagged declarations | 460 invocations, ~25 min | `module CFT --stdin --jsonl`: **5 s**, statuses `ok` 361 / `leaf` 63 / `unresolved` 36 (bad names) |
| finding identity | `(file, line, kind)` | `key` — survives line movement; 667 distinct keys |

Sections 2–4 above are kept as the record of the first evaluation; read §3's gotchas 1–4 as
*fixed* and §6.3 as *done*. One new regression on `main`, filed as
[#15](https://github.com/mathlib-initiative/aftk/issues/15): `rdeps library …`/`package .`
scopes fail on this project with an `enableInitializersExecution` error, while `module CFT …`
works (all batching numbers above use `module` scope). PR #5 was rebased and rewritten around
the new API, and its helper scripts were deleted in favour of the native commands.

The recommendation in §6.1 stands, and is now cheap: with `rdeps … --stdin --jsonl` answering
460 declarations in 5 s, the generator can compute a real blast radius and leaf badge on every
run, and the `key` field can replace `module::option=value::decl` as the annotation identity.

## Appendix — leaf debt: flagged declarations with no dependents in CFT (2026-08-25)

Computed with `rdeps CFT <decl> --modules 'CFT.*'` for every flagged declaration whose name
resolved (425 of 461). *dash blast* is the dashboard's import-graph figure for the same item —
the column that this table shows to be uninformative. A snapshot, not a live list: re-derive it
after any restructuring (§6.1 would make the generator do so).

<details><summary>64 declarations, by dependency level</summary>

| module | declaration | level | dash blast |
|---|---|---|---|
| `ExtResolutionComparison` | `homologyMap_opFunctor_map_op` | 0 | 42 |
| `HomologyGroupIso` | `groupHomologyIsoOfCompatiblePair_trans` | 0 | 4 |
| `HomologyGroupIso` | `groupHomologyIsoOfCompatiblePair_refl` | 0 | 4 |
| `IhomShortExact` | `ihomShortComplex_mono_f` | 0 | 55 |
| `IhomShortExact` | `ihomPrecomp_comp` | 0 | 55 |
| `ShapiroIndIsoFold` | `indIso_hom_eq_homologyMap_chainsTensor_factors` | 0 | 2 |
| `StandardResolution` | `standardCochainInvariantsIso` | 0 | 85 |
| `Tate` | `tateSnakeSeam_opcyclesToCycles_negOne` | 0 | 83 |
| `Tate` | `tateOpcyclesIsoZero_naturality` | 0 | 83 |
| `Tate` | `tateOpcyclesIsoNegOne_naturality` | 0 | 83 |
| `Tate` | `tateNegOneToH0_naturality` | 0 | 83 |
| `Tate` | `tateCyclesIsoZero_naturality` | 0 | 83 |
| `Tate` | `tateCyclesIsoNegOne_hom_naturality` | 0 | 83 |
| `Tate` | `cokernelTateH0NormTrivialIsoZMod_hom_π_H0Iso_inv_one` | 0 | 83 |
| `Tate` | `cokernelTateH0NormTrivialIsoZMod_apply` | 0 | 83 |
| `Induced` | `isInduced_quotientToCoinvariants_ind` | 1 | 63 |
| `Induced` | `isInduced_biprod` | 1 | 63 |
| `TateGroupHomologyDelta` | `tateδ_comp_tateNegOneToH0` | 1 | 5 |
| `TateGroupIso` | `tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero` | 1 | 41 |
| `TateGroupIso` | `tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso` | 1 | 41 |
| `TateGroupIso` | `tateCohomologyIsoOfCompatiblePair_refl` | 1 | 41 |
| `TateGroupIso` | `tateCohomologyIsoOfCompatiblePair_naturality` | 1 | 41 |
| `CompleteStandardBarComparison` | `completeStandardBarIso_hom_f_zero_comp_augmentation` | 2 | 10 |
| `ContinuousExtensionClass` | `continuousCohomologyClass_congr` | 2 | 1 |
| `DimensionShift` | `shiftUpIter_ihom_iso_one_cokernel_comm` | 2 | 56 |
| `DimensionShift` | `shiftDownBaseIhomIso_kernelι_compat` | 2 | 56 |
| `DimensionShift` | `indTensorRightIso_hom_comp_normHom` | 2 | 56 |
| `DimensionShift` | `indMap_comp_normHom` | 2 | 56 |
| `ShapiroGlue` | `shRes_homologyπ_comp_groupCohomologyIso_inv_H0Iso` | 2 | 39 |
| `ShapiroGlue` | `map_eq_groupCohomologyIso` | 2 | 39 |
| `TateConnectingReprNegTwo` | `tateCohomologyNegOneIsoKerNorm_hom_moduleCatHomologyClass` | 2 | 1 |
| `ProfiniteCohomology.TateCohomologyZeroNat` | `compatibleInvariantsMap_comap_norm_le` | 2 | 5 |
| `AcyclicResolution` | `fixedPointsHomologyZeroIso_naturality` | 3 | 2 |
| `AcyclicResolution` | `fixedPointsHomologyOneIso_naturality` | 3 | 2 |
| `TateNegModel` | `tateNegClass_map` | 4 | 4 |
| `TateNegModel` | `dualityCoinvMap_injective` | 4 | 4 |
| `CompleteResolutionTateBridgeCoind` | `tateZeroπ_comp_homologyMap_tateComplexCoindHomIso` | 5 | 32 |
| `InflationRestriction` | `kerInfShiftKey_natTrans` | 5 | 2 |
| `TateConnectingReprNegGeneral` | `negDegSeamDiff_eq_alt_residual` | 5 | 2 |
| `TateConnectingReprNegGeneral` | `dualDiffShiftLift_isCocycle` | 5 | 2 |
| `TateNegHomology` | `completeNegHomologyIso_completeNegReduceClass` | 5 | 1 |
| `ProfiniteCohomology.Deflation` | `tateδ_comp_deflation_negTwo` | 5 | 2 |
| `ProfiniteCohomology.Deflation` | `deflationHomology_quotOfQuot_self_transport` | 5 | 2 |
| `ProfiniteCohomology.Deflation` | `coinflationHomology_thirdIso_naturality` | 5 | 2 |
| `ProfiniteCohomology.Deflation` | `coinflationHomology_naturality_functor` | 5 | 2 |
| `ProfiniteCohomology.Deflation` | `coinflationHomology_comp` | 5 | 2 |
| `CompleteResolutionTateBridgeCoindNegOne` | `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind` | 6 | 1 |
| `InflationRestrictionGroupChange` | ~~`kerInflationShiftFunctorChange_change_comp`~~ superseded: flag removed 2026-09-25 (TechDebt §C14) | 6 | 1 |
| `InflationRestrictionGroupChange` | ~~`kerInfShiftLeftEpi_change_square`~~ superseded: flag removed 2026-09-25 (TechDebt §C14) | 6 | 1 |
| `InflationRestrictionGroupChange` | ~~`kerInfShiftKerPcatFunctorChange_change_comp`~~ superseded: flag removed 2026-09-25 (TechDebt §C14) | 6 | 1 |
| `InflationRestrictionGroupChange` | ~~`invSESbChangeτ₁_naturality`~~ superseded: flag removed 2026-09-25 (TechDebt §C14) | 6 | 1 |
| `TateConnectingReprNegGeneralClass` | `tateδ_tateNegClass_canon` | 6 | 1 |
| `CompleteStandardHomCrossConnectData` | `crossConnectFK_f` | 8 | 2 |
| `CompleteStandardHomCrossConnectData` | `crossConnectMap_eq_cochainMap` | 8 | 2 |
| `ShapiroThetaStdPresentation` | `homologyMap_coefTransport_reindex_eq_naturalityEndpoint_inv` | 8 | 5 |
| `TateCorGroupIso` | `tateRes_comp_tateCohomologyIsoOfCompatiblePair` | 8 | 1 |
| `TateCorGroupIso` | `tateCor_comp_tateCohomologyIsoOfCompatiblePair` | 8 | 1 |
| `Transfer` | `res_dual_eq_pi` | 8 | 2 |
| `Transfer` | `res_dual_delta_descent` | 8 | 2 |
| `Transfer` | `cor_dual_eq_transfer` | 8 | 2 |
| `CompleteStandardHomIntertwiner` | `completeStandardHomComplexIsoGroupHomology_coind_hom_eq_homologyIsoNeg` | 9 | 1 |
| `CompleteStandardHomIntertwiner` | `completeStandardHomComplexIsoGroupHomology_ind_hom_eq_homologyIsoNeg` | 9 | 1 |
| `HMinusTwoNaturality` | `hTwoZDualIsoAbelianization_naturality` | 9 | 1 |
| `TateResCorBridge` | `tateH0ToTateZero_comp_tateCohomologyCoindIso_zero` | 11 | 1 |

</details>

*Session record (not committed): the scratchpad `aftk/` directory holds the per-module
`tech-debt` JSONL, every `rdeps` output, and the two comparison scripts (`compare.py`,
`aggregate_rdeps.py`).*
