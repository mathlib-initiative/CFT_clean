# CFT_clean technical debt — ledger & playbook

**Status: living document.** Update it whenever debt is added, removed, or better understood.
Last updated: **2026-08-17** (Lean `v4.34.0-rc1`, Mathlib master `e0c7e5b5`, HEAD after the
file-level → scoped `set_option` conversion).

The **live per-item tracker** is [`dashboard/index.html`](dashboard/index.html) — regenerate
with `python3 dashboard/generate.py` after any change; it re-scans the tree, joins the curated
analysis in `dashboard/annotations.json`, and recomputes dependency levels and blast radius.
This file is the narrative half: doctrine, history, and the techniques that worked.

This file supersedes `BUMP_SET_OPTIONS.md` (migrated here 2026-08-17).

---

## 0. Current state

Cold build (`rm -rf .lake/build && lake build CFT`):
`Build completed successfully (2876 jobs)` — **0 errors, 2 warnings** (the two deliberate
`sorry`s).

| debt class | count | where |
|---|---:|---|
| `backward.isDefEq.respectTransparency false` (all scoped `… in`) | 508 | 90 files |
| `erw` defeq bridges (tactic sites) | 170 | 47 files |
| linter suppressions (`unusedFintypeInType`, `unusedSectionVars`, …) | 42 | |
| `maxHeartbeats` (scoped) | 22 | |
| `maxRecDepth` / `synthInstance.maxHeartbeats` / `maxSynthPendingDepth` | 18 | |
| `backward.defeqAttrib.useBackward true` | 6 | |
| deliberate `sorry` | 2 | `ExtensionClassification.lean:1646`, `CompleteStandardHomIntertwiner.lean:501` |
| **file-level `set_option`** | **0** | — none remain |

`lakefile.toml` `[leanOptions]` (`maxSynthPendingDepth = 3`, linter set, `pp.unicode.fun`) is
project configuration, not debt.

## 1. Doctrine — what is debt and in what order to pay it

Everything above exists to be **removed**: it is scaffolding from the verbatim port and the
2026-08 toolchain bump, not fixes. Rules of engagement:

- **Fix bottom-up by dependency level.** `set_option` does not propagate through `import`;
  the ordering matters because the defeq pathology originates in upstream *definitions* —
  fixing the root (restructure the def, add a reducibility seam or a `@[simp]` coefficient
  lemma) is what makes downstream flags droppable. Level 0 = imports no debt-carrying file.
- **Blast radius breaks ties** within a level (number of modules transitively importing the
  file). High blast first: removals there cascade.
- **Severity:** critical = `sorry` · high = file-level transparency flags (extinct) and the
  strict-opt-in trap (extinct) · medium = scoped transparency, large heartbeat budgets ·
  low = small budgets, recursion depth, linter suppressions, `erw` sites.
- **Count only cold builds.** Incremental builds re-emit diagnostics solely for recompiled
  modules and under-report (this once produced "6 warnings" when the truth was 1159).
- **Test removals one flag at a time**, rebuilding just that module; a failure then attributes
  cleanly.

## 2. The 2026-08 bump — history

Lean `v4.31.0` → `v4.34.0-rc1`; Mathlib tag `v4.31.0` → master `e0c7e5b5` (1406 commits).
Errors 127 → 0 over three sessions; ~80 modules taken from failing to green.

- **The transparency-flag sweep had to be iterated 16 times**: a module only becomes visible
  to the compiler once its dependencies build, so each round exposed modules never seen before.
- **Error count is not a progress measure.** Counts went 127 → … → 6 → 247 while progress was
  monotonic; every cleared module exposes never-type-checked dependents. Count modules
  permanently cleared instead.
- **`MonoidAlgebra` became a structure** (Mathlib #38714): no longer a `Finsupp` synonym.
  Recipes in § 3.
- **`Inflation.lean` was deleted, not ported** (808 → ~250 lines): Mathlib #41144 (this repo
  owner's PR) upstreamed its entire machinery onto `TopRep` (`Ipull` →
  `ContRepresentation.coind₁Res`, `pull` → `ContinuousCohomology.resolutionMap`, cohomology
  inflation → `ContinuousCohomology.map`, `invRes` → `TopRep.invariantsResMap`). The file is
  now a thin adapter supplying the coefficient morphisms (`coeffInf`, `coeffInfl`).
- **The `TopRep` transport trick**: `quotQuotMap (le_refl U)` is only propositionally the
  identity and appears in *types*, so transport needs `HEq`; `eqToHom`-on-elements is painful
  for `TopRep`. State the helper with the two group homs as **variables** so `subst` applies:

  ```lean
  lemma heq_of_res_eq {φ ψ : H →* G} (e : φ = ψ)
      (f : TopRep.res φ X ⟶ Y) (g : TopRep.res ψ X ⟶ Y)
      (hfg : ∀ x, f.hom.toContinuousLinearMap x = g.hom.toContinuousLinearMap x) : f ≍ g := by
    subst e
    exact heq_of_eq (TopRep.hom_ext (ContIntertwiningMap.toContinuousLinearMap_injective
      (ContinuousLinearMap.ext hfg)))
  ```

  Companion rule: goals spell coercions (`↑(quotQuotHom h)`) where lemmas use the underlying
  map — defeq, so **`exact` bridges what `rw` cannot**.

## 3. `MonoidAlgebra` migration recipes

- `Finsupp.lmapDomain k k f` → `MonoidAlgebra.mapDomainLinearMap k k f`;
  `Finsupp.lmapDomain_apply, Finsupp.mapDomain_single` → `MonoidAlgebra.mapDomainLinearMap_single`.
- `Finsupp.lhom_ext' fun c => …` → `MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring …`
  (there is **no** unprimed `MonoidAlgebra.lhom_ext`).
- `Finsupp.induction_linear` → `MonoidAlgebra.induction_linear`, **but check the nesting**: in
  `α →₀ MonoidAlgebra k G` the outer stays `Finsupp`.
- `Finsupp.smul_single, smul_eq_mul, mul_one` → `MonoidAlgebra.smul_single', mul_one`.
- `Representation.ofMulAction_apply` → `Representation.coeff_ofMulAction`.
- `CategoryTheory.Limits.cokernel.congr` → `cokernelIsoOfEq` (takes only the proof).
- **No linear mirror of `Finsupp.lcomapDomain` exists.** Sandwich it through
  `coeffLinearEquiv`, **name the composite**, and prove one `@[simp] …_coeff … := rfl` lemma;
  downstream proofs then go through coefficients and stay short.
- **Over-conversion tells** (sites that must stay `Finsupp`): `failed to synthesize Semiring ↑A`
  (coefficient in a `Rep` carrier); anything feeding `Finsupp.linearCombination` / `llift` /
  `lcomapDomain`. A bare-`single` regex also rewrites `| single s r =>` case names — exclude
  `| `.
- `Finsupp.single_apply_left` (`single (f x) y (f z) = single x y z` for injective `f`) is the
  workhorse for injective-reindexing goals.

## 4. Defeq & transparency playbook

- **`show` beats `rw` when the pattern prints identically to the target.** Invisible
  instance-path differences block syntactic matching; `show`/`exact`/`Eq.trans`/`congrArg`
  work up to defeq. Install a spelling you control, then rewrite against your own term.
  `Eq.trans ?_ (Finset.sum_congr …)` gets under a `∑` binder where `rw` is eta-sensitive.
- **The strict-opt-in trap**: `set_option backward.isDefEq.respectTransparency true in` on a
  declaration shadows a file-level `false` — it caused the last 9 bump errors and survived as
  a dead line until 2026-08-17. If a decl fails a `rw` whose pattern prints identically while
  the file has the flag, grep for `respectTransparency true`.
- **Statement drift** (discovered during the scoping conversion): a decl that compiles
  *without* the flag can still elaborate its statement differently than under the flag.
  Downstream `rw`/`simp` patterns then miss — in the same file or another — and flagging the
  *failing* decl cannot help. Flag the **drift source** (the def/lemma whose statement the
  pattern mentions). Case study: `DimensionShift`'s `shiftUp` family vs
  `DimensionShiftFunctor`. A consumer file that never carried the flag re-elaborates against
  drifted imports and may need a small proof respelling instead — per-decl flags cannot
  reproduce its old world (case: `ShapiroResidual.tateSh_hom_comp_iso`).
- **Placement rules for `set_option … in`** (each bit us at least once):
  1. It goes **above** the docstring; between docstring and declaration is a hard parse error.
  2. Docstrings here often end on a `-- blueprint.tex … -/` line: a walker that treats
     leading-`--` as a line comment steps *into* the docstring and the flag becomes inert
     prose. Check for `-/` before `--`.
  3. Above a `/-! … -/` module-doc block the flag binds to the **doc block** (its own
     command) — a silent no-op for the following declaration.
  4. Docstring prose containing `/-` as a substring ("degrees -2/-1") breaks naive comment
     tracking; match comment delimiters at token boundaries. This hid two file-level flags
     from the scanner entirely.

## 5. `erw` — tracked as debt (added 2026-08-17)

`erw` is `rw` with default-transparency `kabstract`: it unfolds what `instances` transparency
cannot (e.g. `ComplexShape.symm`, reshape-`rfl` junction objects) to match patterns that are
defeq to the goal but spelled differently. Every `erw` marks a place where two statements
disagree syntactically — the same pathology the transparency flags paper over, embedded in a
proof instead of an option. **170 sites in 47 files**, each listed in the dashboard with its
enclosing declaration.

- Failure mode to know: on deeply nested reshape objects `erw`'s `whnf` can **diverge**
  (observed: >250s at 4M heartbeats in the `ShapiroResidual` CRUX2 assembly). The structural
  alternative used there: a proof-internal
  `set_option backward.isDefEq.respectTransparency false in rw […]`, under which `kabstract`
  identifies the junctions directly and plain `rw` fires cheaply.
- Removal recipe, in order of preference: restate the source lemma at the spelling the goal
  carries; insert a `show` of the reduced form before the rewrite; add a `@[simp]` seam lemma
  at the junction; only then consider a scoped transparency flag.
- The dashboard auto-annotates `erw` sites (uniform story); they are *not* in
  `annotations.json`.

## 6. Warning hygiene

The post-bump cleanup took **791 → 2** warnings (the 2 sorries). Recipes that generalize:

| kind | fix |
|---|---|
| `haveI`/`letI` on a Prop goal | `have`/`let` — but `Adjunction.rightAdjoint_preservesLimits` / `leftAdjoint_preservesColimits` need `haveI` or explicit `.{u, u}` universes |
| deprecated names | bulk-rename, then **let the build find statement flips** — e.g. `Equiv.apply_eq_iff_eq_symm_apply` → `Equiv.eq_symm_apply` flips orientation; one site needed `rw [← …]` |
| unused simp args | drop from the simp set — the scoping conversion exposed **80 more** (strict elaboration needs fewer defeq bridges); expect this after any transparency change |
| unscoped `maxHeartbeats` | usually obsolete post-migration — 6 of 7 were deleted; scope the rest to the one declaration |
| `simpa … using x` where `simp` suffices | plain `simp` (drop the `using` term) |
| unused section vars | `omit … in` **above** the docstring |
| Prop-valued `def` | `theorem`, and drop any `@[reducible]` (meaningless under proof irrelevance) |
| `Fintype` hypotheses flagged unused-in-type | weaken to `Finite` |

Three scoped `maxHeartbeats 400000` in `Shapiro.lean` and one in `Deflation.lean` carry
in-source `-- measured >200000, <400000` comments — measured costs, not guesses; re-measure
only after the underlying transport is respelled.

## 7. The scoping conversion (2026-08-17) — record

All **94** file-level `set_option`s (92 planned + the 2 scanner-hidden ones) became
per-declaration `set_option … in`, compiler-driven: delete the file-level line, rebuild that
module, re-add the flag only where the compiler objects, iterate to convergence, level 0 first.

| | |
|---|---|
| flags deleted outright (no decl needed them) | 5 modules — `DiagonalHomEquivComp`, `RestrictedFree`, `CompleteStandardTermHomTensorDuality`, `ShapiroStdChangeOfGroup`, `NormKernelChangeOfGroup` |
| compiler-confirmed scoped sites | ~370 new (596 scoped options total) |
| strict-opt-in trap line | removed (`TateCorHomComplexRelabel`) |
| unused simp args exposed and dropped | 80 |
| hard cases needing drift-source analysis | 11 files, all resolved; see § 4 statement drift |
| verification | cold build, 0 errors, 2 sorry warnings |

## 8. Deleting thin aliases over Mathlib (started 2026-08-17)

A declaration that merely renames a Mathlib declaration — no added hypotheses, no bundled data,
nothing proved — is debt: it hides the upstream name, forces readers to chase one more
indirection, and drifts when Mathlib moves. Delete it and repoint users at the Mathlib spelling.

**Round 1 — `CFT/Foundations/CochainComplex.lean`.** Removed:

| deleted | was | users |
|---|---|---|
| `cochainComplex A` | `abbrev` over `groupCohomology.inhomogeneousCochains A` | **0** |
| `cohomology A n` | `abbrev` over `groupCohomology A n` | 154 code sites in 10 files |
| `cohomology_def` | `cohomology A n = (cochainComplex A).homology n := rfl` | 0 |

`cohomology_def` went too: `groupCohomology` is *defined* in Mathlib as
`(inhomogeneousCochains A).homology n`, so the lemma restated a definitional unfolding.
**Kept** `finite_groupCohomology` (finiteness of `Hⁱ(G, M)` for finite `G` and finite `M`) — it
is genuine content Mathlib does not have. Result: 13 files, +152/−186 (net −34 lines), cold
build 0 errors / 2 warnings (the deliberate sorries).

Method, reusable for the next alias:

1. **Census with comments stripped.** `cochainComplex` looked like it had ~25 users; every one
   was `.cochainComplex`, the field of Mathlib's `CochainComplex.ConnectData` — unrelated. A
   naive grep would have found "users" that do not exist.
2. **Rename in code only, from a frozen copy** (§ 9 rule 1). Regex
   `(?<![.\w])name(?![\w])` keeps `groupCohomology`, `tateCohomology`, `.cohomology`,
   `cohomology_def` untouched.
3. **Docstrings need judgement, not a regex.** Prose that *contrasted* the alias with the Mathlib
   name goes vacuous under mechanical rename ("thin wrapper over X, using `X n = X n`"); reword
   those by hand. Backticked identifier references can be renamed mechanically.
4. **Expect line-length fallout** when the Mathlib name is longer (here +5 chars → 4 lines over
   the 100-column limit).
5. No import changes were needed: any file that could elaborate the alias already reached
   Mathlib's `GroupCohomology.Basic` transitively, so the underlying name was in scope.

Open question deliberately left to the owner: `CochainComplex.lean` now holds only the finiteness
lemma, so its filename no longer describes it; renaming costs churn in 8 importers. Its 8 importers
also no longer *need* it (only `InflationRestriction` uses `finite_groupCohomology`); they are
currently relying on it as an implicit route to Mathlib's `GroupCohomology.Basic`, which would be
better made explicit.

### Inventory of remaining pure aliases (surveyed 2026-08-17)

Candidates for the same treatment, cheapest first. **Pure alias** = same binders, same arguments,
body is the Mathlib term, defeq by `rfl`/`abbrev`. User counts are code occurrences, comments
excluded.

| where | alias | wraps | users | note |
|---|---|---|---:|---|
| `Tate.lean:98` | `tateCohomology_def` | Mathlib's own unfolding | 0 | exact twin of the deleted `cohomology_def` |
| `LowDegree.lean` | `H0Iso`, `H1Iso`, `H2Iso`, + 1 | `groupCohomology.H*Iso` | 3 of 4 have **0** | whole module is deletable |
| `Homology.lean:64,70` | `homology`, `homologyZeroIso` | `groupHomology`, `groupHomology.H0Iso` | 2 each | direct analogue of this round |
| `Tate.lean:86` | `tateCohomology`, `tateCohomologyFunctor` | `_root_.tateCohomology(F)` | few | name is *identical* to Mathlib's — the alias only shadows it |
| `PNilpotent.lean:89` | `card_modEq_card_fixedPoints` | `IsPGroup.card_modEq_card_fixedPoints` | 1 | its own docstring calls it "a thin re-export" |
| `ChangeOfGroup.lean:165` | `infTransEquiv` | `QuotientGroup.quotientQuotientEquivQuotient` | — | |
| `FiniteRepZeroModel.lean:49` | `ModelGroup`, `modelMulEquiv`, `modelCarrierEquiv` | `Shrink.*` | — | |
| `InflationRestriction.lean:72` | `infResH1`, `infResH1_exact`, `infResH1_mono` | `groupCohomology.H1InfRes*` | file-local | |
| `Tate.lean:123` | `tateδ`, `tate_exact₁`, `tate_exact₃` | `TateCohomology.δ`/`.exact₁`/`.exact₃` | ~112 / 9 / — | pure but expensive to repoint |
| `LongExactSequence.lean:56` | `les_δ` + 4 more | `groupCohomology.δ` etc. | **~235** | pure but the most expensive |
| `FiniteLayers.lean:84` | `fixedRep` | `Rep.quotientToInvariants` | **~430** | pure; prefix vs dot-notation only |

**Do NOT sweep these up — they are not aliases.** `res`, `cor` (`ChangeOfGroup.lean:78`, …) are
*partial applications* that fix project-specific arguments (`groupCohomology.map H.subtype (𝟙 _) n`):
the choice of homomorphism **is** the definition, so the name carries meaning. Likewise
`tate_exact₂` (real content, not a re-export) and `PNilpotent.Dual` (a type alias that is not safely
deletable). Anything that adds a hypothesis, bundles data, or proves something is not a pure alias.

---

## 9. Incidents & safety rules for bulk edits

**The self-feeding rewrite (2026-08-17).** A global pass fixing 3 wrapped-comment
continuations used its own output as the next line's context and commented out ~7,300 lines
across 150 files (1083 errors, on uncommitted work). Recovery used the pre-bump baseline as an
oracle (the damage only ever *added* `-- ` prefixes) and was validated byte-for-byte against a
hand-repaired file before running broadly; a per-file declaration census against the baseline
confirmed nothing was silently lost.

Rules:
1. Never write a text transform whose output feeds its own input condition — iterate over a
   frozen copy.
2. `tar czf` the worktree **before** any bulk rewrite of uncommitted work.
3. For a handful of known sites, edit them individually.
4. Validate a bulk repair against one known-good example, requiring an exact match, before
   applying it broadly.
5. After any repair, verify with a declaration census, not just a green build.

## 10. Maintenance protocol

- After removing/adding any debt item: `python3 dashboard/generate.py` (the tracker re-scans;
  resolved annotations are pruned on the next annotation pass; new un-annotated items surface
  as *needs triage*). This regenerates **both** `dashboard/index.html` (interactive, open
  locally) and `dashboard/SUMMARY.md` — the GitHub-rendered twin that anyone with repo read
  access can view in the browser (linked from the README).
- Record new *techniques and traps* here, in the matching section; keep item-level analysis in
  `dashboard/annotations.json` (keyed `module::option=value::decl`, robust to line drift).
- Debt counts in § 0 are refreshed from the dashboard's tiles after each cleanup round.
- Cold-build before claiming any milestone.
