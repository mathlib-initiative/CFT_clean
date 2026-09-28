# AFTK — field notes and a comparison with the dashboard

**What this is.** Notes from a first day with [`aftk`](https://github.com/mathlib-initiative/aftk)
(`ed58892`, 2026-08-21; 3.7 k lines of Lean: `Dependency.lean` 683, `TechDebt.lean` 699,
`Server.lean` 2338), run against this repository at `bb682550`/`v4.34.0-rc2`, and a side-by-side
with our own tracker (`dashboard/generate.py`). Everything below was measured here, on a 16-core /
30 GB machine; commands are given verbatim so they can be re-run.

**Part two** (§§7–9) was added on 2026-09-28, after a month of cleanup campaigns. It sets out
what they teach a technical-debt tool and its users, and what aftk could automate. Statements in
§§1–6 and the postscript that the month made outdated are marked *Update 2026-09-28* where they
stand: the verdict, §2's marker lists, §3, §4.1, a pointer in §4.2, §4.3, §5, §6, the postscript
and the appendix, where five more rows are now struck through.

**One-paragraph verdict.** aftk is three tools in one binary: a *semantic* technical-debt scanner
(elaborator info trees, not regexes), a *declaration-level* dependency oracle (`deps`/`rdeps`), and
a persistent Lean worker daemon (`diagnostics`/`goals`/`probe`) that makes proof experiments cost
~1 s instead of a cold elaboration. Against the dashboard it agrees at *position level* on 443 of
446 transparency flags, 22/22 heartbeat overrides, 7/7 recursion-depth overrides and 2/2 `sorry`s;
the disagreements are two scanner bugs (one ours — fixed — one theirs) and one module aftk cannot
elaborate. The dashboard still does five things aftk does not (scope, declaration attribution,
dependency level, annotations, trend), and aftk does one thing the dashboard cannot and should
adopt: a **real blast radius** — 64 of our 404 flagged declarations have *no dependents at all*.

*Update 2026-09-28.* At the pinned `7fbee03`, aftk's findings name the governing declarations
too, and each `set_option` finding carries its syntactic scope (command, term or tactic). What
only the dashboard does is now dependency level, annotations, trend, a
soft `change` class and per-rewrite `erw` counts. The blast-radius recommendation was not adopted
(§6), and 55 of the 64 leaves still carry debt (Appendix). The month's larger finding is in Part
two: finding debt was never the hard part; proving a removal clean was.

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
start/end range. Markers must be selected explicitly (`--markers` or `--all-markers`). 22 kinds
(*update 2026-09-28:* 25 at the pinned `7fbee03`, which adds `maxSynthPendingDepth`,
`linterUnused` and `autoImplicit`, plus a generic `--option` selector); the ones that matter here
are `backwardOption` (any `backward.*` option, so `respectTransparency` *and*
`defeqAttrib.useBackward`), `maxHeartbeats` (which also covers `synthInstance.maxHeartbeats`),
`maxRecDepth`, `erw`, `sorry`. It finds `set_option` in all three syntactic positions — command,
term, tactic — including the `… in` wrappers, because it walks `CommandInfo`/`TacticInfo`/`TermInfo`
nodes rather than lines.

**Cost, per module, fresh process (155 modules):** min 5 s, median 7 s, p90 22 s, max 96 s
(`AcyclicResolution`); 2 119 s of CPU total, **13 min wall at 4 in parallel**. Each process
re-elaborates the module from source against the built `.olean`s of its imports, so the build must
be up to date.

**Markers with zero findings in CFT** (worth knowing — these are the kinds that *would* appear
after a careless bump): `unlockLimits`, all four `linter*` kinds (*update 2026-09-28:* the fifth,
`linterUnused`, found 18 in the postscript's scan), `simpVarHead`, `developmentOption`,
`longFile`, `simp/dsimp +instances`, `adaptationNote`, `simpNF`, `exposePublic`, `finCommRing`,
`finNatCast`, `deprecated`, `axiom`.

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

*Update 2026-09-28.* 1, 2 and 4 are fixed at the pinned `7fbee03` (Postscript). 3's fix is the
new `library`/`package` query scopes, but at the pin they fail on this project (#15, fixed
upstream after the pin), so `module` scope still sees only the named module's import closure:
name the root module (TechDebt §1.5). The pin sidesteps 5 with `probe --line/--lines/--to-eol`
and 8 with `--resolve-suffix`/`--defined-in`. 6 and 7 still hold, and 7 is now a repo rule as
well (TechDebt Part I §4).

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

*Update 2026-09-28: the aftk column describes `ed58892`.* At the pinned `7fbee03` the rows change
as follows:
- `set_option` kinds: aftk also marks `maxSynthPendingDepth`, `linter.unused*` and
  `autoImplicit`, and `--option` selects any other option.
- `erw`: aftk counts conv-mode `erw` too.
- Scope and attached declaration: every finding names its governing `declarations`, and each
  `set_option` finding carries its syntactic `scope` (command, term or tactic). Both are read
  from the info tree, where the dashboard uses a heuristic.
- Cost: a whole-library scan is `--jobs 4 library CFT`, 20 min at the pin.

The dashboard moved as well. Since 2026-08-31 it counts `erw` per rewrite (TechDebt §C10), while
aftk still reports one finding per call, so the two agree only if calls are compared (§7.7). It
also tracks `change` as a soft class, for which aftk has no marker.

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
so the fix corrects it retroactively, as TechDebt Part I §1.12 intended; *update 2026-09-28:* this
pointer used to read "Part I §12", which is now Part II's warning section).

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
  *Update 2026-09-28:* "or the declarations retired" was too strong, and "no user" means no user
  in this repository. This repo is an extraction. A file with no consumer here had 562
  transitive importers in the original development (TechDebt §1.18). A leaf is safe to clean;
  deleting it needs a check of the original's consumers.
- **The real heavyweights are few and specific:** `completeSeam_comp_dual_d` and
  `standardComplex_d_comp_completeSeam` (391 dependent declarations in 52 modules each),
  `standardCochain_forget₂_homotopyEquiv_inv_f_zero` (331 / 44), `pre_app_hom_apply'` (277 / 40),
  `dualStandardComplex_xIso_conj_d` (275 / 39). `conj_mul` has 190 dependents in only 5 modules —
  a level-0 flag whose removal would be felt by a lot of proofs in very few files.

The 64 leaves, with module and level, are in the session record (`leaves.txt`) and are the
natural first queue for the next campaign; they should become a column in the dashboard (§6).

*Update 2026-09-28:* neither happened. The campaigns that followed went by root cause and seam
(TechDebt §C14–§C21) and cleared 9 of the 64 on the way; 55 still carry a flag or an `erw`
(Appendix). The rule now stands in TechDebt §1.5: measure blast per declaration, name the root
module, read each row's `status`, and treat leaf debt as a separate queue.

## 5. What each tool is for

- **Dashboard**: the living tracker — scope, attribution, annotations, priority, trend, and the
  kinds aftk does not model (*update 2026-09-28:* now per-rewrite `erw` and soft `change`;
  `linter.unused*` and `maxSynthPendingDepth` are aftk markers at `7fbee03`). Cheap enough to
  run on every regeneration.
- **aftk `tech-debt`**: a periodic *semantic* cross-check of the tracker (catches what regexes miss;
  would catch `deprecated`/`axiom`/`adaptationNote` creeping in after a bump). Per module, parallel.
- **aftk `rdeps`**: the blast-radius oracle; also the answer to "does anything still use X?"
  before deleting or restructuring a declaration (*update 2026-09-28:* within this workspace
  only; see §4.3).
- **aftk daemon**: interactive proof work (`goals`, `probe`) — and, potentially, a much faster
  flag sweep (*update 2026-09-28:* and the clean-removal checks of §7.1; §9).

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

*Update 2026-09-28 — status of the four:*

| | status |
|---|---|
| 1. declaration-level blast in `generate.py` | **Open.** The generator still uses the import graph; TechDebt §1.5 tells a person to run `rdeps` by hand. The cost argument is gone: the batched query takes 5 s (Postscript). |
| 2. `tech-debt` as a CI cross-check | **Not adopted.** The scan takes 20 min at the pin, and CI already leaves out slow jobs such as docgen (TechDebt §D). Cross-checks were run by hand (TechDebt §2.1). Comparing `erw` needs one unit (§4.1 update). |
| 3. report upstream | **Done** (Postscript). PR #5 is still open. |
| 4. flag sweep on `probe` | **Open, and its acceptance test is superseded.** Compiling with the `pp.all` signature hash unchanged is not enough. `pp.all` strings elide, and a removal can compile because something else now does its work. See §7.1–§7.2 and §9. |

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

*Update 2026-09-28:*
- **Pin.** `lake-manifest.json` still pins `7fbee03`. Upstream `main` has not moved since
  2026-08-29; its last two commits, `1b74bfb` and `17d641f`, fixed #15 and #16. They are not
  picked up here, so the `module` scope and the 20-minute scan above still apply. Updating the
  pin changes the manifest, which is the owner's call.
- **Agreement.** The `erw` row compared calls. Two days later the dashboard switched to counting
  per rewrite (TechDebt §C10), so "exact" now holds only if calls are compared (§7.7).
- **Annotation identity.** `annotations.json` is still keyed `module::option=value::decl`; aftk's
  `key` was not adopted.
- **§6.1** still stands, and is still not done (§6 status).

---

# Part two (2026-09-28) — what a month of cleanup teaches a debt tool

Between the postscript and 2026-09-28 the tracked debt went from 495 to 404 `set_option`s, from
354 to 276 `erw` rewrites and from 726 to 570 soft `change`s. These figures are from the trend in
`dashboard/SUMMARY.md`, recomputed at `05e951c`; live numbers are there, not here. The last
campaign also cut the cold build from 203.7 s to 131.0 s (TD §C21). The facts below come from
TechDebt.md, where each is recorded with its evidence. `TD §1.13` means TechDebt Part I
principle 13, `TD §3.8` Part I §3 rule 8, `TD §4` or `TD §6A.6` another Part I section or rule,
`TD §8`–`§19` Part II, and `TD §C18`, `TD §F16` or `TD §D` a Part III entry. Inside one pair of
parentheses, a `TD` prefix carries over to the `§` numbers after it. Any other bare `§` number
refers to a section of this file.

## 7. Lessons, generalised

### 7.1 A removal that compiles is a candidate, not a verdict

"It still compiles" overstated what a removal achieved, in three independent ways:

| blind spot | how it showed here | the check |
|---|---|---|
| **Options.** The check compiles differently from the build. | `lake env lean` ignores `[leanOptions]`. Sweep v1 accepted 101 removals, 10 of them wrong (TD §F10, §C6). aftk had the same gap (§3.1). | Pass the build's options (`lake setup-file` prints them). A baseline that fails points to a harness bug; it is not a file to skip. |
| **Statement drift.** The declaration compiles, but its exported statement changed. | Three `@[reassoc]` lemmas drifted, and the break surfaced two files away (TD §C6, §8). | Hash every declaration before and after (§7.2). |
| **Absorbed unfolding.** Something else now does the deleted step's work. | 65 of 121 candidates that compiled were rejected (TD §C18). Of 207 `erw → rw` demotions that compiled, 24 were clean (TD §C19). | The absorber test (TD §8): in both texts, run the later unifying tactics under `with_implicit`, and compare goals by structural hash. |

Three details decide whether the absorber check means anything:
- **A flag blinds the oracle.** Under `respectTransparency false`, implicit arguments unify at
  default transparency whatever `with_implicit` says. So inside a flagged declaration the test
  must switch the flag back on for the tactic under test. The first pass did not. It accepted 10
  Tate items that worked only because of the flag, and 25 of 38 dead `erw` turned out to be
  flag-absorbed or entangled (TD §8, §C18). `erw` sets `.default` itself, so `with_implicit erw`
  tests nothing.
- **Compare goals by hash, never by printout.** `pp.all` elides deep subterms as `⋯`, so two
  equal dumps prove nothing (TD §8, "Goal identity").
- **No repairs.** An edit that needs a new `exact`, a `have` restating an equation up to defeq,
  or a type ascription has moved the debt, not paid it (TD §1.13). A tool that proposes removals
  should propose only deletions, `erw → rw` and flag deletions, and report everything else as a
  seam (§7.4).

### 7.2 Statement drift: hash, and state what the hash covers

- Hash each declaration's type and proof-erased value before and after the edit. Reject any
  change, even when the file compiles (TD §14). This caught TD §C6's drift.
- Know the hash's blind spots (TD §14):
  - `pp.all` strings elide, so hash `Expr`s.
  - A dump that skips private names misses edits in them.
  - Of two whole-environment tools, one missed every `.eq_N` and the other hashed only
    non-theorems.

  Print the coverage, and run the hash twice to prove it is deterministic.
- Classify generated constants before calling a diff "drift". `simp only` creates `congr_simp`
  lemmas on demand, `rw [f]` materialises `f.eq_1` where `unfold f` does not, deleted `simp`
  proofs drop their `_simp_1_*` lemmas, and `_proof_N` constants renumber (TD §14).
- One change is legitimate. Editing a proof embedded in a statement changes the raw type hash
  but not the proof-erased one (TD §C20). Any other hash change is a finding.
- As the final gate, the hash held in every removal campaign. In TD §C18 and §C19, 3854
  declarations showed 0 changes. In TD §C20 the one legitimate change above was the only one, and
  in TD §C21 only the one definition body the owner had approved moved (TD §1.18). Restructuring
  campaigns (TD §C14–§C16) changed statements on purpose and recorded each one.
- When drift happens, fix its source, the lemma whose statement the failing pattern mentions,
  not the consumer that fails (TD §8).

### 7.3 Dead-debt sweeps: attribute with a control, and expect errors in both directions

- **"Freed by X" needs a tree that differs only by X.** All 47 items "freed" by a bump also
  compiled before it: they were dead debt nobody had looked for (TD §C19). Two `erw` removals
  credited to a new functor went through without it (TD §C22). Every oracle needs a positive
  control (the original without its flag must fail) as well as a negative one. A `#lint` that
  reports on 0 declarations scanned nothing (TD §4).
- **Debt dies silently, so sweep on the right trigger.** A routine bump moved no verdict (0 of
  495 flags, TD §C7). `implicit_reducible` tags, by contrast, freed flags in declarations that
  depend on the tagged definitions. Nobody noticed until a later sweep happened to look, because
  the flag sweep had last run a month before the tags landed (TD Maintenance protocol, §C18). The
  first `change` sweep found 98 of 689 sites that compiled without the tactic (TD §C19). Sweep
  every class again after seam fixes and tags land.
- **The errors seen, and their guards:**

  | error | effect | example | guard |
  |---|---|---|---|
  | prose matched as syntax | false "removable" | 4 docstring lines beginning "change of …" (TD §F15) | scan tokens or info trees, never lines |
  | the flag absorbs the step | false "removable" | §7.1, TD §C18 | flag-on retest |
  | a later closer absorbs the gap | false "removable" | 5 flags whose only fallout was unused simp arguments (TD §C7) | inspect what closes the goal |
  | the edit trips a style linter | false "load-bearing" | 34 `erw` calls vetoed by `longLine` (TD §C10) | render edits style-neutral |
  | an error is blamed on every flag of a declaration | false "load-bearing" | 4 of 11 freed flags, all heartbeat budgets, were found only by single retests (TD §C15) | retest rejections singly |
  | the regex cannot see coded errors | wrong verdicts | `error(lean.unknownIdentifier)` went uncounted, so working tags were recorded as "useless" (TD §F11) | count by `severity` from `--json` |
  | the probe variant does not parse | no verdict | column and `checkColGt` layout (TD §14) | treat a probe's own parse error as no verdict |

- **Leaf is not dead.** Zero dependents in the workspace means that cleaning a declaration
  cannot break anything downstream *here*. It does not license deletion when there are consumers
  outside the workspace (§4.3, TD §1.18).

### 7.4 Flags hide defeq; seams make it visible

- **What a transparency flag is.** By default, Lean checks implicit arguments, instance
  arguments and the types of metavariable assignments at `.implicit` transparency, where a plain
  `def` does not unfold. `respectTransparency false` raises the whole declaration to `.default`.
  So each flag marks a plain `def` between two spellings of one object (TD §8, §C16). Because
  the flag covers the whole declaration, it hides *which* step needs *which* constant. `erw`,
  `change`, `show … from` and `id (α := …)` are the same seam, visible at one site.
- **Find the `def` by compiling, not by reading.** Strip every flag, compile once, group the
  errors by declaration, and run leave-one-out over candidate `@[implicit_reducible]` tags. Five
  global and three local tags replaced all 17 flags of one file (TD §1.4, §C16).
- **Name the seam per step.** The seam probe (`dashboard/tools/seamprobe.lean`, TD §8) prints
  `NEEDS [c₁, …]`, the smallest set of constants a step unfolds beyond `.implicit`. Across 75 sites
  most of these sets were Mathlib's quotient and coinvariant machinery. The fix was therefore API
  lemmas, not tags, and 62 of the 75 sites were fixed (TD §C20). Probe the next tactic afterwards:
  a bigger set there means the fix only moved the seam, and a review caught one such case.
- **Tags are debt too.** A global tag changes unfolding in every downstream file, and can break a
  proof that had worked by accident. A tag in a low-level file forces a rebuild of every importer.
  Leave-one-out found dead tags, two of them the owner's (TD §8). Report a new tag up front as
  debt added (TD §6).
- **Prevention and the durable fix.** Give each object one spelling: in one file, 13 of 18 flags
  sat on four spellings of one dual (TD §1.16). The durable fix is often upstream: tagging eight
  Mathlib definitions would free all 22 `set_option` lines of one Mathlib file (TD §C23).

### 7.5 `rfl` lemmas that silently never fire

- Since Lean v4.31, a generated `rfl` lemma gets `@[defeq]` only if its two sides are defeq at
  `.implicit`. Otherwise it gets `@[backward_defeq]`, which `dsimp` ignores unless
  `backward.defeqAttrib.useBackward` is set. `simp` rewrites in dependent positions only through
  `dsimp`, so the symptom is "this simp argument is unused", not an error. About 7,700 such
  lemmas were in the import closure, 5,200 of them Mathlib's (TD §8).
- A hand-written `:= rfl` gets `@[defeq]` through a lenient check. `(rfl)`, `by rfl` and
  `Eq.refl _` get no tag at all.
- `simp [c]` indexes deep into implicit type arguments. `simp [c _]` acts as a per-lemma
  `no_index`, and `simp -index` timed out (TD §8).
- A clean `simpNF` does not prove that a simp lemma fires: run `simp` on its own left-hand side.
- A `useBackward` flag therefore carries a set of lemmas nobody can see.
  `trace.Meta.Tactic.simp.backwardDefEq` lists them.

### 7.6 Measure build time and kernel cost as experiments

- **Wall time is the critical path; CPU time is the work.** Between the port and 2026-09-27, CPU
  fell about 20 % while wall time rose about 13 %, because two files on the path got slower (TD
  §19). Removing debt off the path buys robustness, not speed. A what-if critical path shows
  where a fix pays.
- **Protocol** (TD §19):
  - Cold builds in a separate clone per commit, at least 3 per commit, in alternating order, on
    an idle machine, with no Mathlib module rebuilt.
  - The spread between runs reached 11 s (≤ 5 %), and the first build of a session ran about 9 s
    slow.
  - Compare user CPU; sys time swung between 114 and 228 s per run.
  - Lake rounds module times of 10 s or more to integers.
  - Times taken while agents compile are not evidence.
  - An independent agent recomputes every headline number.
- **Attribution needs deterministic numbers.**
  - Profile per-declaration heartbeats, kernel and elaboration apart, on both sides of a step
    where the source is byte-identical.
  - Bisect upstream with a Mathlib-only probe. Its `[Kernel]` heartbeats are bit-deterministic,
    at 6–10 s per point (65,730 → 30,156,625 raw across one step). A twin under
    `maxHeartbeats N` turns the probe into a pass/fail test.
  - Traps (TD §19): a toolchain bump inside the branch confounds a main-vs-branch comparison; a
    bump commit edits files itself (the ChangeOfGroup slowdown from 14 to 60 s was ours); rule
    out a suspect with a swap test before optimising it.
- **Kernel cost is its own class.** Lean `v4.34.0-rc2` (lean4#14806, attributed by elimination)
  stopped the kernel from reusing equalities it had already proved, so every cross-spelling
  defeq is paid per occurrence (TD §17). Two upstream changes took ShapiroGlue from 11 to 42 s
  and Shapiro from 30 to 58 s. Reproving the affected lemmas at a generality where the spellings
  are cheap to compare, and adding `_eq_trans` equation lemmas, took the cold build from 203.7 s
  to 131.0 s (TD §C21). Elaboration savings barely move a kernel-bound file: halving one file's
  elaboration took it from 61.6 s only to 57–60 s (TD §19).
- **Heartbeats.**
  - Read the profiler root plus the async proof node, never `#count_heartbeats` (TD §15).
  - Profiler heartbeats are not the `maxHeartbeats` scale: 330M raw corresponded to a budget
    of about 220,000.
  - Budgets come from bisection on the final text, and a flag is dropped only with headroom
    (at most 150M raw; TD §12, §15).

### 7.7 Counts: one unit, one target, no hand-typed numbers

- **Keep one unit.** Scoping raised the `set_option` line count from 231 to 590 while the debt
  fell. The `erw` count switched from per call to per rewrite, when 169 calls held 352 rewrites
  (TD §1.12, §C10). Recompute history under one rule, and headline a shape metric while the unit
  changes. The same holds between tools: aftk counts `erw` per call.
- **Compare with the documented target.** 69 header-linter warnings came in with a bump and then
  passed every later "identical to the baseline" check. They had been reported and deferred, but
  the deferral lived only in a PR body (TD §F16). Compare warnings with the documented target, and
  record deferrals where the target is written (TD Maintenance protocol).
- **No hand-typed numbers, and check the prose.** Hand-written tracker prose goes stale, and
  nothing checks it when it is written. On 2026-09-28 five `roadmap.json` entries were false: two
  through typed counts that had drifted or were wrong, three with claims that had never been true.
  Name items, never give counts, and check an entry against the tree when you write it (TD
  Maintenance protocol).
- **Density and coverage.** Compare projects by density, not count (5.9 against 7.1 flags per
  kloc, TD §1.15). In a batched query, read every row's status: 36 of 460 names came back
  `unresolved`, and the batch exits nonzero unless `--allow-partial` is passed (TD §1.5).

### 7.8 Bulk edits and agents

- **Anchor scripted edits** on the construct they govern, never on a line, a first match, a
  backwards walk or a substring. A walk back from an error line took one file from 1 error to 8
  (TD §3.8, §F18).
- **Test every structure parser** on the repo's standard nasty sample first (TD §2.4). The
  docstring-tail trap was hit by three different tools, the third time through a copied walker
  (TD §F2, §F8, §F14). Semantic scanning removes the class, which is the main argument for
  aftk's info-tree approach.
- **Compile every rule in a fan-out packet** before sending it. One wrong `omit` placement became
  17 parse errors over three builds (TD §F17, §6A.1).
- **Throttle compiles machine-wide.** Nine agents once ran 139 `lean` processes and used 28 of
  30 GB (TD §F21). Use one `flock` pool of at most 5 slots, which also applies the build's `-D`
  options (TD §6A.6).
- **Expect restarts.** The resume cache behaves as if keyed on the sequence of calls, so save
  finished results to files. A stopped workflow leaves its compiles running, and `/tmp` is a RAM
  disk that fills (TD §6A.8–9, §F22).
- **Pair every fixer with a skeptic** that re-measures. Review tools and prose too: review found 19
  defects in the `erw` scanner and 31 in a CI radar (TD §5, §6A.5).
- **Port checked work only** into the owner's tree: checksums before writing, tree hash against
  the cold-built clone (TD §3.11). One build per workspace, processes by PID, and the log's
  verdict rather than a pipe's status (TD §4, §F20, §F23).

### 7.9 Upstream candidates: harvest from code, check against upstream, re-check at review

A cleanup leaves behind changes that belong upstream. On 2026-09-28 they were collected into TD
Part IV: 44 Mathlib TODOs, each with the exact change and what it retires here.

- **Harvest from the code as well as the notes.** Every local attribute on a dependency's
  constant (`attribute [local implicit_reducible] X`) is a candidate to tag `X` where it is
  defined. So is every project declaration in a dependency's namespace, and every workaround
  aimed at a dependency's lemma: `rw!`, `simp [c _]`, a universe pin. PR bodies and the ledger
  add the deferred items that the code no longer shows.
- **Check each candidate against upstream master and against open PRs, by name and by file.**
  Searches by name found the in-flight work that turns a proposal into a review: 4 of the 44
  became "review an open PR" and 10 "coordinate first" (TD Part IV M10; M23's #32840 was already known from TD §C23). A file-level
  overlap scan of every open PR adds what a name search misses, such as an open PR that rewrites
  the statements in the target file (TD Part IV M34).
- **Re-check PR states when the list is reviewed, not only when it is gathered.** The owner
  opened #44272 for the top item while the list was being checked, and the first draft still
  said "no open PR" (TD Part IV M1).
- **Read the upstream file's own direction before proposing a tag.** The review parked one tag
  proposal because Mathlib's own TODO asks for a refactor instead. It turned another into an API
  proposal because recent upstream PRs in that file move towards sealed definitions with API
  lemmas (TD Part IV M30, M42; TD §1.7).
- **Keep the content in the ledger and the status in the tracker.** The change, its target file
  and what it retires stay true for months. PR states go stale within days (TD Maintenance
  protocol).

## 8. The comparison, a month on

The repo's instruments grew around the dashboard. Where each stands against aftk:

| instrument | job | aftk at `7fbee03` | natural home |
|---|---|---|---|
| `dashboard/generate.py` | census, scope, attribution, level, trend, annotations, soft `change` | semantic census with scope and declarations | keep for history and judgement; feed it aftk findings and `rdeps` |
| `dashboard/tools/sweep_set_options.py` | cold per-file removal test with options, hashes, timing (TD §14) | — | warm workers (§6.4), with §7.1's checks |
| `dashboard/tools/sweep_erw.py` | per-rewrite `erw → rw`, compile-only (TD §10) | per-call `erw` findings | as above |
| `dashboard/tools/sigcheck.lean` | per-declaration `pp.all` type and value hash | — | an environment-hash command (§9) |
| `dashboard/tools/seamprobe.lean` | constants a step unfolds beyond `.implicit` (TD §8) | — | a daemon command (§9) |
| `dashboard/tools/hbprof.py` | per-declaration heartbeats, async nodes, unfold counters (TD §15) | — (no profiler in the worker) | cold path |

aftk contributed three things. The semantic cross-check found a regex bug that had hidden two
flags from every count (TD §2.1). The declaration-level blast figure is now TD §1.5's rule. And
it produced the leaf list. The removal verdicts of TD §C18–§C21 came from the repo's own scripts
and review agents; no entry in TechDebt's log records using aftk for them. The gap is not in
finding debt. It is in the checks of §7.1–§7.3, and that is where §9 points.

## 9. What aftk could automate or report

Before any of this is filed as an aftk issue, strip every reference to this repo (TD §6B.8: the repo
is secret, so a public report carries a standalone example only).

| # | feature | lesson | fits into |
|---|---|---|---|
| 1 | `erw` per rewrite: one finding per lemma, with the call's `key` and index | §7.7 | scanner |
| 2 | a soft kind for defeq-restating tactics: `change`, tactic `show`, `show … from`, `id (α := …)` | §7.1; info trees rule out TD §F15 | scanner |
| 3 | debt that is not a `set_option`: `@[implicit_reducible]`/`@[reducible]` and their `attribute [local …]` forms, instance priorities, `simp`/`dsimp -index`, `rw!`, `with_unfolding_all` | §7.4, TD §6 ("debt added goes first") | scanner |
| 4 | context on each finding: whether the enclosing declaration has `respectTransparency false`, and whether the site is in a theorem or a definition body (an `erw` in a `def` builds a term) | §7.1, TD §10 | scanner |
| 5 | a `key`-based diff of two scans, additions first | TD §6 | scanner |
| 6 | warnings by message against a declared target | §7.7, TD §F16 | scanner, diagnostics |
| 7 | a `backward_defeq` audit: the lemmas each `useBackward` flag carries, and the `@[simp]` lemmas that are backward-only | §7.5 | environment |
| 8 | environment hashes: per constant, type and proof-erased value, private and generated constants included and classified, coverage printed; a diff of two builds | §7.2 | environment (`rdeps` already loads it) |
| 9 | an absorber check: apply an edit in memory, run the later unifying tactics under `with_implicit` in both texts (flag forced on in flagged declarations), return the verdict and goal hashes | §7.1 | daemon (`probe` already edits in memory and restores) |
| 10 | a seam command: the smallest set of constants a step unfolds beyond `.implicit` | §7.4 | daemon |
| 11 | removal sweeps on warm workers with tiered verdicts: compiles < compiles under the build's options with hashes unchanged < absorber-clean; rejections retested singly; "removable" printed only for the last tier | §7.3, §6.4 | daemon |
| 12 | two-workspace attribution: the same check in two trees, reporting "freed" against "dead all along" | §7.3 | daemon |
| 13 | per-declaration heartbeats with elaboration, kernel and linters apart, async proof nodes included and nested roots counted once | §7.6, TD §15 | cold path |
| 14 | coverage in every summary: modules scanned, names resolved, failures | §7.7, TD §4 | all |
| 15 | an upstream-candidates report: local attributes on a dependency's constants, grouped by the dependency file that defines each; project declarations inside a dependency's namespace; rewrites through a dependency's backward-only `@[simp]` lemmas (`rw!`, `erw`, `simp [c _]`) | §7.9, §7.5 | environment |

Items 1–5 are cheap for an info-tree scanner. Items 8 and 9 cover most of what the reviewer
pipeline of TD §C18–§C20 checked by hand.

**On our side:**
- Pull `17d641f` for the #15 and #16 fixes; this changes the manifest, so it is the owner's call.
- Implement §6.1 in the generator.
- Compare `erw` with aftk by calls.
- Extend the sweeps' drift check from `sigcheck.lean`'s `pp.all` hash to `Expr` hashes over every
  constant (TD §14).
- Keep TD Part IV in step with Mathlib: update an entry when its PR opens, merges or closes. Item 7
  run over Mathlib alone would rank the next tag PRs (TD Part IV M41).

---

## Appendix — leaf debt: flagged declarations with no dependents in CFT (2026-08-25)

Computed with `rdeps CFT <decl> --modules 'CFT.*'` for every flagged declaration whose name
resolved (425 of 461). *dash blast* is the dashboard's import-graph figure for the same item —
the column that this table shows to be uninformative. A snapshot, not a live list: re-derive it
after any restructuring (§6.1 would make the generator do so).

*Update 2026-09-28.* Each row was re-checked against `generate.py --json` by file and
declaration. 9 of the 64 no longer carry a flag or an `erw` and are struck through, with the
campaign that cleared them. The other 55 still do, and all 64 declarations still exist. Levels,
blast figures and dependents are the 2026-08-25 values and were not recomputed.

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
| `DimensionShift` | ~~`shiftUpIter_ihom_iso_one_cokernel_comm`~~ superseded: debt removed 2026-09-25 (TechDebt §C16) | 2 | 56 |
| `DimensionShift` | ~~`shiftDownBaseIhomIso_kernelι_compat`~~ superseded: debt removed 2026-09-25 (TechDebt §C16) | 2 | 56 |
| `DimensionShift` | ~~`indTensorRightIso_hom_comp_normHom`~~ superseded: debt removed 2026-09-25 (TechDebt §C16) | 2 | 56 |
| `DimensionShift` | ~~`indMap_comp_normHom`~~ superseded: debt removed 2026-09-25 (TechDebt §C16) | 2 | 56 |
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
| `TateConnectingReprNegGeneral` | ~~`dualDiffShiftLift_isCocycle`~~ superseded: flag removed 2026-09-26 (TechDebt §C19) | 5 | 2 |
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
