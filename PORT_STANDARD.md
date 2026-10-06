# Port standard: `cft` → `CFT_clean`  (decided 2026-09-29)

What a PR that ports modules from `cft` into this repository must satisfy to be mergeable, and how
each rule is checked. Numbers in this document were **measured** on 2026-09-29 with the tools under
`dashboard/tools/`. The decisions (§3 rules 3 and 7, §5) were taken by Edison on 2026-09-29.

## 0. What went wrong with the obvious standard, and what replaces it

The obvious rule — "no more than N `set_option`/`erw`/`change` per 100 lines" — is a target, and an
agent under a target launders debt: a terminal `exact` that only typechecks at default
transparency, a `have h : T := rfl` / `rw [h]` ladder that walks a goal through a definitional
unfolding one restatement at a time. Those carry the same defeq dependence as a declared
`set_option backward.isDefEq.respectTransparency false in` and are worse, because nothing marks
them. **We measured this on `CFT_clean` itself**: of 870 theorems whose proofs depend on
default-transparency unfolding, only 227 carry a visible marker; 643 are invisible to the
dashboard. `ChangeOfGroup.lean`, cleaned to zero markers in PR #13, has 24 such theorems out of 45.

So the standard does not count markers. It counts **seams**: proof steps that need a plain `def` to
unfold. The oracle is TechDebt Part II §8's: a proof is seam-free if it typechecks at `.implicit`
transparency (only `[reducible]`, `[instance_reducible]`, `[implicit_reducible]` unfold).

Second correction, from Edison: Mathlib's own design forces some of this — a downstream library
pays for upstream definitions that are not `implicit_reducible`. Measured on 642 Mathlib modules in
our area (21 689 theorems): **30.6% of Mathlib's own theorems fail the strict check**
(`GroupCohomology.LowDegree` 57%). Hence the absolute failure rate is not a standard either. What
is: **which definition the proof must unfold**.

## 1. The measurement (`dashboard/tools/seamcheck.py`)

For every theorem in a built module, the tool takes the *stored proof term* and re-runs the
kernel's application rule under `withTransparency .implicit` — every argument type against its
parameter type, every function type exposed as a `∀` — for the whole term, nested arguments
included. (Source-level wrappers such as `with_implicit` cannot do this: the elaborator raises
transparency for application arguments, so `exact ⟨…, rfl⟩` passes at `.implicit`. `Meta.check`
cannot either: it forces `.all`.) A failing theorem is then re-checked at `.default` while
recording every non-implicit constant that unfolds, and that set is minimised leave-one-out to the
**load-bearing set** `L`: the definitions this proof genuinely depends on unfolding.

Each failing theorem is bucketed by `L`:

| bucket | rule | meaning | who fixes it |
|---|---|---|---|
| `rfl-api` | body is `:= rfl` / `:= by rfl` / `Iso.refl _` … | the *intended* unfolding point of a definition — the cure for seams downstream, not debt | nobody |
| `ours` | some `c ∈ L` is a `CFT.*` definition | our construction forces the seam | **we do**: `@[implicit_reducible]` on the def, or an API lemma consumers use instead of unfolding |
| `convention` | `L ⊆ C` (Mathlib convention set) | Mathlib-grade: Mathlib's own theorems unfold the same things | nobody (soft) |
| `upstream` | otherwise (non-`CFT` constants Mathlib-grade proofs do not unfold) | Mathlib's design forces it here | roadmap entry / Mathlib PR; not budgeted |
| `unknown` | not captured (rare) | — | inspect |

`C` = the 3057 constants that Mathlib's own theorems unfold at default transparency, measured on
642 modules / 21 689 theorems of `RepresentationTheory`, `Algebra.Homology`, `GroupTheory`,
`Topology.Algebra.{Group,Module}`, `CategoryTheory.Limits.Shapes`, `Algebra.Category.{ModuleCat,Grp}`,
`Algebra.Module.Submodule`, `LinearAlgebra.Quotient` (`dashboard/convention.json`, regenerated with the
tool, never hand-edited). Most frequent: `Function.Injective`, `Set.Subset`, `Set.range`,
`Quotient.mk`, `Eq.mpr`, `CategoryTheory.eqToHom`.

Cross-cut: **declared** (the theorem carries a core `set_option … in` marker — anywhere in the
block Lean attaches to it, since the marker must sit *above* the docstring and attributes — or
inside its proof, or its file carries a file-level core option) vs **hidden** (no marker). `erw` and
`change` are recorded but do **not** declare a transparency seam: a `change` anywhere in a proof
must not launder an unfolding of one of our definitions (checker bug found by a worker on
2026-09-30; the classifier itself was corrected on 2026-10-01 in task
`port-profinitecohomology-l01-2-3`, where `erw`/`change` stopped implying `declared` — `erw` has
rule 5). They are still reported, per failing theorem, in `weak_markers`.

Cost: ~2 ms per theorem; loading a module dominates (20–60 s, one process per module; a whole
slab can be checked from one process that imports the slab's aggregate module).

## 2. Where the two trees stand (2026-09-29)

| | `CFT_clean` (164 modules, 87 730 lines, 1645 theorems) | wave-1 port material (67 modules, 17 852 lines, 434 theorems) |
|---|---:|---:|
| theorems failing the strict check | 870 (52.9%) | 178 (41.0%) |
| … declared / hidden | 227 / 643 | 34 / 144 |
| `rfl-api` (excluded) | 23 | 5 |
| hidden `ours` | **357** | **69** |
| hidden `upstream` | 64 | 18 |
| hidden `convention` | 192 | 45 |
| hidden `ours` per 100 theorems | **21.7** | **15.9** |
| hidden `ours` per 100 lines | 0.41 | 0.39 |
| top `ours` definitions | `shiftUpShortComplex`×39, `completeStandardComplex`×32, `shiftUpInvariantsShortComplex`×24, `completeStandardComplexRestricted`×22, `shiftDownShortComplex`×19 | `ProfiniteCohomology.qm`×5, `completeStandardHomComplex`×4, `Cup.Phi`×3, `Cup.Psi`×3 |

Two consequences. The port material is **not dirtier than the repository it lands in** on the
only metric that is ours to fix. And the fix for an `ours` seam is at the *definition*: a proof
that "must unfold `shiftUpShortComplex`" is repaired by tagging that definition
`@[implicit_reducible]` (or giving it `_X₁`/`_f`/`_g` API lemmas), not by rewriting the proof.

**But tagging is not a silver bullet** (`dashboard/tools/seam_cover.py`, greedy cover over the
hidden failures' residual sets after accepting Mathlib conventions; computed with the 12-module
convention set, so its `upstream` rows are upper bounds):

| | `CFT_clean` (632 hidden, captured) | wave-1 (137) |
|---|---:|---:|
| residual empty → already Mathlib-grade | 91 | 18 |
| residual = our definitions only → fixed by tagging | **173** (25 defs cover 60; 153 defs cover all) | **21** (32 defs) |
| residual mixes our and upstream definitions | 194 | 50 |
| residual = upstream only | 174 | 48 |

So roughly a quarter of the hidden seams are ours to remove by tagging, a third are Mathlib's,
and a third need both. Tagging our top-5 definitions (`shiftUpShortComplex`,
`shiftDownShortComplex`, `TotalComplexQuasiIso.column`, `completeStandardComplex`, `IsInduced`)
makes 34 theorems Mathlib-grade in `CFT_clean`; the curve flattens fast after that.

*Convention set.* First measured on 12 modules (250 constants), re-measured the same day on 642
modules (3057 constants); the table above uses the broad set. The re-measurement moved 106 of
`CFT_clean`'s hidden seams from `upstream` to `convention` (`Set.Subset`, `Quotient.mk`,
`Function.Bijective` …) and left `ours` unchanged at 357 — the `ours` bucket does not depend on the
sample, which is why rule 3 is stated on it. The remaining top `upstream` constants are genuine
Mathlib design points (`Rep.barResolution`×18, `tateCohomologyFunctor`×15,
`Rep.quotientToInvariantsFunctor`×6) — roadmap material, not budget.

## 3. The rules

A port PR is one import-closed slab of modules (proposed: 50–120). It is **unmergeable** if any
of the following holds. Rules 1–6 are machine-checked in the merge worktree; 7–8 are the reviewer's.

1. **Global options.** Any file-level `set_option` (core *or* linter) or file-level `attribute [-instance]` /
   `attribute [local instance]` that a PR *adds*. Zero tolerance for new ones; a line that a pre-existing module
   already had at the merge base is inherited debt the dashboard tracks (added 2026-09-30: touching an existing
   Foundations module to tag a wrapper must not require clearing its inherited file-level lines first).
2. **Hidden `ours` seams.** Every theorem in the slab whose load-bearing set contains a `CFT.*`
   definition must be *declared*: either the definition is tagged `@[implicit_reducible]` (then it
   is no longer a seam) or the theorem carries the visible marker **and** an entry in
   `dashboard/annotations.json` with `cause: construction` naming the definition and the restructure
   task. Undeclared `ours` seam → fail. Hidden seams that a module *already had* before the port
   (`dashboard/seam-baseline.json`, 372 theorems in 84 pre-existing modules, measured 2026-09-29) are inherited
   debt tracked by the dashboard, not this PR's: touching an existing module to tag a wrapper does not
   oblige the PR to clear that module's inherited seams. The baseline only shrinks — it understates
   several modules (re-measurements: `dashboard/remeasure/<Module>.json`; Deflation has 40 hidden
   `ours`, listed 6), which the computed exemption below makes harmless. Because the 2026-09-29 baseline run was partial for 44 modules (early checker bugs),
   the gate also exempts any theorem whose source text is unchanged since the merge base: an unchanged theorem
   cannot have gained a seam from the PR. The same exemption covers pre-existing *declared* seams that were
   never annotated. This is the rule that makes laundering pointless: the
   checker sees the seam whatever the surface syntax.
3. **Attempt budget per definition** (decided 2026-09-29, replacing the count ratchet). The unit of
   debt is the **load-bearing definition** the checker names, not the theorem: 39 theorems that
   must unfold `shiftUpShortComplex` are one problem. Every `CFT.*` definition that appears in a
   seam gets **the same attempt: at most 25 tool calls within one worker session** — tag it
   `@[implicit_reducible]` if it is a transparent wrapper and rebuild its dependents, or give it the
   API lemma(s) consumers should use and repoint the failing proofs, or a small restructure of the
   definition. The outcome is written **once**, as `dashboard/definitions/<Fully.Qualified.Name>.json` — one file per
   definition, so parallel chunks never edit the same file (the shared `dashboard/definitions.json` caused
   merge races on the first evening and is legacy, still read):
   `{"definition": "<def>", "verdict": "tagged"|"api-lemma"|"restructured"|"deferred"|"difficult", "tried": [{"fix", "outcome",
   "evidence"}], "reason", "task", "date"}}`. A `difficult` verdict must list what was tried, what
   broke (build error text, `with_implicit` test), and why the seam is *intrinsic*. A fix that is known and
   verified but lands in another task (e.g. the tag belongs in a module another task is cleaning) is
   `deferred`, with `task` naming it — never `difficult`. Every later seam on
   that definition cites the verdict and moves on — no repeated spend, no per-theorem budget, no
   count cap. The gate (`mode: attempt`) fails a declared `ours` seam whose definitions lack a
   complete verdict; the reviewer judges whether the record is honest. The dashboard tracks the
   `difficult` list and its trend; it *is* the roadmap of construction problems to fix later.
4. **`upstream` seams** are unlimited but must be annotated `cause: upstream` with the Mathlib
   declaration named; a slab adding > 20 gets an attention flag (roadmap check), not a block.
5. **Zeros that cannot be laundered:** new bare or `cited` `sorry` (`admit`, `stop` and `sorryAx` are bare `sorry`, whatever comment follows; licensed list frozen at 6 against the merge base — an entry may only be removed, by `python3 scripts/sorry_check.py --discharge <Module> <tag>`, once its sorry is really gone, and a `cited` → `proof:` retag is not a discharge; a substantive proof may be deferred as `sorry -- proof: <task-id>` with the follow-up task filed in the same contribution — absent at the merge base, kept `open`, naming the module in its title/summary/description, never a slab finalize — tracked by `scripts/sorry_check.py`, never counted as licensed, and never allowed into a slab PR: every slab finalize blocks until `--tracked-json` prints `[]`; the bump's `BUMP:` form is retired; Edison's decision of 2026-09-30, ff-core's convention), new `axiom`,
   linter warnings in changed files (`CFT_clean` sits at 2), statement changes — new files vs the `cft` source, files that already
   existed here vs the merge base — modulo the alias-retirement map (`scripts/sigdiff.sh`-style check), `erw` where `rw` works
   (`dashboard/tools/sweep_erw.py` decides).
   **Reshaped subsystem (Edison's ruling, 2026-09-30).** Mathlib #41144 absorbed and restructured cft's
   continuous cohomology (`Action (TopModuleCat k) G` → `TopRep k G`, functor-level → object-level
   `continuousCohomology`). The modules listed in `tasks/sources/reshaped_modules.json` follow Mathlib's
   API: their statement specification is `port-source` modulo the correspondence table of
   `tasks/sources/CONTCOHOM_TOPREP.md` §2, with declaration names, hypotheses and mathematical content
   preserved and nothing weakened beyond what the table forces. Material that duplicates what Mathlib
   now provides is deleted, not re-added, and every dropped declaration is recorded under the module's
   `dropped` entry with its reason. The gate prints each reshaped statement for the reviewer instead of
   failing, fails on an unrecorded disappearance, refuses the retired `ContinuousCohomologyBasic`, and
   fails a new `CFT/` module with no `port-source` counterpart unless it lives under `CFT/ForMathlib/`
   or is recorded under `new_modules` — rule 5 cannot be dodged by renaming a module.
6. **The ledger only shrinks by removal.** A seam leaves the ledger when the checker no longer
   finds it; an annotation may never be deleted while the checker still finds the seam.
7. **Long proofs** (reviewer; decided thresholds **40 / 100 / 200**): every tactic proof > 40 lines
   answers Edison's three questions in a short comment next to it — is this length necessary; if
   yes, is there a general lemma to extract or a construction to fix; is the strategy suboptimal
   or circular — and acts on the answer. > 100 lines: an extraction attempt is mandatory or the
   intrinsic length is justified in writing; a suspected construction problem becomes a filed
   task. > 200 lines: parked for Edison. (In the 1099 modules: ~1000 proofs > 40, ~200 > 100,
   ~25 > 200.)
   ("Circular" can only mean strategy — the kernel forbids the real thing — so the reviewer checks
   that an extracted lemma is not proved from the theorem it serves.)
8. **§C18 style** (reviewer): no terminal non-`implicit_reducible` `exact` tricks, no
   `have`-then-`rw` chains that abuse defeq on equation types, cookbook-consistent translations,
   `TechDebt.md` Part I §3/§9/§10/§12/§14 as written.

## 4. What the agents are told

The gate measures transparency dependence, so hiding a seam buys nothing and costs the annotation.
A declared `set_option … in` with a cause is acceptable; a semireducible terminal `exact` or a
`have`/`rw` ladder is a rejection. Prefer fixing an `ours` seam at the definition
(`@[implicit_reducible]`, API lemma) over marking every consumer. `erw` only after `rw` fails.
Read `TechDebt.md` Part I before touching Lean.

**External references for a deferred `sorry` (Edison, 2026-10-06).** When a `sorry` concerns **Pontryagin duality**, the `data/` directory of `https://github.com/shosonoda/pontryagin/tree/main/data` is a sanctioned mathematical reference (the statements, tables and definitions it records) — consult it only to understand the mathematics. **Do not read, open, or copy any Lean (`.lean`) code from that repository**: its code is low quality, must never inform our proofs, and any fetch is restricted to the `data/` path. The proof we land stays our own work, matching `cft`.

## 5. Effort (decided)

No pilot: the full port, slabs of 50–120 modules, cost ceiling **$3000**. Up to 3 worker sessions
per module for port + cleanup, a 4th only for a mandated lemma extraction; beyond that the task is
parked with a report. `@[implicit_reducible]` on our own definitions is **allowed for transparent
wrappers** (`ShortComplex.mk` of known maps, functor composites, iso relabels); the reviewer
confirms the definition is a wrapper and the full build stays green, and the tag is listed in the
PR. The tag goes in the *defining* module even when that module already exists in this repository —
that is the expected case, and rules 2 and 5 are written so that it costs nothing extra. Reviewers at Opus 5 *high* (rules 7–8 are judgment; the bump's reviewers at medium returned 3
request_changes in 449).

## 6. Decisions log

2026-10-06 (Edison): for a deferred `sorry` about **Pontryagin duality**, the `data/` directory of `shosonoda/pontryagin` (`https://github.com/shosonoda/pontryagin/tree/main/data`) is a sanctioned mathematical reference; its Lean code is explicitly **off-limits** (low quality — never read or copy it; restrict any fetch to `data/`). See §4. This note is given to the tend workers and the operator.

2026-10-01: `dashboard/tools/seamcheck.py` marker detection fixed in both directions — a core
`set_option … in` is now found wherever Lean accepts it (the old regex required it to sit exactly
three lines above the `theorem`, so a normal multi-line docstring hid it), and `erw`/`change` no
longer imply `declared`. So that no landed module goes red because the *classifier* changed, the
gate treats a seam as inherited — dashboard-tracked, not charged — when its declaration is
**byte-identical to the merge base** (`dashboard/seam-baseline.json`'s judgement, computed instead
of listed), on both the hidden and the declared-but-unannotated branch
(`scripts/port_gate_check.py`'s `inherited_theorem`, landed concurrently by
`port-profinitecohomology-contcochain-api-2`'s sibling session and kept as the single
implementation when the two branches merged). A declaration the PR edits is charged exactly as
before. Measured fallout on the 17 ProfiniteCohomology/Cup modules that have
`change`/`erw`-only proofs with failing seams: 1 seam reclassified hidden
(`NegativeStandardComplex::negDiff_comp_negDiff`, needs `negDiff`) and 1 reclassified declared
(`TateNegOneNaturality::normShortComplex_range_toCycles`, already baselined); the repo-wide
re-measurement and the dashboard regeneration are task
`port-profinitecohomology-contcochain-api-2`. Regression test:
`python3 dashboard/tools/test_seamcheck_markers.py`.

2026-09-30 (worker `port-profinitecohomology-contcochain-api-2-1-1`, for review): **a seamcheck
timeout is not a pass, and the seam baseline does not grow.** Two findings, both measured.

*(a) The gate could pass on an empty measurement.* `dashboard/tools/seamcheck.py` reported its rows
through the Lean `run_cmd`'s message log, and a `run_cmd`'s message log *and* standard streams are
isolated by the command elaborator until the command finishes (measured: a `run_cmd` that writes
`IO.getStdout` then sleeps 12 s shows the line after 12 s; a write to a real file handle shows it at
once). So the driver's `subprocess` timeout killed Lean and collected **zero** rows, and
`port_gate_check.py seams` read `hidden ours 0` off that. On `CFT.ProfiniteCohomology.Deflation`
(6829 lines) the full check takes ~44 min against the gate's 1500 s budget, so the gate passed the
module twice on no evidence. Fixed: rows are streamed, flushed per declaration, to
`$SEAMCHECK_ROWS` and read back even after a timeout (Deflation at `--timeout 150` now yields 21
declarations instead of 0); the gate's per-module budget is `${PORT_GATE_SEAM_TIMEOUT:-3600}`; and a
module that timed out or errored is **unmeasured** and fails rules 2–4, with
`PORT_GATE_ALLOW_UNMEASURED=1` as an explicit, loudly warned escape that a worker must report.
Regression tests `scripts/test_port_gate_unmeasured.py`, `scripts/test_port_gate_inherited.py` run
at the head of `scripts/port-gate.sh` (a broken checker is a silent pass).

*(b) `seam-baseline.json` understates Deflation — and it does not matter.* The full measurement
(`dashboard/remeasure/CFT.ProfiniteCohomology.Deflation.json`) finds 160 Prop-typed declarations,
89 failing, **40 hidden `ours`** where the baseline lists 6, plus 12 declared-but-unannotated. The
gate's verdict on all of them is *inherited*: 6 by the list, 34 + 12 by the computed
byte-identical-to-merge-base exemption (2026-10-01) — **0 charged**. So rule 2's shrink-only clause
stands and the list stays as it is; the 40 remain dashboard-tracked debt (load-bearing definitions:
`Foundations.infTransCoeffIso`/`infTransCoeffLinearEquiv`/`resSymmResHom`,
`ProfiniteCohomology.DeflationComp`/`DeflationNaturalitySquare`/`coeffNormNormKer`). One real gap
was found and closed: `decl_block` only recognised `theorem`/`lemma`, so a *named instance* carrying
an inherited seam was charged anyway (`coinflationHomology_bot_isIso` here); it now recognises
`instance`/`def`/`abbrev`. An *anonymous* instance still has no source block and can only be
exempted by the list — that is the one case for which the baseline may need a (shrink-only-violating)
addition, and none is needed today.

2026-09-29 (Edison): first `ours` budget 10 → 4 per 100 theorems, step 2 per slab — **superseded the same evening by the per-definition attempt budget (rule 3): ≤ 25 tool calls, ≤ 1 session per load-bearing definition, checkable `difficult` records, no count cap**; long-proof
thresholds 40 / 100 / 200; `implicit_reducible` allowed for transparent wrappers with reviewer
confirmation; no pilot — full port in slabs of 50–120, $3000 cap. Still open: PR cadence (default:
one open at a time, cut when a slab lands) and whether the reviewer runs at Opus 5 *high*
(default here: yes).
