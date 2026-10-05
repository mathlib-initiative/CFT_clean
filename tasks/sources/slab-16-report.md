# Slab 16 report — 29 modules (levels 41–43)

Task `port-slab-16-finalize` (worktree_000445, base `1525348f1`), 2026-10-06. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **No Lean change.** The finalize adds this report, `dashboard/slabs/slab-16.json`,
the harvest (§7, TechDebt §P16/§F43) and one non-blocking follow-up, `port-slab-16-followup-1` (§4).

The task's generated list holds 53 modules; **28 of them are present, plus `TateNakayama.Theorem`** (chunk `port-tatenakayama-l43-1`,
not in the generated seamcheck list) = the title's 29. The other 25 (`ClassFormations.{CofinalLayer*, CofinalNonposGenuineGammaRel,
CofinalPosLayerTransitionNaturality, FiniteNakayamaTatePontryaginNatDefl*, NakayamaTateNonpos*}`, `Duality.FiniteLayerPairingReconcileHomSlotNonpos`)
import a part aggregator and were re-levelled by the operator to levels 62–66 (`port-classformations-l62-1` … `-l66-1`, `port-duality-l66-1`;
the moves are in the chunks' notes); `port-classformations-l41-1`, `-l42-1` and `port-duality-l43-1` ended empty.

**PR base.** `main` is at `392e92e5c` (PR #34, slab 14) = `git merge-base main HEAD`; the slab-15 PR has not been merged, so the
`port/cft` → `main` diff still carries slab 15's window (measured in report-15). **25 of the 29 modules are already on `main`**
(landed early in slab 14's window, measured there, report-14), **4 are new**: `TateNakayama.Theorem`, `Triviality.Sylow`,
`ProfiniteCohomology.ContinuousInfRes{FixedRep,Stabilisation}`. Since slab 15's measured base `7a108fcbf` the window adds those 4 and
**8 debt-touched files** (§F40 batches 12–14), measured below as extras; `ContinuousInfResRecColim{,Generic}` changed only by
slab 15's own finalize fix (report-15 §3). `git diff --stat 7a108fcbf HEAD -- CFT/`: 14 files, +4172/−271. Every check was run
against `port/cft` and `392e92e5c`.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` (`.lake/worker-build.log`) | `Build completed successfully (4792 jobs)`; the only warning is the licensed `ResCupCompat` sorry |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`) | `GATE PASS (no changed Lean files)`; `SORRY GATE PASS: 1 licensed sorries (baseline 1), 0 tracked` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-16-seams.json <29 files>` | both bases: `236 theorems in 29 module(s); hidden ours 0; declared ours 3; mode attempt; uncaptured ours-blocked OK 2` → `rules 2-4 OK` |
| rules 2–4, window extras | same over `.lake/pr-extra-seams.json` (8 files, `--upstream superset-ours`) | both bases: `170 theorems in 8 module(s); hidden ours 0; declared ours 1; mode attempt; uncaptured ours-blocked FAIL 1` → `rules 2-4 OK`; one superset row re-measured in `min` mode and cleared (`TateCorGroupIso.tateComplexCoindHomIso_relabel_compat`: 6 ours → `relabelStandardHomComplex{Iso,XIso}`, both `api-lemma`, 250 s); the FAIL row is inherited (§4) |
| statements | `PORT_GATE_BASE=392e92e5c python3 scripts/port_gate_check.py sigdiff port-source <4 new>`; `PORT_GATE_BASE=7a108fcbf … sigdiff 7a108fcbf <8 extras>` | `rule 5 OK` in 4 and 8 files; 2 reshaped modules print 6 statements (§2) |
| slab-level ledger check | every declared row naming an `ours` constant against `dashboard/definitions/` and `annotations.json` (`.lake/fin/analyse.py`) | OK — 4 such rows, all annotated `construction`, every named definition has a non-hollow verdict (§3) |

## 2. What is in the slab

* **29 modules landed**, 11.3 kloc, by 12 non-empty chunk tasks (`port-{classformations,profinitecohomology,profinitecup,tatenakayama,triviality}-l41..l43-*`).
  New against `main` (3.9 kloc): `TateNakayama.Theorem` (3081 lines; `port-tatenakayama-l43-1`), `Triviality.Sylow` (318; `port-triviality-l42-1`),
  `ContinuousInfResFixedRep` (283) and `ContinuousInfResStabilisation` (209; `port-profinitecohomology-l41-1`, both reshaped).
* **Reshaped statements: 6** (sigdiff), each against `CONTCOHOM_TOPREP.md` §2: `(continuousCohomology k X n).obj Y` →
  `continuousCohomology n Y`; `fixedRepTop B U` → `(relInvariantsFunctor k U).obj (discreteModel B)`; `descentLayerCoeffIso`'s codomain
  `(Action.res (TopModuleCat k) φ…).obj X` → `TopRep.res (contHom φ …) X`. **Reviewer:** `isZero_continuousCohomology_res_fixedRep_of_isZero_quotient`
  omits the section instances `[CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]` and `isZero_continuousCohomology_fixedRep_of` omits
  `[T2Space G]` (unused — `unusedSectionVars`; hypotheses dropped, the statements are stronger); recorded in `reshaped_modules.json`. No
  declaration dropped.
* **Retirement map: 6 rows added** — `ProfiniteCohomology.fixedRep` → `Rep.quotientToInvariants` (partially qualified spelling, §C4;
  `port-triviality-l42-1`) and five whole-application keys `restrictedShortComplex_shortExact <hS> <H>` → `(Rep.shortExact_res H.subtype).2 <hS>`
  (§C15; `port-tatenakayama-l43-1`), one of them carrying port-source's line break and indentation in the key.
* **Window extras** (8 files): `Foundations.{ChangeCompat, CoindHomTensorIndDuality, CompleteResolutionComparisonExplicit,
  CompleteResolutionTateBridgeCoind, DiagonalHomEquivComp, TateCorGroupIso}`, `ProfiniteCup.LayerEvalPairingBridge` (debt tasks) and
  `Foundations.Sylow` (+7 lines: the `isProP_iff` API lemma, `port-triviality-l42-1`). Debt reduction against `7a108fcbf` (comments
  stripped, `.lake/fin/static.py`): `set_option … in` 28 → 8, `erw` 19 → 12, `implicit_reducible` 4 → 7. `port-debt-classformations-restricteddeflationneg-1`
  changed no Lean (floor reached: statement-level seams; three `difficult` verdicts on Mathlib defs).
* **Ledger.** 53 verdict files name a slab-16 chunk: **32 `tagged`, 19 `api-lemma`, 2 `difficult`** (22 tagged / 11 api-lemma / 2
  difficult landed in slab 14's window with `-l41-2..-l43-2`, `profinitecup-l43-1`; this window: `tatenakayama-l43-1` 10 tagged + 7
  api-lemma, `triviality-l42-1` 1 api-lemma). The window's debt tasks add 3 tagged (`tatecorgroupiso-1`) and 3 `difficult` on **Mathlib**
  definitions (`CategoryTheory.ShortComplex.moduleCatLeftHomologyData`, `HomologicalComplex.shortComplexFunctor`, `HomologicalComplex.cycles`;
  `restricteddeflationneg-1`, each naming its consumers and the leave-one-out probe). Ledger-wide: 2086 verdicts (1617 tagged, 419
  api-lemma, 24 restructured, 26 difficult, 0 deferred).
* **Gate/tool commits in the window**: none (`git log 7a108fcbf..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`).

## 3. Declared rows and their verdicts (rule 3)

Slab, declared rows (7): three Mathlib-only (`TateLESBoundaryZeroSnakeMixedCore.unMixedSnakeTgtReconcile`, `TateNakayama.inv_tateRes_class`,
captured; `unMixedSnakeSrcReconcile`, uncaptured `DEFAULT-FAIL`, prefix of 150 constants with no `CFT.*`, annotated `upstream`), and four
naming `ours` constants, all annotated `construction` with complete verdicts:

| row | captured | definitions (verdict, task) |
|---|---|---|
| `TateLESBoundaryZeroSnakeSourceTopology.unLayerHomologyEquiv_unSnakeQ` | yes | `unSnakeCycleLift` (difficult), `unSnakeScNegOneMor` (difficult), `unSnakeNormKer` (api-lemma), `kerUnLayerNormToTate` (api-lemma) |
| `TateLESBoundaryZeroSnakeSourceTopology.unSnakeCycleLift_continuous` | yes | `unSnakeCycleLift`, `unSnakeScNegOneMor` (difficult, `port-classformations-l41-3`) |
| `TateProfiniteZeroSnakeTargetProjection.snakeTargetInducedMap_layerQuotMap_mk` | yes | `coeffInvariantsMapG` (api-lemma, `-l41-4`) |
| `TateNakayama.Theorem.nakayamaPairing_shift_fold` | no (`DEFAULT-FAIL` prefix) | `splittingInclMap'` (restructured), `splittingIncl`, `splittingAug` (api-lemma, `-l43-1`), `Cup.tateCup` (difficult, `port-cup-l22-1-1-1`) |

**The two `difficult` verdicts of the slab** (both `port-classformations-l41-3`, landed in slab 14's window): `unSnakeCycleLift` — a
subtype literal into the degree-`(-1)` cycles of `tateComplex`; `unSnakeScNegOneMor` — a composite of `tateComplexScNegOneIso.inv` and
`isoSc'.inv`. Evidence: `seamprobe.py … --assume` all four definitions → both consumers still FAIL, the residual set is Mathlib's
`shortComplexFunctor'`/`natIsoSc'`, `ConnectData`, `chainsIso₀`, `ShortComplex.isoMk`; an `_τ₂_apply` API lemma would be proved by the
same unfolding (relocation). `nakayamaPairing_shift_fold` cites `Cup.tateCup`'s `difficult`, which TechDebt §F37 lists among verdicts
judged "not load-bearing" on another consumer; here the row is uncaptured and declared, the gate does not judge it, and its
annotation already names `construction` (reviewer item 3).

Window extras, declared rows (7): `TateCorGroupIso` ×5 (four `upstream`, one `construction` with verdicts, see §1),
`DiagonalHomEquivComp.diagonalSuccIsoFree_hom_hom_single` and `CompleteResolutionComparisonExplicit.coaug_dualXIso_one` (`upstream`).

## 4. Hidden and uncaptured rows

* **Slab: 5 uncaptured rows.** Two declared (§3). Three hidden in `TateNakayama.Theorem`: `splitDeltaSq_eq_cup` (`needs_ours [Cup.tateCup]`)
  and `tn_nakayama_tate_naturality` (`[CompleteResolution.homologyIsoOp, Cup.tateCup]`) — in-run ours-blocked check **OK** (297 s, 36 s):
  not seams; `tensorHom_id_comp_apply` — no `ours` constant. No `hb-timeout` row. Hidden rows with `needs_ours`: these 2 only.
* **Extras: one decided hidden `ours` seam, inherited.** `CompleteResolutionComparisonExplicit.fNegMid_hom_single_mem`: undeclared,
  uncaptured, `needs_ours [fNegMidMap, fNegMid]`, **ours-blocked FAIL** (47 ms): `change (fNegMidMap H (single c 1)).coeff e = _` crosses
  `fNegMid`'s `Rep.ofHom ⟨fNegMidMap H, …⟩` body. Its twins `fNegMid_hom_single_not_mem` and `fNegMid_norm` are captured hidden rows on
  the same two definitions; none has a verdict. All three are text-identical to the 2026-08-16 Foundations baseline
  (`inherited_theorem` True against `392e92e5c` and `7a108fcbf`), so the gate charges nothing; the debt task that touched the module
  reported "hidden ours 0" from the gate line (TechDebt §F43). Not changed here (the task forbids Lean edits unless the slab-level
  check fails, and the module is imported widely); **`port-slab-16-followup-1`** (non-blocking, `depends_on: []`) carries the cure
  (an `fNegMid_hom_apply` rfl lemma or a tag, `rw` instead of `change`, verdict files).
* The superset-ours run lists 33 undeclared extras rows with a non-empty `needs_ours` (`ChangeCompat` 12, `CompleteResolutionComparisonExplicit`
  11, `Foundations.Sylow` 6, `TateCorGroupIso` 4): unminimised, all inherited, none charged against either base. They are the modules'
  baseline debt, listed for the next debt pass.

## 5. Per-module measurements

Slab (`.lake/slab-16-seams.json`, `--upstream min`). `where`: `new` = new in this PR, `main` = unchanged on `main`. `erw` and
`set_option … in` count occurrences outside comments.

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityCoeffNaturality` | main | 487 | 16 | 2 | 2 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.FlexibilityConeLegProjection` | main | 171 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundary` | main | 179 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryNegContinuity` | main | 498 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryPeel` | main | 213 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZero` | main | 101 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeCoeff` | main | 148 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeDeltaContinuity` | main | 303 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeMixedCore` | main | 297 | 3 | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 2 |
| `ClassFormations.TateLESBoundaryZeroSnakeMixedTargetReconcile` | main | 224 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeMixedU` | main | 283 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.TateLESBoundaryZeroSnakeSourceTopology` | main | 508 | 12 | 5 | 3 | 2 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.TateLESBoundaryZeroSnakeTargetProjection` | main | 226 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeTargetTopology` | main | 698 | 14 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateLESCompositeZero` | main | 665 | 14 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESResidualNormColumnTate` | main | 122 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESUNNormQuotZeroLimitExact` | main | 247 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESUNResidualIntersection` | main | 115 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESUNResidualQuotZeroTermIso` | main | 489 | 10 | 4 | 4 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.TateProfiniteZeroSnakeTargetProjection` | main | 283 | 4 | 4 | 3 | 1 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.UNNormZeroLiftFibreSystem` | main | 326 | 8 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNRelSourceZeroFibreSystem` | main | 277 | 6 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSourceFlexibilityContinuity` | main | 246 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResFixedRep` | new | 283 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResStabilisation` | new | 209 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.LayerColumnDelta` | main | 183 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.LayerTerm2FirstFactor` | main | 144 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.Theorem` | new | 3081 | 80 | 44 | 42 | 2 | 4 | 0 | 10 | 2 | 2 |
| `Triviality.Sylow` | new | 318 | 8 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **11324** | **236** | **82** | **75** | **7** | **5** | **0** | **19** | **2** | **8** |

Seam totals (`seam_report.py`): 82 strict failures (34.7 % of 236), declared 7, hidden 75; buckets (hidden only): ours **0**, upstream 13,
convention 58, unknown 3; all failures: ours 3, upstream 13, convention 60, unknown 5; 1 `:= rfl` API lemma excluded. Top non-convention
upstream constants: `CategoryTheory.Iso.toLinearEquiv` ×4, `tateCohomologyFunctor` ×2, `piFinTwoEquiv` ×2. (`seam_report.py`'s module
table shows only the top 25 rows; the table above is from the JSON.)

Window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`; `mod` = on `main` and edited since):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Foundations.ChangeCompat` | mod | 2367 | 65 | 36 | 36 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Foundations.CoindHomTensorIndDuality` | mod | 352 | 10 | 5 | 5 | 0 | 0 | 0 | 0 | 5 | 0 |
| `Foundations.CompleteResolutionComparisonExplicit` | mod | 715 | 32 | 14 | 13 | 1 | 1 | 0 | 0 | 3 | 1 |
| `Foundations.CompleteResolutionTateBridgeCoind` | mod | 591 | 13 | 11 | 11 | 0 | 0 | 0 | 3 | 0 | 0 |
| `Foundations.DiagonalHomEquivComp` | mod | 132 | 5 | 4 | 3 | 1 | 0 | 0 | 0 | 4 | 1 |
| `Foundations.Sylow` | mod | 1010 | 27 | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.TateCorGroupIso` | mod | 1050 | 15 | 10 | 5 | 5 | 0 | 0 | 3 | 0 | 6 |
| `ProfiniteCup.LayerEvalPairingBridge` | mod | 252 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **6469** | **170** | **100** | **93** | **7** | **1** | **0** | **7** | **12** | **8** |

## 6. Long proofs

Each chunk answered the three questions in its notes. Declaration spans > 40 lines (statement + docstring + proof, `.lake/fin/spans.py`)
in the 4 new modules: `TateNakayama.Theorem` 11, each with a "Length (~N lines): necessary … not circular" comment inside the proof;
one span over 100, `nakayamaPairing_shift_fold` (128; proof ≈ 100 after extracting `tensorHom_id_comp_apply`, comment present).
`ContinuousInfResFixedRep.isZero_continuousCohomology_fixedRep_of` (48) and `ContinuousInfResStabilisation.finite_continuousCohomology_one_res_openSubgroup_…`
(44) are statement-heavy (proofs < 40). Over 100 in the extras, all inherited and without a comment: `ChangeCompat.conj_cor` (141),
`Foundations.Sylow.exists_isProSylow` (106), `TateCorGroupIso.tateCohomologyCoindIso_relabel_naturality` (168, kept `maxHeartbeats` with a
`perf` annotation) — reviewer item 4. None over 200.

## 7. For the PR reviewer

1. The 6 reshaped statements (§2) against `CONTCOHOM_TOPREP.md` §2, including the dropped unused section instances in `ContinuousInfResFixedRep`.
2. The 6 retirement-map rows (§2), in particular the line-broken whole-application key.
3. `nakayamaPairing_shift_fold` cites `Cup.tateCup`'s `difficult` verdict (TechDebt §F37); uncaptured and declared, not judged by the gate.
4. Inherited long proofs without a three-questions comment in debt-touched extras (§6).
5. The inherited hidden `ours` seam `fNegMid_hom_single_mem` and its two twins (§4), carried by `port-slab-16-followup-1`; and the three
   `difficult` verdicts on Mathlib definitions from `restricteddeflationneg-1` (§2).
6. Harvest (TechDebt §P16, §F43): 12 tasks marked `harvested: port-slab-16-finalize`; `git diff --stat TechDebt.md` 66+/6−, per-§ ≤ 5 lines.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-16-seams.json <the 29 present modules>` — 2026-10-06 00:47–00:55 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`).
* `seamcheck.py … --jobs 12 --upstream superset-ours … --out .lake/pr-extra-seams.json <8 window modules>` (in parallel, 00:47–00:49).
* `PORT_GATE_BASE={port/cft,392e92e5c} python3 scripts/port_gate_check.py seams <json> <files>` (sequentially).
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-16-seams.json --repo slab=.`.
* `PORT_GATE_BASE=392e92e5c python3 scripts/port_gate_check.py sigdiff port-source <4 new>`; `PORT_GATE_BASE=7a108fcbf … sigdiff 7a108fcbf <8 extras>`.
* Classification: `port_gate_check.inherited_theorem` against `392e92e5c` and `7a108fcbf`.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`; tables `.lake/fin/analyse.py`, `.lake/fin/table.py`,
  `.lake/fin/static.py`, spans `.lake/fin/spans.py`.
