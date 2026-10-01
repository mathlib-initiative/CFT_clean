# Slab 6 report — 51 modules (levels 10–11), PR `port/slab-06`

Task `port-slab-06-finalize`, session 1 (worktree_000188, base `a1ff74285`), 2026-10-01. Numbers below come from the
commands in §10; `.lake/` is gitignored, so this report is the durable record.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4358 jobs)` (before and after the §4.2 fix) |
| gate (no changed Lean files at start) | `bash scripts/port-gate.sh` | `GATE PASS`; sorry census: 0 licensed, 0 tracked `proof:`, 0 bare, 0 axioms |
| gate after the §4.2 fix | `bash scripts/port-gate.sh` (2 changed files) | `seams: 26 theorems in 2 module(s); hidden ours 0; declared ours 0` → `GATE PASS` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options), PR view | `PORT_GATE_BASE=99abcf8b2 port_gate_check.py global-options <63 PR files>` | OK — none |
| rule 5 (warnings), PR view | the 63 files' lake `.trace` logs (`log` entries of level `warning`/`error`) | **0** (63 traces, only `trace` entries) |
| rule 5 (statements), PR view | `sigdiff port-source <47 new>` + `sigdiff 99abcf8b2 <16 pre-existing>` | OK — preserved; **5 reshaped** modules print 22 statements, 1 recorded drop (§7 item 1) |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-06-seams-final.json <51 files>` | `659 theorems in 51 module(s); hidden ours 0; declared ours 5; mode attempt; hb-timeout 3` → OK |
| rules 2–4, PR view | `PORT_GATE_BASE=99abcf8b2 port_gate_check.py seams …` | same → OK |
| slab-level ledger check | every `ours` row, captured or not, and every core `set_option … in` line of the 51 files | **failed on 3 theorems in 2 modules; fixed here** (§4.2); then OK |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --out .lake/slab-06-seams.json <the 51
modules>` — one run, 2026-10-01 15:08–15:35 UTC (27 min; 50 modules done by 15:24, i.e. 16 min, the rest was
`MixedTargetCocone` alone), `script_errors 0`, but **`MixedTargetCocone` timed out** at the default 1500 s
(`timed_out 1`, `partial 1`). Re-run alone with `--timeout 5400 --cache none --jobs 8`
(`.lake/slab-06-seams-mtc.json`, 15:44–16:14 UTC). `CFT.Cup.TateConnectingCochain` and `CFT.Cup.TateNegTwoFirstFactor`
were re-measured after the §4.2 fix (`.lake/slab-06-seams-fix.json`). `.lake/slab-06-seams-final.json` = the first run with
those three modules replaced. `seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=… --repo slab=.`:
hidden buckets **ours 0**, upstream 59, convention 148, unknown 30 (+9 `:= rfl` API lemmas); all failures: ours 5, upstream 71, convention 157, unknown 37 (its header line still quotes the first run's summary block: 656 theorems, 2 HB-timeouts).

## 2. What is in the slab, and what is not

* **All 51 listed modules landed** (13 chunks: `port-{classformations,cup,duality,profinitecohomology}-l10-*`/`-l11-*`,
  children `port-classformations-l10-1-1`, `port-cup-l10-1-1`, `port-cup-l10-1-1-1`). 28.3 kloc. `modules_measured` = 51.
* **16 of the 51 were already on `main`** before this PR (they rode in PR #25, slab 5's PR, unmeasured at slab level):
  `ClassFormations.{TateProfiniteNegOneInvLim, UNSurjectivityColumn, UniversalNormFlexibleFamily}`, `Cup.{DiagonalChain,
  TateBase, TateCocycleICycles, TateConnectingCochain, TateNegCupCochainICycles, TateNegOneTargetFactor,
  TateNegTwoDiagonalValue, TateNegTwoFirstFactor}`, `Duality.ConcreteLayerTransition{,Neg,Zero}Continuous`,
  `ProfiniteCohomology.{LayerTransportSystems, MixedLayerRes}`. This check is their first slab-level measurement, and
  **all three seams of §4.2 are in two of them** (`TateConnectingCochain`, `TateNegTwoFirstFactor`), i.e. already on `main`.
  The §4.2 fix edits them again (sigdiff against `99abcf8b2`: statements preserved).
* **The PR diff (`git diff 99abcf8b2 HEAD -- CFT`) is 63 Lean files**: 35 new slab-6 modules, 12 new modules of later slabs
  that landed early (`Cup.{Cohomology, Tate, TateAssocShiftRight, TateAssocShiftUpA, TateAssocShiftUpB, TateAssocSlotA,
  TateAssocSlotB, TateDualShiftBridge}`, `Cyclic.{HerbrandG, Periodicity}`, `ProfiniteCup.LayerDualColumn`,
  `Triviality.HomTensor`), and 16 edited pre-existing files (one of them the slab module `Cup.TateBase`, re-edited by
  `port-cup-l18-1`'s tag of `shiftDownShortComplexMap`). They pass rule 1 / rule 5 above; the later-slab modules' seams
  belong to their own finalize tasks.
* Open tasks in the slab's tree: none (all 16 chunk/child tasks are `complete`). No `sorry` of any kind.
* **Retirement map: 2 rows added by slab-6 chunks** (§8), 4 more by later-slab chunks in the PR window.
* **Ledger.** 135 verdict files name a slab-6 task: **116 `tagged`, 17 `api-lemma`, 2 `restructured`**, no `difficult`,
  no `deferred`. Ledger-wide: 1089 verdicts (913 tagged, 159 api-lemma, 10 restructured, 7 difficult), **0 `deferred`**.
  Every `tagged` slab-6 verdict's definition carries the tag in the tree (`.lake/tagcheck.py`: 116 of 116).

## 3. Slab totals (seams), `.lake/slab-06-seams-final.json`

* 51 modules, 28 301 lines, theorems checked **662** (judged + 3 `hb_timeout`, §7 item 9), strict-check failures
  **279**: declared 33, hidden 246; `DEFAULT-FAIL` 10.
* `ours` rows: captured hidden **0**, captured declared **5** (all annotated `construction`, verdicts complete, §4.0);
  **40 rows `captured: false`, 25 of them with `ours` constants in the raw trace** (§4.1).
* `checked = 0` in two modules, both theorem-free (grepped): `ClassFormations.UNSurjectivityColumnBoundary` (59 lines,
  one `def`), `ProfiniteCohomology.HomologyMackeySides` (164 lines, five `def`s).
* 129 `implicit_reducible` occurrences in the 51 files. Of the 116 `tagged` verdicts, 92 are for definitions in slab
  modules and **24 for definitions in 14 already-landed modules**, plus 6 `api-lemma` verdicts in 5 landed modules (§7 item 5).
* 27 `erw` in 4 modules (§7 item 4); 175 `omit … in` lines; 55 `set_option … in` lines (19 `.types`, 11
  `respectTransparency`, 16 `maxHeartbeats`, 3 `maxRecDepth`, 3 `linter.defProp`, 3 `linter.unusedDecidableInType`).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (33)

Five have a captured `needs_ours`, all annotated `construction` with complete verdicts:
`HomologyMackeyCoinvariantsBridge.homologyMackeyCoinvariantsSide_eq_homologyRes_deflation` and `.coinflation_slide_compat_sealed`
(`corLayerIndCoeff`, api-lemma, a deliberate seal; the chunk tagged the iso relabels around it and declared against the
seal's verdict); `HomologyRestrictionDelta.homologyMackeyInvariantsSide_δ_naturality_tail_residual`
(**`tateLayerRelabelIso`, slab 5's one `difficult`**, report 05 §5.1); `MixedTargetCocone.mixedLayerRes_comp_mixedTargetLeg`
(`ContRepresentation.relInvariants`, `layerGroupEquiv`) and `.mixedLayerInflationMap_comp_mixedTargetGroupTransport`
(`layerGroupEquiv`, `CFT.quotientProj`); all three definitions `api-lemma`. 22 more are annotated `upstream` by their chunks
(9 in `FlexibilityLayerCompact`; 6 uncaptured, one of them `DiagonalChain`'s with `Rep.ofMulActionDualIso` in the raw
trace, §4.1), one uncaptured declared row `construction` (§4.1). The other 5 have no annotation, by the ledger-hygiene policy (`port-ledger-hygiene-1`: convention-only `L`, or a resource bound):
`RestrictedDeflationTransition.restrictedDeflationHomologyLE_self_transport` and
`RestrictedOpHomDualityDegNegTwoChainRepr.homologyπ_restrictedOpHomDualityDegNegTwo` (transparency markers, `L` inside
`dashboard/convention.json`; both load-bearing for elaboration, §4.3), and three `maxHeartbeats` rows of
`HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush` (`midMap_fold`, `barSideOuterMidFold`,
`barGroupHomologyIso_inv_peel_carrier`; no `ours` in `L`).

### 4.1 Uncaptured rows (40) — the 25 with `ours` in the raw trace are resolved

Probe (Part II §20; F34's rule): the module compiled with `set_option allowUnsafeReducibility true` + `attribute [local
irreducible] <D…>` after its imports (for the module-local `homCochainMap`, directly after its last API lemma), `lake env
lean -DmaxSynthPendingDepth=3 .lake/scratch/irr/<X>.lean`, 6–50 s per module.

| module | rows | `ours` in raw trace (verdict) | probe | resolution |
|---|---:|---|---|---|
| `Cup.DiagonalChain` | 14 (13 hidden, 1 declared `maxRecDepth 8000`, annotated `upstream`) | `Rep.ofMulActionDualIso` (api-lemma) | clean (`DC.lean`, 50 s) | no `ours` seam |
| `Cup.TateBase` | 5 hidden | `Foundations.indTensorFirstIso`, `indTensorSecondIso` (api-lemma) | clean (`TB.lean`); `port-cup-l11-1` had found and fixed 5 real seams with the same probe | no `ours` seam |
| `Cup.TateConnectingCochain` | 4 hidden | `homCochainMap` (api-lemma), `linearYonedaCupHomology`, `cyclesCup`, `cochainCupBilin`, `cochainCupMap` (api-lemma) | **failed** at `homCochainMap` in `tateδ_cup_left_descent` and `tateδ_cup_right_descent` | **fixed (§4.2)**, then clean (`TCC.lean`) |
| `Cup.TateNegTwoFirstFactor` | 1 hidden | `Rep.EquivariantValueFun` (api-lemma), `tateComplexIsoLinearYoneda` (tagged), `Foundations.negTwoCyclesIsoCycles₁` | **failed** at `Rep.EquivariantValueFun` in `iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` | **fixed (§4.2)**, then clean (`TN2.lean`) |
| `ProfiniteCohomology.CorLayerCoeffTransportDelta` | 1 declared (`quotientToCoinvariantsIndCorLayerIso_naturality`, annotated `construction`) | `quotientToCoinvariantsIndCorLayerIso`, `quotientToCoinvariantsIndIso`, `Rep.indComp`, `Rep.indFunctorCompIso` (api-lemma) | clean (`CLC.lean`) | none load-bearing: annotation note amended (§7 item 3) |

The other 15 uncaptured rows name no `ours` constant (raw trace Mathlib-only).

### 4.2 Three hidden `ours` seams behind uncaptured rows — fixed (F34 again)

All three in modules that reached `main` in PR #25, from chunks that closed before §F34's rule existed:

* `TateConnectingCochain.tateδ_cup_left_descent` / `tateδ_cup_right_descent` passed `hg : ((homCochainMap S.g).f p).hom a = a''`
  where `a ≫ S.g = a''` was expected (`refine ⟨a, za, ?_, hg, ?_, ?_⟩`, and `hf` likewise). `homCochainMap` has an
  `api-lemma` verdict whose outcome said the remaining mentions were "only in the unminimised partial sets" of these two
  rows. Fix: `rw [homCochainMap_f_hom_apply] at hg hf` after the existing `simp only … at hg hf` (both sites).
* `TateNegTwoFirstFactor.iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` applied the membership proof as a function,
  `rw [hpp, ← x.2 (w 0) ![…]]` (Part II §8's NOT-A-PI seam). Fix: `Rep.EquivariantValueFun.apply_smul x (w 0) ![…]`, the
  lemma the `api-lemma` verdict prescribes.

Both modules then compile with every raw-trace `ours` constant irreducible; `lake build` of both green, 0 warnings; the
verdict files gained a `tried` entry recording the check (`dashboard/definitions/CFT.Cup.homCochainMap.json`,
`Rep.EquivariantValueFun.json`). The rows stay `captured: false` (raw trace only), as expected.

### 4.3 Markers without an annotation

`dashboard/generate.py`'s `scan_files` + `occurrence_key` over the 51 files: 55 option lines, 27 without an annotation key.
21 are resource bounds or linter options (16 `maxHeartbeats`/`maxRecDepth` incl. the 9 of
`HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush`, 3 `linter.defProp`, 3 `linter.unusedDecidableInType`):
not seam markers, left as the chunks filed them. The 6 transparency markers, each removal-tested in a scratch copy
(`.lake/scratch/rm/`, `lake env lean`):

| marker | row | removal test | disposition |
|---|---|---|---|
| `RestrictedDeflationTransition::respectTransparency=false::restrictedDeflationHomologyLE_self_transport` | declared, convention-only `L` | load-bearing (`rewrite` misses `groupHomology.map ?f ?φ ?n ≫ …`) | convention: no annotation (hygiene policy) |
| `RestrictedDeflationTransition::….types=false::subrepUDf_resFunctor_map`, `subrepUDg_resFunctor_map` | **OK** at `.implicit` | load-bearing (unsolved goals after `simp only [subrepUDf, Rep.liftHomOfSurj_toLinearMap]`) | elaboration-only (Part II §20 "removable in the term is not removable in the source"): no annotation |
| `RestrictedOpHomDualityDegNegTwoChainRepr::….types=false::homologyπ_restrictedOpHomDualityDegNegTwo` | declared, convention-only `L` | not re-tested (chunk comment: `completeStandardHomComplex` reshape) | convention: no annotation |
| `ContinuousInfResRightUSide::respectTransparency=false::layerInfResRightUSideIso` (on a **`def`**) | invisible to seamcheck | **dead** (module compiles without it) | listed (§7 item 6); not deleted here |
| `MixedTargetCocone::respectTransparency=false::rw` (in-proof, `mixedLayerInflationMap_comp_mixedTargetFront`) | the theorem is `hb_timeout` | **dead** | listed (§7 item 6); not deleted here |

## 5. `difficult` definitions

None from slab 6. The one `difficult` definition a slab-6 declared row cites is slab 5's
`CFT.ProfiniteCohomology.tateLayerRelabelIso` (report 05 §5.1: its seam sits in a landed module's hypothesis), via
`HomologyRestrictionDelta.homologyMackeyInvariantsSide_δ_naturality_tail_residual` (annotated `construction`).

## 6. Per-module measurements

`hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate judges); uncaptured rows are in §4.1.
`in main` = already on `main` before this PR (§2). `tags` = `implicit_reducible` occurrences in the file; `erw` outside
comments (generate.py's scan).

| module | in `main` | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | hb-timeout | tags | `erw` |
|---|:-:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.DegreeZeroFlexibility` |  | 423 | 13 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FlexibilityFibreSystem` |  | 471 | 14 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.FlexibilityLayerCompact` |  | 2284 | 56 | 30 | 21 | 9 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| `CFT.ClassFormations.GeneralDegreePresentation` |  | 314 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.NegOneNormImageProductFibre` |  | 328 | 9 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.NegOneNormPreimageASubFibre` |  | 294 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.RelBaseVThread` |  | 270 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.RestrictedDeflationTransition` |  | 3305 | 107 | 19 | 18 | 1 | 0 | 0 | 0 | 0 | 0 | 24 | 7 |
| `CFT.ClassFormations.RestrictedNormCycleLift` |  | 209 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormSnake` |  | 260 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormSnake'` |  | 233 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakeLayer` |  | 1032 | 26 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 12 | 0 |
| `CFT.ClassFormations.TateProfiniteNegOneInvLim` | yes | 215 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TrivialLayerTateTransition` |  | 316 | 8 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNFibreSystem` |  | 222 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNFlexibleFamilyResidual` |  | 234 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumn` | yes | 501 | 20 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnBoundary` |  | 59 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UniversalNormFlexibleFamily` | yes | 99 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalChain` | yes | 7623 | 115 | 68 | 65 | 3 | 0 | 0 | 22 | 14 | 0 | 0 | 5 |
| `CFT.Cup.TateBase` | yes | 1331 | 53 | 17 | 17 | 0 | 0 | 0 | 5 | 5 | 0 | 9 | 12 |
| `CFT.Cup.TateCocycleICycles` | yes | 163 | 5 | 5 | 4 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateConnectingCochain` | yes | 730 | 22 | 17 | 15 | 2 | 0 | 0 | 4 | 4 | 0 | 1 | 0 |
| `CFT.Cup.TateNegCupCochainICycles` | yes | 589 | 19 | 11 | 10 | 1 | 0 | 0 | 2 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateNegOneTargetFactor` | yes | 144 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateNegTwoDiagonalValue` | yes | 109 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateNegTwoFirstFactor` | yes | 247 | 4 | 2 | 2 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.Duality.ConcreteLayerTransitionContinuous` | yes | 62 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.ConcreteLayerTransitionNegContinuous` | yes | 110 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.ConcreteLayerTransitionZeroContinuous` | yes | 162 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CompleteStandardHomIsoGroupHomologyChainRepr` |  | 114 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResContShiftFinalNatIso` |  | 261 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResContShiftLayerDeltaNat` |  | 207 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResRightUSide` |  | 493 | 13 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.CorLayerCoeffTransportDelta` |  | 548 | 10 | 8 | 3 | 5 | 0 | 0 | 4 | 1 | 0 | 0 | 3 |
| `CFT.ProfiniteCohomology.FiniteLayerCorSquare` |  | 187 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HSideColimitModule` |  | 91 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyCoinvariantsBase` |  | 72 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyCoinvariantsBridge` |  | 218 | 5 | 3 | 0 | 3 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyInvariantsSideBase` |  | 98 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeySides` |  | 164 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeySidesDelta` |  | 160 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionDelta` |  | 348 | 6 | 3 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush` |  | 358 | 10 | 4 | 1 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerTransportCokerCoeff` |  | 326 | 9 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ProfiniteCohomology.LayerTransportNaturalityOrdinary` |  | 113 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerTransportSystems` | yes | 357 | 9 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 12 | 0 |
| `CFT.ProfiniteCohomology.MixedLayerRes` | yes | 460 | 14 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 12 | 0 |
| `CFT.ProfiniteCohomology.MixedTargetCocone` |  | 958 | 19 | 11 | 9 | 2 | 0 | 2 | 1 | 0 | 3 | 22 | 0 |
| `CFT.ProfiniteCohomology.RestrictedOpHomDualityDegNegTwoChainRepr` |  | 195 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.USideCochainColimit` |  | 234 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 0 |
| **total (51 modules)** | **16** | **28301** | **662** | **279** | **246** | **33** | **0** | **5** | **40** | **25** | **3** | **129** | **27** |

## 7. What the PR reviewer should look at

1. **Reshaped statements (Edison's TopRep ruling, option b).** Over the PR diff `sigdiff` prints **22 statements for 5
   reshaped modules**, all slab 6: `MixedTargetCocone` 8 (+1 recorded drop, `mixedLayerRes_comp_mixedTargetLeg_key`),
   `ContinuousInfResContShiftFinalNatIso` 5, `FiniteLayerCorSquare` 4, `ContinuousInfResContShiftLayerDeltaNat` 3,
   `LayerTransportCokerCoeff` 2. Three were *added* to `tasks/sources/reshaped_modules.json` by their chunks
   (`ContinuousInfResContShift{LayerDeltaNat,FinalNatIso}`: port-source's `IsZero ((continuousCohomology k ↥V 1).obj …)`
   spelling; `LayerTransportCokerCoeff`: the `k ((layerHom H U).range) n` spelling). `LayerTransportSystems` and
   `MixedLayerRes` (reshaped, slab 6) went out in PR #25. Check each against `CONTCOHOM_TOPREP.md` §2.
2. **The §4.2 Lean change** in `CFT/Cup/TateConnectingCochain.lean` and `CFT/Cup/TateNegTwoFirstFactor.lean` (both already
   on `main`): one `rw … at hg hf` line twice, one lemma name; statements untouched.
3. **Annotation amended**: `CorLayerCoeffTransportDelta::maxHeartbeats=800000::quotientToCoinvariantsIndCorLayerIso_naturality`
   (`construction`, needs = four `ours` iso constants) is an uncaptured row whose four constants the irreducible probe shows
   are not load-bearing; the note now says so, the cause was left as filed — the reviewer may downgrade it.
4. **`erw` (27 in 4 files)**: `TateBase` 12 (the 13 survivors of `sweep_erw` noted in one section comment,
   `port-cup-l11-1`), `RestrictedDeflationTransition` 7, `DiagonalChain` 5, `CorLayerCoeffTransportDelta` 3 (chunk notes /
   site comments).
5. **Tags and API lemmas in landed modules.** 24 `tagged` verdicts of slab-6 tasks are for definitions in 14 pre-existing
   files: `Foundations.HomologyGroupIso` 4, `ClassFormations.RestrictedDeflation` 3, `RestrictedDeflationNeg` 1,
   `Cup.TateComparison` 1, `ProfiniteCohomology.{TransportTailNormalForm, CorLayerCoinvShortComplex, HomologyIndIsoCoinf,
   ContinuousInfResShiftLayerFunctor, ContinuousInfResShiftLayerDeltaNat}` 2 each, `LayerCoefficients`,
   `ContinuousInfResContShiftLayerDelta`, `ContinuousCohomologyTransport`, `CoinvariantsIndCorLayer`, `LayerIso` 1 each;
   plus 6 `api-lemma` verdicts in 5 landed modules (`Foundations.Induced` 2, `UniversalNormLimits`, `TateCupCochainDefs`,
   `TateNegOneCoeffNaturality`, `Foundations.Sylow`). The wrapper licence (Part II §8) is the reviewer's call;
   `port-classformations-l11-2` tagged 12 snake wrappers that the module also seals with `attribute [local irreducible] … in`
   (the seal still wins locally; the tags cleared 5 `ours` rows).
6. **Two dead transparency markers** (§4.3): the def-level `layerInfResRightUSideIso` marker and the in-proof `rw` marker in
   `mixedLayerInflationMap_comp_mixedTargetFront`. Both compile without the marker; left in place (the finalize changes Lean
   only where the ledger check fails). Sweep candidates.
7. **Linter suppressions on statements.** Three `set_option linter.defProp false in` (`RestrictedNormSnake.restrictedShortExactQ`,
   `.restrictedNormSnakeδ_naturalityQ`, `RestrictedNormSnake'.restrictedNormSnakeδ_naturalityQ'`): port-source declares
   proof-valued `def`s, and `sigdiff` compares the keyword, so `theorem` is a statement change (`port-cup-l16-1`,
   `port-classformations-l11-2`). Three `set_option linter.unusedDecidableInType false in` in `CorLayerCoeffTransportDelta`
   for port-source's explicit `[DecidableEq _]` binders. Edison's call, as for slabs 3–5's `unusedVariables` ones.
8. **Declarations over 40 lines.** 61 proof bodies exceed 40 code lines (`.lake/plen.py`, non-blank non-comment from `:=`);
   **11 exceed 100** (10 in `DiagonalChain`, max 155: `diagonalφ_chain_negPos_corner_AW_match`,
   `diagonalφ_minusPlus_interior_faceSum`; and `RestrictedDeflationTransition.restrictedDeflCoeffFamily_naturality'` 106),
   each with a three-questions comment; **none exceeds 200**. 8 of the 61 (41–68 lines) have no three-questions comment the
   script could find within 60 lines: `TateNegTwoFirstFactor.iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` (68),
   `RestrictedDeflationTransition.restrictedDeflationHomologyLE_self_transport` (50), `.restrictedDeflationTateNegOne_self` (42),
   `DiagonalChain.diagonalφ_minusPlus_interior_awSum_afterLHS_lhsFramePush` (49), `.diagonalφ_chain_posNeg_AW_match_core` (46),
   `CorLayerCoeffTransportDelta.homologyMackeyCoinvariantsSide_δ_naturality_tail` (47),
   `HomologyRestrictionDelta.homologyMackeyInvariantsSide_δ_naturality_tail` (44),
   `TateLESBoundaryZeroSnakeLayer.unResidualNorm_unResidualTransition` (41). A candidate for the next cleanup.
9. **Unmeasured rows**: 3 `hb_timeout` theorems, all in `MixedTargetCocone`: `mixedLayerInflationMap_comp_mixedTargetFront` and its `_assoc` (named from the run's `.rows` file), and by elimination `mixedTargetLeg_eq_comparison_comp_hSideLeg` (the JSON records only the count; of the two theorems missing from the copied rows, the other is the `:= rfl` `mixedTargetCocone_pt`). Their strict check hit the heartbeat budget, so they are **unmeasured**, not clean (`port-profinitecohomology-l11-2` reported the same three). The first one's proof is pure associativity glue (`rw [← Category.assoc, …]`) and carries the dead in-proof marker of §4.3.
10. **`omit … in` lines**: 175 in the 51 files (zero-warning rule); `sigdiff` cannot see them (Part II §21: disclose).
11. **TechDebt harvest.** 33 tasks marked `harvested: port-slab-06-finalize`: the 26 completed in the PR window
    (`git show 915c6a62e:<task>` not `complete`), the slab-6 chunks that closed before slab 5's finalize
    (`port-cup-l10-1`, `-l10-1-1`, `-l10-1-1-1`, `-l11-1`, `port-duality-l10-1`, `-l11-1`) and `port-cup-l12-1` (same case).
    The step-5 query still lists 86 older tasks: slabs 1–5's chunks, harvested by their finalizes before the `harvested:`
    marker existed (commit `581640455`), so they carry no marker. Not marked here (it would misattribute them); the next
    finalize should restrict the query to tasks completed after `915c6a62e`, or the operator should backfill the markers.

## 8. Retirement-map entries added by slab-6 chunks

* `quotQuotMap` → `QuotientGroup.map _ _ (MonoidHom.id G)` (`port-profinitecohomology-l11-1`, §C12): port-source's
  reducible alias of Mathlib's `QuotientGroup.map`, deleted with the continuous-inflation rebuild; statement site
  `layerRangeInflMap_conjEndo_naturality` (`ContinuousInfResRightUSide`).
* `CFT.ProfiniteCohomology.homology` → `groupHomology` (`port-classformations-l11-1`, §C4 alias table): the fully qualified
  spelling (sigdiff's `(?<![\w.])` lookbehind), 2 sites in `GeneralDegreePresentation`.

In the same PR window, later-slab chunks added four more (reviewer: same scrutiny): `CFT.ProfiniteCohomology.fixedRep`
(qualified spelling, `port-profinitecup-l16-1`), `Foundations.shiftDownIter_ihom_iso A 1` → `… A QZMod 1` (whole-application
key for a §C16 generalisation, `port-cup-l16-1`), `π_coboundary_eq_zero` → `groupCohomology.π_cocyclesMk_d` (a move,
commit `7c8a0b8fa`, `port-cup-l20-1`), `tateCohomologyFunctor (k := ℤ)` → `(R := ℤ)` (binder name of the Mathlib constant,
`port-cyclic-l20-1`). The diff also re-serialised two existing rows' `techdebt` strings from `\u` escapes to UTF-8 (same text).

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma / other) | notable |
|---|---|---|
| `port-classformations-l10-1` | 3 / 6 | split the 3.8 kloc `RestrictedDeflationTransition` into a child before cleaning it |
| `port-classformations-l10-1-1` | 25 / 1 / 2 restructured | primed section → `toPrime` structure literal (−430 lines); `Rep.liftHomOfSurj` instead of `preimage`; abstract-category pasting lemma dropped a `maxHeartbeats 800000` |
| `port-classformations-l11-1` | 17 / 2 | map row `CFT.ProfiniteCohomology.homology`; six missed verdict files cost a review round |
| `port-classformations-l11-2` | 16 / 0 | 12 snake-wrapper tags cleared 5 `ours` rows despite local seals; `linter.defProp` suppression |
| `port-classformations-l11-3` | 0 / 1 | `rw [mem_foo]` where `simp only` reported a fresh `Iff.rfl` lemma unused |
| `port-cup-l10-1` | 2 / 2 | one strip-all build decided 33 markers (27 dead) |
| `port-cup-l10-1-1` (+`-1-1`) | 0 / 1 | `by_cases` branches extracted as private theorems; `extract_goal` frame hypotheses |
| `port-cup-l11-1` | 2 / 2 | `TateBase` irreducible probe found 5 real seams inside `erw`s closing by default `rfl` |
| `port-duality-l10-1` | 0 / 0 | per-branch rfl lemmas for `match`-defined defs instead of a declared seam |
| `port-duality-l11-1` | 0 / 0 | pure assembly module |
| `port-profinitecohomology-l10-1` | 9 / 1 | a "kept opaque for performance" seal tagged with no timing change; reshape entry for `…LayerDeltaNat` |
| `port-profinitecohomology-l10-2` | 12 / 0 | an `hb_timeout` row found and cured by a generic iso-composite lemma |
| `port-profinitecohomology-l11-1` | 11 / 0 | `quotQuotMap` row; `…FinalNatIso` reshape entry; tag relabels, declare against the seal's verdict |
| `port-profinitecohomology-l11-2` | 16 / 1 | `MixedTargetCocone` reshape (2 declared seams), `LayerTransportCokerCoeff` reshape entry |
| `port-profinitecohomology-l11-3` | 3 / 0 | U-side cochain wrappers tagged with their H-side mirrors |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4358 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings / sigdiff over the 63 PR files, base 99abcf8b2 (= git merge-base main HEAD)
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 \
        --out .lake/slab-06-seams.json $(cat .lake/slab06-mods.txt) > .lake/slab06-seamcheck.log 2>&1 </dev/null &   # 27 min
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 \
        --out .lake/slab-06-seams-mtc.json CFT.ProfiniteCohomology.MixedTargetCocone > … &                          # 30 min
python3 .lake/merge.py                                       # -> .lake/slab-06-seams-final.json
F=$(sed 's#\.#/#g; s#$#.lean#' .lake/slab06-mods.txt)
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-06-seams-final.json $F   # rules 2-4 OK
PORT_GATE_BASE=99abcf8b2 python3 scripts/port_gate_check.py seams .lake/slab-06-seams-final.json $F   # rules 2-4 OK
python3 .lake/optann.py      # every option line of the 51 files vs dashboard/annotations.json (generate.py's keys)
python3 .lake/scratch/irr/mk.py <src> <dst> <D1,D2,…>; lake env lean -DmaxSynthPendingDepth=3 <dst>   # §4.1 probe
python3 .lake/tagcheck.py; python3 .lake/tagloc.py; python3 .lake/plen.py <files>   # §2, §3, §7 item 8
```
