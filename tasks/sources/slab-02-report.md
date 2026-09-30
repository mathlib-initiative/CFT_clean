# Slab 2 — PR report (`port/cft`, 49 modules) — **BLOCKED on `port-slab-02-fix-4` and `-fix-5`**

Written by task `port-slab-02-finalize`: session 1 on 2026-09-30 (worktree `worktree_000080`, found fix-1..3),
session 2 on 2026-09-30 (worktree `worktree_000121`, HEAD `22ec06641` + this task's commits), after
`port-slab-02-fix-1`, `-fix-2`, `-fix-3` (+ `-3-1`, `-3-1-1`) and the seamcheck filter fix `port-slab-02-finalize-1`
landed. Scope: the 13 chunk tasks `port-*-l02-*` of slab 2 and their children, verified **as a unit** against
`PORT_STANDARD.md` §3. **Status: not yet mergeable.** Re-measured with the corrected checker (private and `_eq_`
theorems now checked; `ours` = declared in a `CFT/` module), the slab has two declared `ours` seams that fail
the gate *against main* (§4.1, `port-slab-02-fix-4`) and six newly exposed `ours` rows in modules already on main
whose definitions have no verdict (§4.2, `port-slab-02-fix-5`). Everything else in this report is final; the next
session only re-runs §3/§4 after those two land.

## 1. Verdict and checks

The PR base is the merge base with `main`, `57b9180c8` (`main` = `f2dd4e4d2`, the merge of PR #21). The PR diff
has grown since session 1: **159 Lean files** (105 new, 54 pre-existing files edited), because later-slab
modules keep landing on `port/cft` (the PR is the whole branch). Of this slab's 49 modules, 18 are new in the PR
and 31 went out in PR #21 (9 of those are edited again here), so 27 of the 159 files are this slab's.

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (3801 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`; 490 task files valid; the 5 checker self-tests OK) |
| sorry census | `python3 scripts/sorry_check.py --check` | 2 licensed sorries (baseline 4), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py global-options <159 files>` | OK — none added (7 inherited lines in pre-existing files) |
| rule 5 (warnings) | `port_gate_check.py warnings .lake/port-gate-build.log <159 files>` | **0** linter warnings |
| rule 5 (statements) | `sigdiff port-source <105 new>` + `sigdiff 57b9180c8 <54 pre-existing>` | OK — preserved; **17 reshaped** modules print 154 statements for the reviewer (§6 item 2) |
| rules 2-4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-02-seams.json <50 files>` | `584 theorems in 50 module(s); hidden ours 0; declared ours 4` → rules 2-4 OK |
| **rules 2-4, PR view** | `PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-02-seams.json <50 files>` | **FAIL** — declared `ours` without annotation: `ContinuousInfResDimShiftSES::layerInfResSESaX1CohMap_eq_map`, `TateNegOneShapiroCrux::xInv_comp_gNegOne` (§4.1) |
| **slab-level ledger check** | every `ours` row, captured or not, read by `tasks/sources/slab-02-analyse.py` | **FAIL** — 7 `CFT` definitions with no verdict (§4) |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 10 --timeout 3600 --out
.lake/slab-02-seams.json <the 49 modules> CFT.Foundations.CompleteResolutionSeam` — one uninterrupted run,
2026-09-30 20:11–20:48 UTC (37 min; `HomologyRestrictionShapiroDesc` is the tail, `CoindHomTensorIndDuality` now
13 min because its private theorems are measured), `timed_out 0`, `partial 0`, `unmeasured []`, checker at
`HEAD` (with `port-slab-02-finalize-1` and `-fix-3-1`). `CompleteResolutionSeam` is included because
`port-slab-02-fix-3` tagged its three wrappers.

## 2. What is in the slab, and what is not

* **49 modules landed** of the 50 named in this task; `CFT/FiniteReciprocity/Reciprocity.lean` was re-levelled
  to `port-finitereciprocity-l47-1` (real import level 47).
* 31 of the 49 went out in PR #21; 18 are new in this PR.
* The PR also carries **132 Lean files outside the slab** (87 new modules of later slabs, 45 further edited pre-existing files) that
  landed on `port/cft` early. They pass rule 1 / rule 5 above; their seams belong to their own slabs'
  finalize tasks (each was gate-checked on landing). Session 1's seamcheck of the 36 that existed then is the
  addendum at the end.
* No open task in the slab's tree other than `fix-4`/`fix-5`: `port-profinitecohomology-l02-4-1` landed the
  `gNegOne` tag (its verdict is now `tagged`, the slab has no `deferred` verdict left).

## 3. Slab totals (seams), `.lake/slab-02-seams.json`

* 50 modules (49 + `CompleteResolutionSeam`), 20 901 lines, theorems checked **584** (session 1: 542 over the 49;
  the corrected filter adds the private and `_eq_` theorems: 578 over the 49 now), strict-check failures **267**
  (45.7%; Mathlib's own noise floor 30.6%): declared 50, hidden 217; `hb_timeout` 0; `fail_default_fail` 8.
* `ours` rows (a `needs_ours` entry, classified by declaring module): captured hidden **5**, captured declared
  **4**, uncaptured **13** (§4).
* **26 rows are `captured: false`**; 13 have `ours` constants in their raw trace. The gate still skips them;
  §4.3 checks each by hand.
* 153 `implicit_reducible` tags in the 50 files; **241 verdict files** name a slab-2 task (207 `tagged`,
  34 `api-lemma`; **no `difficult`, no `deferred`**), 33 of them written by the fix tasks (fix-1 9, fix-2 4,
  fix-3 4, fix-3-1 3, fix-3-1-1 13) and 7 by `l02-4-1`.
* 49 `erw` in 6 modules; every one now carries a site comment (fix-1 re-tested ShapiroDesc's 29 and FBDelta's 5 by
  hand, one site per proof per compile; one freed, inside a `def`'s `comm'` field).

## 4. The slab-level ledger check (rule 3) — what fails

### 4.1 Declared `ours` seams without annotation, in modules new to the PR (→ `port-slab-02-fix-4`)

| module | theorem | marker | `needs_ours` | verdicts |
|---|---|---|---|---|
| `ContinuousInfResDimShiftSES` | `layerInfResSESaX1CohMap_eq_map` (newly measured, `_eq_`) | `respectTransparency false` ("`rw [Iso.comp_inv_eq]` fails") | `layerInfResLeftIso`, `layerQuotQuotEquiv`, `groupCohomologyIsoOfCompatiblePair`, `cochainsIsoOfCompatiblePair` | **none** for the first two; `restructured` for the others |
| `TateNegOneShapiroCrux` | `xInv_comp_gNegOne` | `respectTransparency.types false` | `Rep.ofMulActionDualIso` (reclassified `ours` by fix-3-1) | `api-lemma` |
| `TateNegOneShapiroCrux` | `negOneFwd_apply_eval` (uncaptured; declared via `maxRecDepth`) | `maxRecDepth 10000` | raw: `Rep.ofMulActionDualIso` | `api-lemma` |

Both files are absent at `57b9180c8`, so the PR gate charges the first two; the worker gate passes them only
because they are byte-identical to `port/cft` (`inherited_theorem`). **Next time**, run the slab-level
`port_gate_check.py seams` with `PORT_GATE_BASE=$(git merge-base main HEAD)`, not only the worker default.

### 4.2 Newly exposed `ours` rows in slab modules already on main (→ `port-slab-02-fix-5`)

All six theorems are byte-identical to main, so no gate charges them; their definitions have no verdict
(the slab-1 precedent, `port-slab-01-remeasure`, fixed the same situation before the slab was recorded).

| module | theorem | hidden/declared | `needs_ours` |
|---|---|---|---|
| `ClassFormations.InflationRestrictionDegTwo` | `range_tateInflation_two_eq_ker_res` | hidden | `RelativeInflation.tateInflationHom` |
| `ProfiniteCohomology.HomologyDualityChainIso` | private `deflShifted_shiftedHomology_eq` | hidden | `shiftedHomologyIso` |
| `ProfiniteCohomology.HomologyDualityChainIso` | private `deflShifted_chain_sc'_τ₂` | hidden | `shiftedSc'Iso` |
| `ProfiniteCohomology.HomologyDualityChainIso` | `truncHomToHomology_deflCochain_eq_deflationHomology` | hidden | `truncHomHomologyToHomology` |
| `Triviality.PElementary` | private `invCoprodIncl_invCoprodEquivAux` | hidden | private `invCoprodEquivAux` |
| `ProfiniteCohomology.TateNegOneShapiroReadOff` | `fNegNegOne_comp_dualHomChains_symm` | declared, **no annotation** (its comment says "NO SEAM MARKER NEEDED") | `Rep.ofMulActionDualIso` (`api-lemma`) |

### 4.3 Uncaptured rows with `ours` in the trace (13) — all resolved but the §4.1 one

| module | theorem(s) | `ours` in raw trace | status |
|---|---|---|---|
| `HomologyRestrictionShapiroDesc` | `DfUnderlying_mk`, `barCoinvψUnderlying_mk`, `indBaseChangeUnderlying_{mk,indVmk}`, `coinvChangeHom_{dNext,map_comp}`, `changeOfGroupNormalFormWitness_eq_coinvChangeMap` | the four `*Underlying`/`coinvChangeHom` defs | verdicts (`api-lemma`) and annotations by fix-1 |
| `Cup.DiagonalDifferential` | `termIso_d_seam` | `Rep.ofMulActionDualIso` | `api-lemma`, annotated `upstream` (fix-3) |
| `Foundations.DualHomChainsFreeDuality` | `diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual` | `Rep.freeDualIso`, `Rep.freeBasis` | `api-lemma` both, annotated (fix-3-1-1) |
| `Foundations.FreeDualTranspose` | `freeDualTranspose_comp` (hidden) | `Rep.freeDualIso` | not load-bearing (`local irreducible` test, fix-3-1-1) |
| `TateNegOneShapiroCrux` | `negOneFwd_apply` | `Rep.ofMulActionDualIso` | `api-lemma`, annotated |
| `TateNegOneShapiroCrux` | `negOneFwd_apply_eval` | `Rep.ofMulActionDualIso` | **§4.1** |
| `TateNegOneShapiroReadOff` | `readOffChainMap_negOne_eval` | `fNegMid`, `fNegMidMap`, `shapiroCoeff`, `Rep.ofMulActionDualIso` | minimised with raised `maxRecDepth` by fix-2: Mathlib-only; `fNegMid*` not load-bearing, annotated `upstream` |

The 6 `difficult` verdicts in the ledger all predate slab 2 (slab-1 report §7, plus
`CompleteResolution.{homotopyEquiv,homologyIsoOp}` from `port-foundations-p15-seamtags`).

## 5. Per-module measurements

`hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate judges); uncaptured rows are §4.3's.
`tags` = `implicit_reducible` attributes in the module's own file.

| module | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | tags |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.Axioms` | 203 | 8 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ClassFormations.CompactPSylowLift` | 299 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FinitePSylowProjector` | 612 | 22 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 4 |
| `CFT.ClassFormations.InflationRestrictionDegTwo` | 258 | 4 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 2 |
| `CFT.ClassFormations.ProfinitePSylowMap` | 60 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelativeInflationDelta` | 218 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 3 |
| `CFT.ClassFormations.RelativeTNSyzygy` | 361 | 13 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ClassFormations.UniversalNorms` | 191 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 4 |
| `CFT.Cup.DiagonalDifferential` | 238 | 3 | 2 | 0 | 2 | 0 | 0 | 1 | 1 | 1 |
| `CFT.Cup.DiagonalDifferentialPos` | 92 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `CFT.Cup.DiagonalDifferentialSeam` | 152 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalPlusMinus` | 219 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| `CFT.Cup.Properties` | 346 | 9 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.Cup.TateExplicitHomog` | 692 | 18 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 3 |
| `CFT.Cup.TateNegOneExt` | 115 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.Duality.PrimeToPTorsionVanish` | 72 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.TorsionTensorPadic` | 324 | 7 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Foundations.CoindHomTensorIndDuality` | 332 | 8 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Foundations.CompleteResolutionSeam` (not slab 2; fix-3 tags) | 244 | 6 | 5 | 2 | 3 | 0 | 0 | 1 | 0 | 9 |
| `CFT.Foundations.DualHomChainsFreeDuality` | 178 | 8 | 5 | 3 | 2 | 0 | 0 | 2 | 1 | 0 |
| `CFT.Foundations.FreeDualTranspose` | 262 | 14 | 7 | 7 | 0 | 0 | 0 | 1 | 1 | 1 |
| `CFT.ProfiniteCohomology.ClosedSubgroupTransport` | 134 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ColimitBridge` | 1953 | 73 | 22 | 22 | 0 | 0 | 0 | 0 | 0 | 11 |
| `CFT.ProfiniteCohomology.CompactTateLimitExact` | 296 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ProfiniteCohomology.ContinuousCohomologyTransportInf` | 141 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousDimensionShift` | 315 | 8 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 4 |
| `CFT.ProfiniteCohomology.ContinuousInfResDimShiftSES` | 2617 | 93 | 44 | 39 | 5 | 0 | 1 | 1 | 0 | 47 |
| `CFT.ProfiniteCohomology.ContinuousInfResErrorLayer` | 200 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 |
| `CFT.ProfiniteCohomology.DeflationHomologyRelabel` | 269 | 8 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.DiscreteHomogeneousCochains` | 80 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.FiniteGroupCohomologyColimit` | 298 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyCochainColimit` | 54 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDuality` | 759 | 21 | 12 | 12 | 0 | 0 | 0 | 1 | 0 | 14 |
| `CFT.ProfiniteCohomology.HomologyDualityChainIso` | 898 | 18 | 6 | 5 | 1 | 3 | 0 | 0 | 0 | 3 |
| `CFT.ProfiniteCohomology.HomologyDualityFunctor` | 240 | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ProfiniteCohomology.HomologyIndIsoBaseCoinvariants` | 192 | 2 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroDesc` | 2384 | 69 | 41 | 19 | 22 | 0 | 0 | 12 | 7 | 9 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroFBDelta` | 218 | 4 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 1 |
| `CFT.ProfiniteCohomology.LayerPontryaginDual` | 483 | 15 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 6 |
| `CFT.ProfiniteCohomology.NormSnakeDeflation` | 283 | 5 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 3 |
| `CFT.ProfiniteCohomology.NormSnakeInputHomNegOne` | 215 | 9 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ProfiniteCohomology.NormSnakeSeamMorphism` | 212 | 4 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| `CFT.ProfiniteCohomology.TateCohomologyZeroRes` | 122 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneCounitShapiroInverse` | 284 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroCrux` | 283 | 7 | 5 | 2 | 3 | 0 | 1 | 3 | 2 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroReadOff` | 556 | 10 | 10 | 6 | 4 | 0 | 1 | 1 | 1 | 1 |
| `CFT.ProfiniteCohomology.TateNormSnakeMorphism` | 127 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.PElementary` | 1680 | 47 | 20 | 19 | 1 | 1 | 1 | 0 | 0 | 13 |
| `CFT.Triviality.SubmoduleFree` | 69 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.TwoOutOfThreeGeneral` | 71 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total (50 modules)** | **20901** | **584** | **267** | **217** | **50** | **5** | **4** | **26** | **13** | **153** |


## 6. What the PR reviewer should look at

1. **§4** — `port-slab-02-fix-4` (PR-gate failure against main) and `-fix-5` (verdicts for newly exposed rows).
2. **Reshaped statements (Edison's TopRep ruling, option b).** Over the whole PR diff `sigdiff` now prints **154
   statements for 17 modules**. This slab's six: `ColimitBridge` 44, `ContinuousCohomologyTransport` 13 (+8 recorded
   drops), `DiscreteContinuousComparison` 12, `ClosedSubgroupTransport` 3, `DiscreteHomogeneousCochains` 2,
   `ContinuousCohomologyTransportInf` 1. Other slabs' (landed early): `ContinuousInducedAcyclic` 22,
   `ContinuousInvariantsEv1` 22, `ContinuousCochainShortExact` 20, `ContinuousCohomologyBiproductZero` 5,
   `JointSurjectivity` 4, `ContinuousCohomologyTransportFinite` 2, `LayerAgreement` 2, `FiniteGroupCohomology` 1,
   `LayerAnnihilation` 1, `ColimitReflect` 0, `Torsion` 0. Check each against `tasks/sources/CONTCOHOM_TOPREP.md` §2.
3. **`erw`**: resolved since session 1 — fix-1 put the `rw`-failure evidence at every surviving site.
4. **Proofs over 100 lines**, each with the three-questions comment and a recorded extraction:
   `HomologyDualityChainIso.deflShifted_f_eq` (≈140) and `negD_partialProd_transpose` (≈120),
   `HomologyRestrictionShapiroDesc.indIso_homologyIsoNaturality` (≈110, also the one surviving
   `maxHeartbeats 250000`), `Cup.Properties.homogCup_leibniz` (≈102; its 139-line twin in `TateExplicitHomog`
   became 3 lines), `TateNegOneShapiroReadOff.readOffChainMap_negOne_eval` (≈96). None over 200. Every proof over
   40 lines in the 49 files carries the comment (checked by script; two flagged by line count are < 40 code lines).
5. **Statement items for Edison** (sigdiff cannot express them): `ContinuousInfResDimShiftSES`
   `layerInfResSESaX2Raw_maps_invariants` (`hVU` unused) and `layerInfResSESaLayerHom` (`h` unused), kept and
   fake-used; `omit [...] in` lines forced by the zero-warning rule (files now carry: `PElementary` 22,
   `ContinuousInfResDimShiftSES` 13, `FreeDualTranspose` 5, `RelativeTNSyzygy` 4; the chunk notes say which are new).
6. **Tags in landed modules.** 48 `implicit_reducible` lines are added to 23 of the 24 edited pre-existing files
   (largest: `TateChangeOfGroup` 6 incl. `restrictedRes`/`tateRes`, `ProfiniteInverseLimit` 5, `DiagonalBasis` 5,
   `NormSnake` 5); the 35 `InflationRestriction` tags of `port-classformations-l02-1-1` already went out in PR #21.
   Each has a verdict file; the wrapper licence (Part II §8) is the reviewer's call.
7. **Markers kept for elaboration only**: 6 `respectTransparency` in `ContinuousInfResDimShiftSES` (4 `upstream`,
   2 with the `rw` error quoted — one of those two, `layerInfResSESaX1CohMap_eq_map`, is now measured and needs
   `ours` definitions, §4.1), `NormSnakeInputHomNegOne.normSnakeInputHomL₀` ("`simp` made no progress"),
   `NormSnakeSeamMorphism`'s two `.types` markers.

8. **What the corrected checker changed.** `port-slab-02-finalize-1` (filter) and `port-slab-02-fix-3-1`
   (classifier) moved the slab from `542 theorems; hidden ours 0; declared ours 1` to `578 (+6 in
   CompleteResolutionSeam); captured hidden ours 5 (all inherited from main); declared ours 4`. The `internalName`
   filter change alone added 36 theorems in the 49 modules; `Rep.ofMulActionDualIso`, `Rep.freeDualIso`,
   `Rep.freeBasis` and the `HomologicalComplex.reshape` family became `ours`.

## 7. Outside the slab (informational)

The 132 non-slab Lean files of the PR diff pass rule 1 and rule 5 (§1). Their seams are their own slabs' finalize
work; session 1 measured the 36 that were in the diff then (addendum). Not re-measured in session 2.

## 8. Retirement-map entries added by slab-2 chunks

| removed | replacement | reference | task |
|---|---|---|---|
| `CFT.Foundations.tateCohomology` | `tateCohomology` | §C4; the `Foundations.` row cannot match after a dot | `port-triviality-l02-1` (went out in PR #21) |
| `CFT.Foundations.les_δ` | `groupCohomology.δ` | §C4, commit `79319596f` | `port-profinitecohomology-l02-1` |
| `Foundations.tateCohomologyFunctor` | `tateCohomologyFunctor` | §C4, §7.9 | `port-profinitecohomology-l02-4` |

Plus `tateδ` → `TateCohomology.δ` (`port-classformations-l02-1`, listed in the slab-1 report §8).

## 9. Per-chunk summary (detail in each task's `notes:`)

* `port-classformations-l02-1` (+`-1-1..3`): `tateδ` repointed; 9 tags + 35 in `InflationRestriction.lean` and
  `shiftUpFunctor`; `layerResCoeff` tagged after the merged gate found it; five revisions for one tag (§F31).
* `port-classformations-l02-2`: `fixedRep` repointed; tags `layerNorm`, `universalNorms`, `syzygyCover`; six dead
  `convert … <;> first | rfl | …` tails became `exact`.
* `port-cup-l02-1`, `-l02-2`: tags `prismD`, `prismOFF`; two declared seams on `completeStandardComplex` (since
  tagged); two duplicate proofs removed by reuse (139 → 3, 52 → 6 lines).
* `port-duality-l02-1`: `torsionTensorPadicInv` `api-lemma` (`_bijective`); `TensorProduct.induction_on` →
  `inductionOn`.
* `port-foundations-l02-1`: `ihomPrecomp`/`dualHomChainsXEquiv` `api-lemma` (later tagged), `dualStandardComplex`
  tagged; 13 `erw` re-tested, 3 demoted.
* `port-profinitecohomology-l02-1` (+`-1-1` `ColimitBridge`, `-1-2`): 47 + 2 tags in `ContinuousInfResDimShiftSES`,
  hidden `ours` 35 → 0; ColimitBridge reshaped onto `TopRep` (45 statements), 9 `api-lemma` verdicts.
* `port-profinitecohomology-l02-2`: 12 tags, 3 API lemmas; `powTypeFunctorObjEquiv` idiom.
* `port-profinitecohomology-l02-3` (+`-3-1`): 16 tags; `deflCochain`/`truncHomTerm` tags landed, both
  `.types` markers gone; 25 of 26 `maxHeartbeats` dropped.
* `port-profinitecohomology-l02-4` (+`-4-1` open): 18 tags incl. `restrictedRes`/`tateRes` whose earlier
  deferral had no live owner (§F32); `gNegOne` deferred.
* `port-profinitecohomology-l02-5`: 20 tags in six landed Foundations modules; 0 declared seams left.
* `port-triviality-l02-1`: 13 tags incl. `TateTrivial`; `isIso_dist` restructured; one declared seam.

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (3801 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings / sigdiff over the 159 PR files, PORT_GATE_BASE=57b9180c8
python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 10 --timeout 3600 \
        --out .lake/slab-02-seams.json $(cat .lake/slab02-cftmods.txt) CFT.Foundations.CompleteResolutionSeam
F="$(sed 's/\./\//g;s/ /.lean /g;s/$/.lean/' .lake/slab02-cftmods.txt) CFT/Foundations/CompleteResolutionSeam.lean"
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-02-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=57b9180c8 python3 scripts/port_gate_check.py seams .lake/slab-02-seams.json $F   # FAIL, §4.1
python3 tasks/sources/slab-02-analyse.py   # every row with needs_ours, captured or not, with its verdicts and annotation count
```

`.lake/` is gitignored; this report is the durable record.

## Addendum (session 1) — §7 numbers (`.lake/slab-02-extra-seams.json`, finished 2026-09-30 15:19)

36 modules (15 early level-3+ modules + the 21 edited landed modules not in the slab list), 26 044 lines,
688 theorems checked, fail 322 (declared 46, hidden 276), `timed_out 0`, `partial 0`.
`PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-02-extra-seams.json <36 files>` →
`688 theorems in 36 module(s); hidden ours 0; declared ours 16; mode attempt` → rules 2-4 OK: the 72 raw hidden
rows with `CFT.*` needs (`Deflation` 37, `InflationRestriction` 24, `TateChangeOfGroup` 8, three others 1 each) are all inherited —
baselined in `dashboard/seam-baseline.json` or byte-identical to the merge base — and the 16 declared ones have
complete verdicts. Uncaptured rows with `CFT.*` in the trace, all in pre-existing modules (inherited debt, not
charged): `CompleteResolutionSeam.completeSeamTensor_hom_tmul` (hidden; added to `port-slab-02-fix-3`, same family),
`InflationRestriction.resTgComplex_exact` (hidden), `TateChangeOfGroup.tateδ_comp_tateCor` (hidden),
`Deflation.{tateHomologySeamTarget_comp_restrictionLEIso, deflation_thirdIso_naturality_negOne,
deflation_thirdIso_naturality_profinite_negOne}` (declared). These belong to the dashboard's inherited-seam count,
not to this PR.

