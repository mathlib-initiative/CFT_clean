# Slab 2 — PR report (`port/cft`, 49 modules) — complete

Written by task `port-slab-02-finalize`: session 1 on 2026-09-30 (worktree `worktree_000080`, found fix-1..3),
session 2 (worktree `worktree_000121`, found fix-4/-5), session 3 (worktree `worktree_000136`, HEAD `acd492ba9`,
the final measurement), after `port-slab-02-fix-1` … `-fix-5` (+ `-3-1`, `-3-1-1`) and the seamcheck filter fix
`port-slab-02-finalize-1` landed. Scope: the 13 chunk tasks `port-*-l02-*` of slab 2 and their children, verified
**as a unit** against `PORT_STANDARD.md` §3. **Status: mergeable.** Against both the worker base (`port/cft`) and
the PR base (`git merge-base main HEAD` = `57b9180c8`) the slab reads `585 theorems; hidden ours 0; declared ours
2`, both declared rows annotated with complete verdicts; every uncaptured row with `ours` constants is resolved
(§4). Sessions 1–2's blocking findings and how they were closed are kept in §4.1–§4.2 for the record.

## 1. Verdict and checks

The PR base is the merge base with `main`, `57b9180c8` (`main` = `f2dd4e4d2`, the merge of PR #21). The PR diff
keeps growing because later-slab modules land on `port/cft` early (the PR is the whole branch): **197 Lean files**
(135 new, 62 pre-existing files edited) at `acd492ba9`. Of this slab's 49 modules, 18 are new in the PR and 31
went out in PR #21 (12 of those are edited again here), so 30 of the 197 files are this slab's.

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (4207 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`; 494 task files valid; the 5 checker self-tests OK) |
| sorry census | `python3 scripts/sorry_check.py --check` | 0 licensed sorries (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py global-options <197 files>` | OK — none added (9 inherited lines in pre-existing files) |
| rule 5 (warnings) | `port_gate_check.py warnings .lake/port-gate-build.log <197 files>` | **0** linter warnings |
| rule 5 (statements) | `sigdiff port-source <135 new>` + `sigdiff 57b9180c8 <62 pre-existing>` | OK — preserved; **19 reshaped** modules print 164 statements for the reviewer (§6 item 2) |
| rules 2-4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-02-seams.json <50 files>` | `585 theorems in 50 module(s); hidden ours 0; declared ours 2` → rules 2-4 OK |
| rules 2-4, PR view | `PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-02-seams.json <50 files>` | `585 theorems in 50 module(s); hidden ours 0; declared ours 2` → rules 2-4 OK |
| slab-level ledger check | every `ours` row, captured or not, read by `tasks/sources/slab-02-analyse.py` | OK — every captured row's definitions have verdicts and, if declared, an annotation; the 13 uncaptured rows are §4.3 |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 10 --timeout 3600 --out
.lake/slab-02-seams.json <the 49 modules> CFT.Foundations.CompleteResolutionSeam` — one uninterrupted run,
2026-09-30 22:23–23:00 UTC (37 min; `HomologyRestrictionShapiroDesc` is the tail), `timed_out 0`, `partial 0`,
`unmeasured []`, checker at `acd492ba9`. `CompleteResolutionSeam` is included because `port-slab-02-fix-3` tagged
its three wrappers.

## 2. What is in the slab, and what is not

* **49 modules landed** of the 50 named in this task; `CFT/FiniteReciprocity/Reciprocity.lean` was re-levelled
  to `port-finitereciprocity-l47-1` (real import level 47).
* 31 of the 49 went out in PR #21; 18 are new in this PR.
* The PR also carries **167 Lean files outside the slab** (117 new modules of later slabs, 50 further edited pre-existing files) that
  landed on `port/cft` early. They pass rule 1 / rule 5 above; their seams belong to their own slabs'
  finalize tasks (each was gate-checked on landing). Session 1's seamcheck of the 36 that existed then is the
  addendum at the end.
* No open task in the slab's tree: `fix-1` … `fix-5` and `port-profinitecohomology-l02-4-1` (the `gNegOne` tag)
  are complete; the slab has no `deferred` verdict.

## 3. Slab totals (seams), `.lake/slab-02-seams.json`

* 50 modules (49 + `CompleteResolutionSeam`), 20 839 lines, theorems checked **585** (session 1: 542 over the 49
  with the old filter; session 2: 584), strict-check failures **262** (44.8%; Mathlib's own noise floor 30.6%):
  declared 47, hidden 215; `hb_timeout` 0; `fail_default_fail` 8.
* `ours` rows (a `needs_ours` entry, classified by declaring module): captured hidden **0**, captured declared
  **2** (`ContinuousInfResDimShiftSES.layerInfResSESaX1CohMap_eq_map`, `PElementary.restrictHom_surjective`),
  uncaptured **13** (§4.3).
* **26 rows are `captured: false`**; 13 have `ours` constants in their raw trace. The gate skips them; §4.3 checks
  each by hand.
* 157 `implicit_reducible` tags in the 50 files; **248 verdict files** name a slab-2 task (214 `tagged`,
  34 `api-lemma`; **no `difficult`, no `deferred`**), 40 of them written by the fix tasks (fix-1 9, fix-2 4,
  fix-3 4, fix-3-1 3, fix-3-1-1 13, fix-4 2, fix-5 5) and 7 by `l02-4-1`.
* 48 `erw` in 6 modules; every one carries a site comment (fix-1 re-tested ShapiroDesc's and FBDelta's by hand, one
  site per proof per compile; one freed, inside a `def`'s `comm'` field).

## 4. The slab-level ledger check (rule 3)

### 4.0 Final state (session 3)

| module | theorem | row | `needs_ours` | verdicts | annotation |
|---|---|---|---|---|---|
| `ContinuousInfResDimShiftSES` | `layerInfResSESaX1CohMap_eq_map` | declared, captured | `groupCohomologyIsoOfCompatiblePair`, `cochainsIsoOfCompatiblePair` | `restructured` both | `construction` (fix-4) |
| `Triviality.PElementary` | `restrictHom_surjective` | declared, captured | `ihomShortComplex` | `api-lemma` | yes (`port-triviality-l02-1`) |

No captured hidden `ours` row. `ContinuousInfResDimShiftSES`'s declared row went from 4 `needs_ours` to 2 when
fix-4 tagged `layerInfResLeftIso` and `layerQuotQuotEquiv` (in `ContinuousInfResDiagram.lean`); the flag stays
load-bearing (`rw [Iso.comp_inv_eq]` fails without it, the quoted error is in the annotation).

### 4.1 Session 2: declared `ours` seams without annotation, new to the PR (→ `port-slab-02-fix-4`, closed)

| module | theorem | session-2 state | how fix-4 closed it |
|---|---|---|---|
| `ContinuousInfResDimShiftSES` | `layerInfResSESaX1CohMap_eq_map` | declared, 4 `ours` needs, no annotation | tagged 2 wrappers, annotated (§4.0) |
| `TateNegOneShapiroCrux` | `xInv_comp_gNegOne` | declared (`.types false`), needs `Rep.ofMulActionDualIso` | a `Fintype G` instance mismatch (`[Finite G]`+`Fintype.ofFinite` vs ambient), rewritten by `Subsingleton.elim`; dead marker removed; row OK |
| `TateNegOneShapiroCrux` | `negOneFwd_apply_eval` | uncaptured, declared via `maxRecDepth 10000` | marker dead, removed; minimised with raised `maxRecDepth`: Mathlib-only |

The worker gate had passed the first two only because they were byte-identical to `port/cft`
(`inherited_theorem`). **Next time**, run the slab-level `port_gate_check.py seams` with
`PORT_GATE_BASE=$(git merge-base main HEAD)`, not only the worker default.

### 4.2 Session 2: newly exposed `ours` rows in slab modules already on main (→ `port-slab-02-fix-5`, closed)

| module | theorem | `needs_ours` (session 2) | fix-5 |
|---|---|---|---|
| `ClassFormations.InflationRestrictionDegTwo` | `range_tateInflation_two_eq_ker_res` | `RelativeInflation.tateInflationHom` | tagged; residual Mathlib-only |
| `ProfiniteCohomology.HomologyDualityChainIso` | private `deflShifted_shiftedHomology_eq` | `shiftedHomologyIso` | tagged |
| `ProfiniteCohomology.HomologyDualityChainIso` | private `deflShifted_chain_sc'_τ₂` | `shiftedSc'Iso` | tagged |
| `ProfiniteCohomology.HomologyDualityChainIso` | `truncHomToHomology_deflCochain_eq_deflationHomology` | `truncHomHomologyToHomology` | tagged |
| `Triviality.PElementary` | private `invCoprodIncl_invCoprodEquivAux` | private `invCoprodEquivAux` | tagged; row OK |
| `ProfiniteCohomology.TateNegOneShapiroReadOff` | `fNegNegOne_comp_dualHomChains_symm` (declared by a dead `maxRecDepth 4000`) | `Rep.ofMulActionDualIso` | marker removed; `Fintype` mismatch normalised by `subst`; row OK |

### 4.3 Uncaptured rows with `ours` in the trace (13) — all resolved

| module | theorem(s) | `ours` in raw trace | status |
|---|---|---|---|
| `HomologyRestrictionShapiroDesc` | `DfUnderlying_mk`, `barCoinvψUnderlying_mk`, `indBaseChangeUnderlying_{mk,indVmk}`, `coinvChangeHom_{dNext,map_comp}`, `changeOfGroupNormalFormWitness_eq_coinvChangeMap` | the four `*Underlying`/`coinvChangeHom` defs | verdicts (`api-lemma`) and annotations by fix-1 |
| `Cup.DiagonalDifferential` | `termIso_d_seam` | `Rep.ofMulActionDualIso` | `api-lemma`, annotated `upstream` (fix-3) |
| `Foundations.DualHomChainsFreeDuality` | `diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual` | `Rep.freeDualIso`, `Rep.freeBasis` | `api-lemma` both, annotated (fix-3-1-1) |
| `Foundations.FreeDualTranspose` | `freeDualTranspose_comp` (hidden) | `Rep.freeDualIso` | not load-bearing (`local irreducible` test, fix-3-1-1) |
| `TateNegOneShapiroCrux` | `negOneFwd_apply` | `Rep.ofMulActionDualIso` | `api-lemma`, annotated |
| `TateNegOneShapiroCrux` | `negOneFwd_apply_eval` (now hidden) | `Rep.ofMulActionDualIso` | minimised with raised `maxRecDepth` by fix-4: Mathlib-only, `needs_ours []` |
| `TateNegOneShapiroReadOff` | `readOffChainMap_negOne_eval` | `fNegMid`, `fNegMidMap`, `shapiroCoeff`, `Rep.ofMulActionDualIso` | minimised with raised `maxRecDepth` by fix-2: Mathlib-only; `fNegMid*` not load-bearing, annotated `upstream` |

The 6 `difficult` verdicts in the ledger all predate slab 2 (slab-1 report §7, plus
`CompleteResolution.{homotopyEquiv,homologyIsoOp}` from `port-foundations-p15-seamtags`).

## 5. Per-module measurements

`hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate judges); uncaptured rows are §4.3's.
`tags` = `implicit_reducible` occurrences in the module's own file; `lines` as seamcheck reports them.

| module | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | tags |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.Axioms` | 203 | 8 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ClassFormations.CompactPSylowLift` | 299 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FinitePSylowProjector` | 612 | 22 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 4 |
| `CFT.ClassFormations.InflationRestrictionDegTwo` | 258 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 |
| `CFT.ClassFormations.ProfinitePSylowMap` | 60 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelativeInflationDelta` | 218 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 3 |
| `CFT.ClassFormations.RelativeTNSyzygy` | 361 | 13 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ClassFormations.UniversalNorms` | 191 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 4 |
| `CFT.Cup.DiagonalDifferential` | 238 | 3 | 2 | 0 | 2 | 0 | 0 | 1 | 1 | 1 |
| `CFT.Cup.DiagonalDifferentialPos` | 92 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `CFT.Cup.DiagonalDifferentialSeam` | 158 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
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
| `CFT.ProfiniteCohomology.HomologyDualityChainIso` | 913 | 18 | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 6 |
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
| `CFT.ProfiniteCohomology.TateNegOneShapiroCrux` | 277 | 7 | 4 | 3 | 1 | 0 | 0 | 3 | 2 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroReadOff` | 474 | 10 | 7 | 4 | 3 | 0 | 0 | 1 | 1 | 1 |
| `CFT.ProfiniteCohomology.TateNormSnakeMorphism` | 127 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.PElementary` | 1685 | 47 | 19 | 18 | 1 | 0 | 1 | 0 | 0 | 14 |
| `CFT.Triviality.SubmoduleFree` | 69 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.TwoOutOfThreeGeneral` | 71 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total (50 modules)** | **20839** | **585** | **262** | **215** | **47** | **0** | **2** | **26** | **13** | **157** |


## 6. What the PR reviewer should look at

1. **§4.0** — the two declared `ours` rows and their annotations; §4.1–§4.2 for what fix-4/-5 changed (7 tags, 3
   dead markers removed, two `Fintype` instance mismatches normalised by `Subsingleton.elim`).
2. **Reshaped statements (Edison's TopRep ruling, option b).** Over the whole PR diff `sigdiff` now prints **164
   statements for 19 modules**. This slab's six: `ColimitBridge` 44, `ContinuousCohomologyTransport` 13 (+8 recorded
   drops), `DiscreteContinuousComparison` 12, `ClosedSubgroupTransport` 3, `DiscreteHomogeneousCochains` 2,
   `ContinuousCohomologyTransportInf` 1. Other slabs' (landed early): `ContinuousInducedAcyclic` 22,
   `ContinuousInvariantsEv1` 22, `ContinuousCochainShortExact` 20, `ContinuousRestriction` 7,
   `ContinuousCohomologyBiproductZero` 5, `FiniteGroupCohomology` 4, `ContinuousDimensionShiftLES` 3,
   `ContinuousCohomologyTransportFinite` 2, `JointSurjectivity` 2, `LayerAgreement` 1, `LayerAnnihilation` 1,
   `Torsion` 1, `ColimitReflect` 0 (as `sigdiff` prints them at `acd492ba9`). Check each against `tasks/sources/CONTCOHOM_TOPREP.md` §2.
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
   Since then fix-4 tagged `layerInfResLeftIso`/`layerQuotQuotEquiv` (`ContinuousInfResDiagram`) and fix-5
   `tateInflationHom` (`RelativeInflation`) plus four in slab modules. Each has a verdict file; the wrapper licence
   (Part II §8) is the reviewer's call.
7. **Markers kept for elaboration only**: 6 `respectTransparency` in `ContinuousInfResDimShiftSES` (4 `upstream`,
   2 with the `rw` error quoted — one of those two, `layerInfResSESaX1CohMap_eq_map`, is now measured, §4.0), `NormSnakeInputHomNegOne.normSnakeInputHomL₀` ("`simp` made no progress"),
   `NormSnakeSeamMorphism`'s two `.types` markers.

8. **What the corrected checker changed.** `port-slab-02-finalize-1` (filter) and `port-slab-02-fix-3-1`
   (classifier) moved the slab from `542 theorems; hidden ours 0; declared ours 1` to `578 (+6 in
   CompleteResolutionSeam); captured hidden ours 5 (all inherited from main); declared ours 4`. The `internalName`
   filter change alone added 36 theorems in the 49 modules; `Rep.ofMulActionDualIso`, `Rep.freeDualIso`,
   `Rep.freeBasis` and the `HomologicalComplex.reshape` family became `ours`. After fix-4/-5 (session 3):
   `585; captured hidden ours 0; declared ours 2`, identical against both bases.

## 7. Outside the slab (informational)

The 167 non-slab Lean files of the PR diff pass rule 1 and rule 5 (§1). Their seams are their own slabs' finalize
work; session 1 measured the 36 that were in the diff then (addendum). Not re-measured in sessions 2–3.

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
* `port-profinitecohomology-l02-4` (+`-4-1`): 18 tags incl. `restrictedRes`/`tateRes` whose earlier
  deferral had no live owner (§F32); `gNegOne` deferred, then tagged by `-4-1`.
* `port-slab-02-fix-1` … `-fix-5` (+`-3-1`, `-3-1-1`) and `port-slab-02-finalize-1`: the slab-level findings of
  §4 (40 verdicts, the seamcheck `internalName` filter and `ours` classifier fixes).
* `port-profinitecohomology-l02-5`: 20 tags in six landed Foundations modules; 0 declared seams left.
* `port-triviality-l02-1`: 13 tags incl. `TateTrivial`; `isIso_dist` restructured; one declared seam.

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4207 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings / sigdiff over the 197 PR files, PORT_GATE_BASE=57b9180c8
python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 10 --timeout 3600 \
        --out .lake/slab-02-seams.json $(cat .lake/slab02-cftmods.txt) CFT.Foundations.CompleteResolutionSeam
F="$(sed 's/\./\//g;s/ /.lean /g;s/$/.lean/' .lake/slab02-cftmods.txt) CFT/Foundations/CompleteResolutionSeam.lean"
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-02-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=57b9180c8 python3 scripts/port_gate_check.py seams .lake/slab-02-seams.json $F   # rules 2-4 OK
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

