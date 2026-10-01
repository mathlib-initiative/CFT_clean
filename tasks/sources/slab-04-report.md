# Slab 4 — PR report (`port/cft`, 76 modules) — complete

Written by task `port-slab-04-finalize`, session 1, 2026-10-01 (worktree `worktree_000142`, HEAD `156015e21`).
Scope: the 23 chunk tasks `port-*-l05-*` … `port-*-l07-*` of slab 4 and their two children
(`port-profinitecohomology-l05-2-1`, `-l06-2-1`), verified **as a unit** against `PORT_STANDARD.md` §3.
**Status: mergeable.** Against both the worker base (`port/cft`) and the PR base (`git merge-base main HEAD` =
`57b9180c8`) the slab reads `659 theorems in 76 module(s); hidden ours 0; declared ours 0; hb-timeout 1`. All 16
declared rows are annotated; every one of the 10 uncaptured rows with `ours` constants in its raw trace is resolved
by a measurement (§4). No Lean was changed by this task; one annotation was added (§4.2).

## 1. Verdict and checks

The PR base is `57b9180c8` (`main` = `f2dd4e4d2`, the merge of PR #21). The PR is the whole branch: **230 Lean
files** (168 new, 62 pre-existing files edited) at `156015e21`. All 76 slab modules are new in the PR.

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (4240 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`; checker self-tests OK) |
| sorry census | `python3 scripts/sorry_check.py --check` | 0 licensed sorries (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py global-options <230 files>` | OK — none added (9 inherited lines in pre-existing files) |
| rule 5 (warnings) | the 230 files' lake `.trace` logs (`log` entries of level `warning`/`error`) | **0** |
| rule 5 (statements) | `sigdiff port-source <168 new>` + `sigdiff 57b9180c8 <62 pre-existing>` | OK — preserved; **26 reshaped** modules print 178 statements (§6 item 1) |
| rules 2-4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-04-seams.json <76 files>` | `659 theorems in 76 module(s); hidden ours 0; declared ours 0; mode attempt; hb-timeout 1` → OK |
| rules 2-4, PR view | `PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-04-seams.json <76 files>` | same → OK |
| slab-level ledger check | every `ours` row, captured or not (`python3 tasks/sources/slab-02-analyse.py .lake/slab-04-seams.json`) | OK — §4 |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --timeout 3600 --out
.lake/slab-04-seams.json <the 76 modules>` — one run, 2026-10-01 01:56–02:12 UTC (16.5 min; the last three
modules, `ContinuousRestriction`, `FiniteLayerResSquare`, `LayerAgreementDelta`, took the final ~10 min),
`timed_out 0`, `partial 0`, `script_errors 0`, `unmeasured []`. A first start of the same command, launched as
`( nohup … & )` inside a tool call that then hit its timeout, was killed with that call's process group after 26
modules and wrote no JSON; restarted with `setsid nohup … </dev/null &`. `seam_report.py --mathlib
/tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-04-seams.json --repo slab=.` (`dashboard/convention.json`
is the constant list, not a seamcheck output, and is rejected as `--mathlib`): hidden buckets **ours 0**, upstream
64, convention 225, unknown 11.

## 2. What is in the slab, and what is not

* **All 76 listed modules landed** (none re-levelled; every name exists as a file, checked before the run).
* The PR carries **154 Lean files outside the slab** (92 new modules of other slabs — slabs 2/3 and early
  level-8+ modules — and the 62 edited pre-existing files). They pass rule 1 / rule 5 above; their seams belong to
  their own slabs' finalize tasks. Not re-measured here.
* No open task in the slab's tree: all 23 chunks and both children are `complete`. Retirement map: **no row
  added** by a slab-4 task (`git log -- tasks/sources/retirement_map.json`: the last two rows are slab 3's).
* The ledger holds **one `deferred` verdict** (`CFT.Cup.negPosAWRevEquiv`, task `port-cup-l10-1-1`, open; its
  module `Cup.DiagonalChain` has not landed, so nothing in this PR depends on it) and **6 `difficult`** ones, all
  from slab 1 (`barCmpFamily`, `barCmpDown`, `barCmpLift`, `ihomIndLeftIso`, `CompleteResolution.homotopyEquiv`,
  `CompleteResolution.homologyIsoOp`: choice/recursor-built constructions, `TechDebt.md` Part II §8 "wrapper
  licence"). **No slab-4 row cites a `difficult` definition** (declared ours 0).

## 3. Slab totals (seams), `.lake/slab-04-seams.json`

* 76 modules, 26 180 lines, theorems checked **659** (+1 `hb_timeout`, `CoinvariantsIndCorLayer.mk'_comp_subtype_eq`),
  strict-check failures **320** (48.6%; Mathlib's own noise floor 30.6%): declared 16, hidden 304;
  `fail_default_fail` 14.
* `ours` rows: captured hidden **0**, captured declared **0**; **17 rows `captured: false`**, 10 of them with
  `ours` constants in the raw trace (§4.1). The gate skips uncaptured rows; §4.1 measures each.
* `checked = 0` in one module (`HTwoProfiniteZ`, 44 lines: one `def`, no theorem — grepped).
* 100 `implicit_reducible` occurrences in the 76 files. **136 verdict files** name a slab-4 task: 108 `tagged`,
  28 `api-lemma` (no `restructured`, `difficult` or `deferred`). 86 `tagged` verdicts are for definitions in slab
  modules; **22 `tagged` + 7 `api-lemma` are for definitions in 13 already-landed modules** (§6 item 5). Every
  `tagged` verdict's definition carries the tag in the tree (checked by script; `coeffTraceRes`'s sits above an
  8-line comment).
* 20 `erw` in 6 modules (§6 item 4).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (16) — all annotated

No declared row has a captured `needs_ours`. 13 are annotated `upstream` (`PresentationBridgeNegOne` 2,
`CorestrictionLimit` 2, `LayerAgreementDelta` 3, `RestrictionLimit` 3, `TatePositiveExact` 2,
`TateProfiniteZeroInvLim` 1) or `upstream` after a probe (`TateDeltaDeflationNegOne.tateδ_comp_deflationTateZero_eq`,
§4.1); `Cup.Diagonal.diagonalφ_counit_hom_single` is annotated `construction` on `CFT.Cup.diagonalφ` (verdict
`api-lemma`, `port-cup-l06-1`); `Cup.DiagonalMixedRHS.tensorRightDiff_single` (a `maxRecDepth 8000` marker) had
no annotation and got one here (§4.2). No `respectTransparency` marker in the 76 files sits on a `def`
(the slab-3 blind spot; checked by script over every `set_option … in` line).

### 4.1 Uncaptured rows (17) — the 10 with `ours` in the raw trace are resolved

Two probes: **(a)** `.lake/seamprobe_rd.py` = `scripts/seamprobe.py` with `set_option maxRecDepth 20000` after
the imports (the slab-3 recipe); **(b)** the source-level test of Part II §20: the module compiled with
`set_option allowUnsafeReducibility true` + `attribute [local irreducible] <D>` after its imports (`lake env lean
.lake/scratch/irr/<X>.lean`). (b) compiling clean means no proof in the module needs `D` to unfold. Negative
control: under the same attribute, the `rfl` lemma `Rep.ofMulActionDualIso_hom_hom_apply` fails (`Type
mismatch … rfl`), so the attribute does bite on imported definitions. Plus **(c)**
`dashboard/tools/seam_allow_probe.py` with an explicit candidate set.

| module | theorem | row | `ours` in raw trace (verdict) | resolution |
|---|---|---|---|---|
| `Cup.DiagonalComposite` | `φneg_comp_dcomp_negSucc_single`, `φneg_zero_comp_d_negSucc_single` | hidden, maxRecDepth | `Rep.ofMulActionDualIso` (`api-lemma`) | (a): captured, `L = [Representation.IntertwiningMap.comp]`; (b) clean |
| `Cup.DiagonalComposite` | `mixedNegIso_conj_d_single`, `phiPosNeg_comp_dcomp_negSucc_single` | hidden, maxRecDepth | same | (a): `L = [Eq.mpr, eqToHom, IntertwiningMap.comp, eqToIso, IntertwiningMap.id]`; (b) clean |
| `Cup.DiagonalComposite` | `phiPosNeg_comp_dcomp_negInt_single`, `φneg_comp_dcomp_negInt_single` | hidden, maxRecDepth | same | (a): `L = [Eq.mpr, eqToHom, finCongr, IntertwiningMap.id]`; (b) clean |
| `Cup.DiagonalMixedRHS` | `tensorRightDiff_single` | declared (`maxRecDepth`), hb timeout | same | (a) still uncaptured (isDefEq timeout); (b) clean → Mathlib-only; annotated `elab-depth` (§4.2) |
| `Cup.Diagonal` | `diagonalφ_counit_hom_single` | declared, default-ok | `CFT.Cup.diagonalφ` (`api-lemma`) | annotated `construction` by `port-cup-l06-1`; (b) impossible (defined in the module) |
| `ProfiniteCohomology.ContinuousRestrictionConjugation` | `forget_continuousLayerRes_eq_conj` | hidden, hb timeout | `ContRepresentation.relInvariants` (`api-lemma`) | (b) clean → not load-bearing; (c) with the raw trace times out at 1 000 000 hb, so the Mathlib set stays unknown |
| `ProfiniteCohomology.TateDeltaDeflationNegOne` | `tateδ_comp_deflationTateZero_eq` | declared, hb timeout | `kernelBridgeNegOne`, `tateZeroCokernelIso`, `Foundations.tateCohomologyNegOneIsoKerNorm` (**no verdicts**) | (c) `MIN [Rep.quotientToInvariantsFunctor]` in 0.86 s (confirms `port-profinitecohomology-l05-2-1`); (b) clean with all three irreducible → no verdict needed; annotation `upstream` stands |

The other 7 uncaptured rows have no `ours` constant in the raw trace. Two are `default-ok`
(`Diagonal.reindexDiag_phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner`, `DiagonalMixedRHS.tensorLeftDiff_single`):
their raw trace is the full default unfolding, a superset of `L`, so no `ours` seam. Five are `DEFAULT-FAIL`
(heartbeat timeout), where the raw trace is a *prefix* and proves nothing: `ContinuousChangeCompat.homologyMap_resForgottenCochainMap`
(hidden; the chunk notes trace it to a `Functor.comp` object reduction), `TateProfiniteZeroInvLim.tateProfiniteTransition_zero_eq_coeffMapGen`
(hidden), and three declared rows annotated `upstream` (`LayerAgreementDelta.layerContAgreementIso_groupCohomologyδ_eq_contδ{,_gen}`,
`TateProfiniteZeroInvLim.tateProfiniteTransition_zero_eq_quotientMap`). The probe (c) with each raw trace fails
(`ARG`/timeout), so these five are **unmeasured**. Reviewer item, not a ledger failure: no `ours` definition is
named, so there is no verdict to be missing.

### 4.2 A declared marker without an annotation (annotated by this task)

`Cup.DiagonalMixedRHS.tensorRightDiff_single` carries `set_option maxRecDepth 8000 in` from port-source. Part II §20
counts every core `set_option … in` as a declaration, but the chunk (`port-cup-l07-1`) recorded it only in its
notes (load-bearing: removing it gives `maximum recursion depth` at the `change`). The row is uncaptured, so neither
the gate nor the chunk's run asked for an annotation. Added
`CFT.Cup.DiagonalMixedRHS::maxRecDepth=8000::tensorRightDiff_single` (`cause: elab-depth`, the existing cause for
`maxRecDepth` markers) to `dashboard/annotations.json`, with probe (b)'s evidence that its only `ours` constant
is not load-bearing.

## 5. Per-module measurements

All 76 modules are new in the PR. `hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate
judges); uncaptured rows are in §4.1. `tags` = `implicit_reducible` occurrences in the file; `tag verdicts` = slab-4
`tagged` verdicts whose definition lives in the file; `erw` outside comments.

| module | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | tags | tag verdicts | `erw` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.FlexibilityProduct` | 478 | 16 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.LayerTateZeroIso` | 184 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerUniversalNorms` | 298 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `CFT.ClassFormations.RelativeTNCohTrivialLayer` | 400 | 11 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ResNoMinimalOpenNormal` | 123 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ResWLayerFixedRepBridge` | 282 | 9 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ClassFormations.RestrictedTateDeltaZeroSeam` | 112 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictionFormationModule` | 241 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESDefs` | 218 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.TateZeroInvariantsSurjection` | 452 | 13 | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ThreadNormImage` | 108 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UniversalNormColumns` | 532 | 19 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 5 | 5 | 0 |
| `CFT.Cup.Cochain` | 309 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Cup.Diagonal` | 1555 | 53 | 32 | 31 | 1 | 0 | 0 | 2 | 1 | 1 | 1 | 2 |
| `CFT.Cup.DiagonalChainPlusMinus` | 299 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.Cup.DiagonalComposite` | 1733 | 46 | 34 | 34 | 0 | 0 | 0 | 6 | 6 | 0 | 0 | 10 |
| `CFT.Cup.DiagonalMinusPlusBoundary` | 154 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedRHS` | 235 | 5 | 3 | 2 | 1 | 0 | 0 | 2 | 1 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalSeamSubstrate` | 331 | 8 | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.Duality.DeflNegHomologyMap` | 105 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.DeflationChainMapAssembly` | 325 | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.DeflationChainMapNeg` | 215 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 2 |
| `CFT.Duality.DeflationChainMapNegContinuous` | 249 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.DeflationChainMapPos` | 503 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Duality.FiniteLayerCompact` | 1133 | 28 | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.FiniteLayerCupNegBridge` | 229 | 6 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.PresentationBridgeNegOne` | 219 | 3 | 3 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.ProfiniteDeflationLimPass` | 629 | 12 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.Duality.ThirdIsoReconcile` | 181 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CoinvariantsIndCorLayer` | 284 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 3 |
| `CFT.ProfiniteCohomology.ContinuousChangeCompat` | 204 | 6 | 6 | 6 | 0 | 0 | 0 | 1 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousCochainShortExact` | 759 | 32 | 15 | 15 | 0 | 0 | 0 | 0 | 0 | 5 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousDimensionShiftIso` | 185 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousDimensionShiftLES` | 303 | 14 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 5 | 4 | 0 |
| `CFT.ProfiniteCohomology.ContinuousRestriction` | 338 | 6 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 7 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousRestrictionConjugation` | 153 | 3 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CorestrictionColimit` | 280 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 3 | 3 | 0 |
| `CFT.ProfiniteCohomology.CorestrictionLimit` | 784 | 19 | 12 | 10 | 2 | 0 | 0 | 0 | 0 | 5 | 5 | 0 |
| `CFT.ProfiniteCohomology.DoubleCosetIndex` | 383 | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.FiniteLayerResSquare` | 480 | 11 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.HSideColimit` | 227 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.HSideLimit` | 139 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.HTwoProfiniteZ` | 45 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.HomologyCoindDeltaLHS` | 279 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroIndIsoBarPresentationDegOne` | 140 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroRestrictedResolutionComparisonDegOne` | 165 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.InvariantsLeftExact` | 120 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.JointSurjectivity` | 114 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerAgreementDelta` | 577 | 16 | 9 | 6 | 3 | 0 | 0 | 2 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.LayerAnnihilation` | 115 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerBridge` | 142 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerCoefficients` | 125 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerIso` | 123 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.LayerShortExact` | 288 | 9 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.PontryaginColimitLimit` | 473 | 17 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 8 | 7 | 0 |
| `CFT.ProfiniteCohomology.PrimeToOrderVanishing` | 280 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.RestrictionColimit` | 112 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.RestrictionLimit` | 532 | 13 | 12 | 9 | 3 | 0 | 0 | 0 | 0 | 8 | 8 | 0 |
| `CFT.ProfiniteCohomology.Tate` | 978 | 21 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 5 | 5 | 0 |
| `CFT.ProfiniteCohomology.TateCorInvariants` | 310 | 6 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateDeltaDeflationNegOne` | 172 | 4 | 4 | 3 | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateFunctor` | 443 | 18 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 3 | 3 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneResNaturality` | 214 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.TatePositiveExact` | 513 | 12 | 8 | 6 | 2 | 0 | 0 | 0 | 0 | 3 | 3 | 2 |
| `CFT.ProfiniteCohomology.TateProfiniteGrpTransport` | 126 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateProfiniteNormMult` | 507 | 11 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateProfiniteZeroInvLim` | 1099 | 27 | 10 | 9 | 1 | 0 | 0 | 2 | 0 | 10 | 10 | 0 |
| `CFT.ProfiniteCohomology.TateRestrictionColimit` | 91 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateRestrictionLimit` | 147 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateShapiroCompleteStandardPresentationDegOne` | 157 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TopologyFiniteLayers` | 226 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.Torsion` | 116 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCup.HomLayerFinGen` | 307 | 9 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Triviality.Criterion` | 452 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.CriterionGeneral` | 127 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.HomVanish` | 214 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total (76 modules)** | **26180** | **659** | **320** | **304** | **16** | **0** | **0** | **17** | **10** | **100** | **86** | **20** |

## 6. What the PR reviewer should look at

1. **Reshaped statements (Edison's TopRep ruling, option b).** Over the whole PR diff `sigdiff` prints **178
   statements for 26 modules**. This slab's 13 print 47: `ContinuousCochainShortExact` 20 (+2 recorded drops,
   `asFunctor_preservesZeroMorphisms` / `asFunctor_preservesFiniteLimits`: the `MultiInd` tower, no consumer),
   `ContinuousRestriction` 7, `FiniteLayerResSquare` 6, `ContinuousDimensionShiftLES` 3, `LayerAgreementDelta` 3,
   `JointSurjectivity` 2, `ContinuousDimensionShiftIso` 2, `PrimeToOrderVanishing` 2, `LayerAnnihilation` 1,
   `ContinuousRestrictionConjugation` 1, `ContinuousChangeCompat` 0, `TatePositiveExact` 0, `Torsion` 0. Five were
   *added* to `tasks/sources/reshaped_modules.json` by their chunks (not on the original list):
   `ContinuousCochainShortExact`, `ContinuousDimensionShiftLES`, `Torsion`, `ContinuousDimensionShiftIso`,
   `ContinuousRestrictionConjugation` — the last because port-source used the defeq `fixedRepTop A U =
   discreteModel (fixedRep A U)`, now a conjugation by `relInvariantsDiscreteModelIso`. Check each against
   `tasks/sources/CONTCOHOM_TOPREP.md` §2.
2. **Linter suppressions on statements.** Four `set_option linter.unusedVariables false in` keep port-source
   binders the proofs no longer use: `ResWLayerFixedRepBridge` `resOpenNormalSubgroup`, `resDeckEquiv` (`hVW`);
   `ProfiniteDeflationLimPass` `tateProfiniteMapPSylow_injective`, `_surjective` (`hA`). Scoped, so rule 1 passes,
   but Part II §12 forbids silencing a linter and §21 prescribes `have _ := h` (used at 4 other sites of the slab);
   slab 3 shipped four of the same kind. Edison's call.
3. **Declarations over 40 lines**: 50 in 28 files (counted by script, statement included). Three exceed 100
   lines, each with the extraction analysis above it: `CorestrictionLimit.corCochainMap_comp_inflation_interLayer`
   (112; 126 → 90 after three extracted lemmas), `FiniteLayerCompact.coeffTopology_continuous_deflZeroInvMap` (104;
   bulk is the inverse `Equiv`, would vanish with a redefinition the norm-submodule API rules out),
   `DeflationChainMapAssembly.deflCoeffNeg_norm_mapsTo_ker` (103; ≈200 at port-source; the norm-tower lemma shared
   with `layerNorm_comp_normTransition` is the named next extraction). Four 41–46-line bodies (30–42 code lines
   once comments are dropped) have no three-questions comment: `RestrictionFormationModule.formationModuleResInfSquare`,
   `FiniteLayerCupNegBridge.continuous_expand`, `DoubleCosetIndex.corLayerRightCosetEquiv`, `corLayerFiberEquiv`.
4. **`erw` (20 in 6 files)**, each with a site comment or a chunk note: `Cup.DiagonalComposite` 10
   (`sweep_erw.py`: not demotable after the l06 tags; `termEntries` carrier / `eqToHom` between defeq objects),
   `CoinvariantsIndCorLayer` 3 (`sweep_erw.py` 0/3), `Cup.Diagonal` 2, `DeflationChainMapNeg` 2,
   `TatePositiveExact` 2, `DiagonalSeamSubstrate` 1 (each with the `rw` failure at the site).
5. **Tags in landed modules.** 22 `tagged` verdicts of slab-4 tasks are for definitions in 11 pre-existing
   files: `Cup.DiagonalBasis` 9 (`phiNonneg`, `phiNegPos`, `phiPosNeg`, `φneg`, `negSplitFun`, `mixedPosIso`,
   `mixedDomainIso`, `ofMulActionTensorIso`, `actionOfMulActionProdIso`), `ColimitBridge` 3 (`sccompatForget`,
   `forgetHomologyNatIso`, `bridgeU`), `Deflation` 2 (`deflationTransportIso`, `TateδDeflationSquare`), `UniversalNormLimits`, `DiagonalPlusMinus`,
   `ForMathlib/…/ContCohomology/Inflation`, `Foundations.ChangeOfGroup`, `FiniteLayerCocone`, `LayerAgreement`,
   `Triviality.FreeResolution`, `Foundations.CompleteStandardComplex` (`completeStandardComplex.augmentation`) 1
   each; plus 7 `api-lemma` verdicts in `Deflation` 3, `UniversalNormLimits` 2, `TateNegOneNaturality`,
   `UniversalNorms`. The wrapper licence (Part II §8) is the reviewer's call.
6. **Reducibility edits that are not tags.** `Cup.DiagonalComposite` keeps port-source's file-level `attribute
   [local irreducible] CFT.Foundations.dualStandardComplex_xIso` (not a rule-1 form; deleting it gives heartbeat
   timeouts / max recursion at 5 sites, `port-cup-l07-1`). `TatePositiveExact` scopes port-source's seal as
   `set_option allowUnsafeReducibility true in attribute [local irreducible] Rep.quotientToInvariants in` on
   `tateProfiniteContCohomologyIso_naturality` (annotated `upstream`). Three tags are standalone `attribute
   [implicit_reducible]` lines rather than `@[…]` on the declaration (`ResWLayerFixedRepBridge` ×2, `TateLESDefs`
   `residualRep`; cosmetic, Part II §8).
7. **`omit … in` lines**: 276 in 50 of the 76 files (forced by the zero-warning rule once the blanket
   `Fintype.ofFinite` instances went); `sigdiff` cannot see them (Part II §21: disclose).
8. **Five unmeasured `DEFAULT-FAIL` rows** (§4.1), none naming an `ours` constant.

## 7. Outside the slab (informational)

The 154 non-slab Lean files of the PR diff pass rule 1 and rule 5 (§1). Their seams are their own slabs'
finalize work (slabs 2 and 3: `tasks/sources/slab-0{2,3}-report.md`).

## 8. Retirement-map entries added by slab-4 chunks

None.

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma) | notable |
|---|---|---|
| `port-classformations-l05-1` | 2 / 4 | carrier-literal subgroup tagged (statement projects a membership); composite-level `_coe` rfl lemma |
| `port-classformations-l06-1` | 0 / 0 | `rw [def, Submodule.mem_iInf]` instead of `simp` in a `mem_` lemma |
| `port-classformations-l07-1` | 3 / 9 | `simp only [rfl-lemma]` → `rw` (Part II §20) |
| `port-classformations-l07-2` | 5 / 0 | `fixedRep` → `Rep.quotientToInvariants` (map row exists); disclosed `omit` |
| `port-cup-l05-1` | 6 / 0 | `phi*`/`mixed*Iso` tags turned two BUMP-era `erw` into `rw` |
| `port-cup-l06-1` | 3 / 1 | `unfold diagonalφ` → `rw [diagonalφ]` cleared 6 seams; tactic-level markers in `diagonalφ_counit_hom_single` |
| `port-cup-l07-1` | 6 / 0 | `sweep_erw.py` after tagging: 13 of 23 `erw` demoted |
| `port-duality-l05-1` | 0 / 0 | all 5 scoped flags were artefacts of the file-level `Fintype.ofFinite` |
| `port-duality-l06-1` | 0 / 1 | `.congr fun w => (…_coe_apply …).symm` instead of a `change` |
| `port-duality-l07-1` | 4 / 0 | `choose` + uniqueness replaced a `J ⥤ Type` sections functor; the two `linter.unusedVariables` suppressions |
| `port-profinitecohomology-l05-1` | 4 / 0 | limits in `TopRep` via `toActionTopModFunc`; universe pins in `have`s |
| `port-profinitecohomology-l05-2` (+`-2-1`) | 14 / 3 | def-before-theorem dedupe (−80 lines); `seam_allow_probe.py` written in `-2-1` |
| `port-profinitecohomology-l06-1` | 10 / 1 | `map_comp_map_congr` over variable coefficients (timeouts at concrete ones) |
| `port-profinitecohomology-l06-2` (+`-2-1`) | 20 / 2 | Foundations wrapper tag over `Rep.res` carriers; `preservesLimitIso` transport replaced an 80-line bijection |
| `port-profinitecohomology-l06-3` | 0 / 0 | `Torsion` added to the reshaped list |
| `port-profinitecohomology-l07-1` | 7 / 0 | `ContinuousRestrictionConjugation` reshaped by conjugation; group homs passed explicitly to `cochainsMap_congr` |
| `port-profinitecohomology-l07-2` | 10 / 1 | `forgottenContCochainComplex{Iso,NatIso}`, `bridgeU` tagged; bridged-square extraction 93 → 6 lines |
| `port-profinitecohomology-l07-3` | 12 / 4 | local `Cocone.mk` def tagged freed a marker and an `erw` |
| `port-profinitecohomology-l07-4` | 0 / 0 | file-level `Fintype.ofFinite` simply deleted |
| `port-profinitecup-l07-1` | 1 / 1 | `Iff.rfl` `_iff` lemma for an `∃`-predicate |
| `port-triviality-l05-1`, `-l06-1`, `-l07-1` | 0+1+0 / 0+1+0 | `rw [Def] at h ⊢` for Prop-valued predicate defs; `_apply` rfl lemma before `apply_symm_apply` |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4240 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings (from .trace logs) / sigdiff over the 230 PR files, base 57b9180c8
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --timeout 3600 \
        --out .lake/slab-04-seams.json $(cat .lake/slab04-mods.txt) > .lake/seamcheck.log 2>&1 </dev/null &   # 16.5 min
F=$(cat .lake/slab04-files.txt)
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-04-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=57b9180c8 python3 scripts/port_gate_check.py seams .lake/slab-04-seams.json $F   # rules 2-4 OK
python3 tasks/sources/slab-02-analyse.py .lake/slab-04-seams.json   # every needs_ours row, its verdicts, annotations
python3 .lake/seamprobe_rd.py CFT.Cup.DiagonalComposite φneg_comp_dcomp_negSucc_single …   # §4.1 probe (a), ~3 min
lake env lean .lake/scratch/irr/DC.lean      # §4.1 probe (b): module + `attribute [local irreducible] D` (also MRHS, CRC, TDD)
python3 dashboard/tools/seam_allow_probe.py CFT.ProfiniteCohomology.TateDeltaDeflationNegOne \
        tateδ_comp_deflationTateZero_eq Rep.quotientToInvariantsFunctor              # §4.1 probe (c), MIN in 0.86 s
```

`.lake/` is gitignored; this report is the durable record.
