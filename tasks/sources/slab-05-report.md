# Slab 5 — PR report (`port/cft`, 72 modules) — complete

Written by task `port-slab-05-finalize`, session 1, 2026-10-01 (worktree `worktree_000164`, base HEAD `a284dad7f`).
Scope: the 18 chunk tasks `port-*-l08-*` and `port-*-l09-*` of slab 5 and their four children
(`port-cup-l08-1-1`, `port-cup-l08-1-1-1`, `port-cup-l09-1-1`; `port-classformations-l09-1-1` is an open refactor
follow-up, see §2), verified **as a unit** against `PORT_STANDARD.md` §3.
**Status: mergeable.** Against both the worker base (`port/cft`) and the PR base (`git merge-base main HEAD` =
`bc3127497`, the PR #22 merge) the slab reads `553 theorems in 72 module(s); hidden ours 0; declared ours 6;
hb-timeout 1`. All 6 declared `ours` rows are annotated and cite complete verdicts; every one of the 12
uncaptured rows with `ours` constants in its raw trace is resolved by a measurement (§4.1). The ledger check found
**one real `ours` seam the gate could not see** (an uncaptured declared row) and **seven unannotated markers**; this
task fixed the seam (two-line Lean change, §4.2) and wrote the seven annotations (§4.3).

## 1. Verdict and checks

The PR base is `bc3127497` (`main`, the merge of PR #22). The PR is the whole branch: **105 Lean files** (86 new,
19 pre-existing files edited) at this task's head. **55 of the 72 slab modules are new in the PR**; the other 17
(Cup level 8–9 modules) already reached `main` inside PR #22 (§2).

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (4301 jobs)` |
| gate (worktree, before) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`) |
| gate (worktree, after §4.2) | `bash scripts/port-gate.sh` | **GATE PASS** (1 changed file; `27 theorems in 1 module(s); hidden ours 0; declared ours 0`) |
| sorry census | `python3 scripts/sorry_check.py --check` | 0 licensed sorries (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options) | `PORT_GATE_BASE=bc3127497 port_gate_check.py global-options <105 files>` | OK — none added (1 inherited line in a pre-existing file) |
| rule 5 (warnings) | the 105 files' lake `.trace` logs (`log` entries of level `warning`/`error`) and `port_gate_check.py warnings` on the gate's build log | **0** |
| rule 5 (statements) | `sigdiff port-source <86 new>` + `sigdiff bc3127497 <19 pre-existing>` | OK — preserved; **14 reshaped** modules print 38 statements (§7 item 1) |
| rules 2-4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-05-seams-final.json <72 files>` | `553 theorems in 72 module(s); hidden ours 0; declared ours 6; mode attempt; hb-timeout 1` → OK |
| rules 2-4, PR view | `PORT_GATE_BASE=bc3127497 port_gate_check.py seams …` | same → OK |
| slab-level ledger check | every `ours` row, captured or not, and every core `set_option … in` line of the 72 files | OK after §4.2–§4.3 |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --out .lake/slab-05-seams.json <the
72 modules>` — one run, 2026-10-01 07:12–07:36 UTC (24 min; the tail was `HomologyIndIsoCoinf`, `ResSylow`,
`DiagonalChainPlusMinusBoundary` and last `ContinuousInflationDelta`), `timed_out 0`, `partial 0`, `script_errors 0`,
`unmeasured []`. `.lake/slab-05-seams-final.json` is the same file with `CFT.Cup.HomComplexConnecting` replaced by the
gate's post-fix measurement (`--cache` unused for it: `cached: false`); the totals are unchanged.
`seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-05-seams.json --repo slab=.`
(`dashboard/convention.json` is rejected as `--mathlib`: `KeyError 'summary'`): hidden buckets **ours 0**, upstream 64,
convention 155, unknown 11.

## 2. What is in the slab, and what is not

* **72 of the 75 listed modules landed.** Three were re-levelled by the operator before the slab ran (each imports a
  part aggregator): `ClassFormations.FiniteNakayamaTatePontryaginNat` → level 48 (`port-classformations-l48-2`),
  `FiniteHeartADeflationDelta` → 49 (`-l49-2`), `TateSurjInflationDelta` → 49 (`-l49-3`). Not measured (they do not
  exist yet); `modules_measured` = 72.
* **17 slab modules went to `main` early**, inside PR #22 (slab 2's PR, cut from the then-head of `port/cft`):
  `Cup.{CochainDescent, DegreeZeroCModelBridge, DiagonalChainPlusMinusBoundary, DiagonalCornerBridge,
  DiagonalCornerBridgeRHS1, DiagonalMixedAW, DiagonalMixedBridge, DiagonalMixedCancel, DiagonalMixedCancelMinusPlus,
  DiagonalNegEdgeBridge, DiagonalNegNeg, DiagonalNegPos, HomComplexConnecting, TateCupCochainDefs, TateNegChainRepr,
  TateNegTwoChainRepr}` and `ClassFormations.TransitionNormColumn`. No slab-level check had measured them; this one
  is their first, and it is where §4.2's seam and four of §4.3's annotations come from. The §4.2 fix edits a file
  already on `main` (sigdiff against `bc3127497`: statements preserved).
* The PR carries **50 Lean files outside the slab** (31 new modules of later slabs that landed early, and the 19 edited
  pre-existing files). They pass rule 1 / rule 5 above; their seams belong to their own slabs' finalize tasks.
* Open tasks in the slab's tree: only `port-classformations-l09-1-1` (make `Deflation`'s private
  `modHomIso_tateNegOneToH0_H0Iso_mk` public and reduce the two ClassFormations copies to it): a de-duplication
  refactor, no `sorry`, no verdict depends on it. Not a blocker.
* **Retirement map: 2 rows added** by `port-duality-l08-1` (§8).
* **Ledger.** 126 verdict files name a slab-5 task: **82 `tagged`, 40 `api-lemma`, 3 `restructured`, 1 `difficult`**
  (none `deferred`). The `difficult` one is `CFT.ProfiniteCohomology.tateLayerRelabelIso` (§5.1). Ledger-wide there
  are 7 `difficult` verdicts (the other 6 from slab 1, Part II §8 "wrapper licence") and, until this task, 1
  `deferred`: `CFT.Cup.negPosAWRevEquiv`, owner `port-cup-l10-1-1`, which is **complete** with the fix landed
  (`rw [negPosAWRevEquiv_apply]` at both sites of `CFT/Cup/DiagonalChain.lean`) but had left the file `deferred`
  (§F32 again). Re-verdicted `api-lemma` here, with the check as a `tried` entry. Ledger-wide `deferred` is now 0.

## 3. Slab totals (seams), `.lake/slab-05-seams-final.json`

* 72 modules, 24 100 lines, theorems checked **554** (553 judged + 1 `hb_timeout`: `ResSylow`'s private
  `exists_layer_res_zero_of_continuousInf_eq`), strict-check
  failures **274** (49.5%; Mathlib's own noise floor 30.6%): declared 41, hidden 233; `fail_default_fail` 10.
* `ours` rows: captured hidden **0**, captured declared **6** (all annotated `construction`, verdicts present);
  **17 rows `captured: false`**, 12 of them with `ours` constants in the raw trace (§4.1).
* `checked = 0` in three modules, all genuinely theorem-free (grepped): `ClassFormations.RelativeTNDimShiftIso` (97
  lines, one `def`), `ProfiniteCohomology.LayerTransport` (130 lines, three `def`s),
  `ProfiniteCohomology.ContinuousInfResContShiftLayerDelta` (`def`s only).
* 69 `implicit_reducible` occurrences in the 72 files. Of the 82 `tagged` verdicts, 65 are for definitions in slab
  modules and **17 `tagged` + 17 `api-lemma` + the `difficult` one are for definitions in 22 already-landed
  modules** (§7 item 5). Every `tagged` verdict's definition carries the tag in the tree (checked by script).
* 12 `erw` in 5 modules (§7 item 4); 161 `omit … in` lines in 41 files; 55 core `set_option … in` lines (§4.3).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (41)

Six have a captured `needs_ours`, all annotated `construction` with complete verdicts:
`Cup.CochainDescent.invariantsToHomCochainCyclesH0_i` (it *is* the API lemma), `.tateComplexIsoLinearYoneda_naturality`
(`homCochainComplexMap`, api-lemma), `.linearYonedaCupHomology_homologyπ_tmul` (the API lemma);
`HomologyDeflationTransitionBridgeInfTrans.deflationHomology_transition_bridge_infTrans_factor` (`fixedRepCompatIso`,
`fixedRepCompatLinearEquiv`, api-lemma); `HomologyDeflationTransitionBridgeCorLayer.…_corLayer_factor` (the same two
plus **`tateLayerRelabelIso`, `difficult`**, §5.1); `HomologyIndIsoCoinf.indIso_coinflation_corLayer_compat_functorForm_sealed`
(`corLayerIndCoeff`, api-lemma, a deliberate seal). 18 more were annotated `upstream` by their chunks, and the three
uncaptured `HomologyIndIsoCoinf` rows `construction` (§4.1). Of the remaining 14: 8 have a convention-only
load-bearing set (nothing to do), 3 are captured with non-convention Mathlib constants and had no annotation, and 3
are uncaptured with `ours` in the raw trace and had no annotation — §4.1–§4.3.

### 4.1 Uncaptured rows (17) — the 12 with `ours` in the raw trace are resolved

Probe: the module compiled with `set_option allowUnsafeReducibility true` + `attribute [local irreducible] <D…>` after
its imports (Part II §20; for `TruncHomRelabel`, whose constants are local, directly above the theorem), `lake env lean
.lake/scratch/irr/<X>.lean`, ~5 s per module. Clean = no proof in the module needs `D` to unfold (slab 4's negative
control on `Rep.ofMulActionDualIso`'s own `rfl` lemma shows the attribute bites).

| module | theorem(s) | row | `ours` in raw trace (verdict) | resolution |
|---|---|---|---|---|
| `Cup.DiagonalNegEdgeBridge` | `lhs_reindexDiag_negEdge_single` | hidden, DEFAULT-FAIL | `Rep.ofMulActionDualIso` (api-lemma) | clean (`NEB.lean`) |
| `Cup.DiagonalNegNeg` | `reindexDiag_φneg_termIso_inv_single`, `diagonalφ_neg_seam_matching` (DEFAULT-FAIL), `negneg_seam_face_frame` (default-ok) | hidden | same | clean (`NN.lean`) |
| `Cup.DiagonalNegPos` | `termIso_conj_d_negInt_single` | **declared** (`maxRecDepth 4000`), DEFAULT-FAIL | same | clean (`NP.lean`); **was unannotated** → `elab-depth` (§4.3) |
| `Cup.HomComplexConnecting` | `iCycles_cyclesCup` | hidden, default-ok | `cyclesCup`, `cochainCupBilin`, `cochainCupMap` (api-lemma) | clean |
| `Cup.HomComplexConnecting` | `linearYonedaCupHomology_delta_left`, `…_homComplexδ_right` | **declared** (`.types`), default-ok | `linearYonedaCupHomology`, `homCochainComplexMap` (api-lemma) | **failed** at `homCochainComplexMap` → fixed (§4.2), then clean (`HCCfix_irr.lean`); **were unannotated** → `upstream` (§4.3) |
| `ProfiniteCohomology.HomologyIndIsoCoinf` | `coinflationRelabelNormalFormChainMap_eq_comp`, `…_eq_D`, `toCoinvariantsMkQ_…_eq_indChangeOfGroupMap` | declared, DEFAULT-FAIL | `quotientToCoinvariantsInd{CorLayer,}Iso`, `Rep.indComp`, `Rep.indFunctorCompIso`, `Df`, `DfUnderlying`, `indBaseChangeUnderlying`, `indChangeOfGroupMap` (all api-lemma) | annotated `construction` by `port-profinitecohomology-l08-2`, verdicts complete; not re-probed |
| `ProfiniteCohomology.TruncHomRelabel` | `infTransShifted_f_eq` | hidden, DEFAULT-FAIL (max recursion) | `relabelHomDeg`, `relabelHomComplex`, `relabelLin`, `infTransTruncHomComplex`, `Duality.deflCoeffThird` (**no verdicts**) | clean with all five irreducible above the theorem (`THR.lean`) → no verdict needed |

The other 5 uncaptured rows name no `ours` constant: four `default-ok` (`DiagonalMixedAW.diagonalAW_seam_i0`,
`DiagonalMixedBridge.phiPlusMinus_caseB_rhs{1,2}_bridge`, `.rhsFamily2_codomain_single`: raw trace = full default
unfolding ⊇ `L`, so no `ours` seam) and one heartbeat `DEFAULT-FAIL`
(`ContinuousInflationDelta.contInfForgottenCochainMap_homologyMap`, hidden): its raw trace is a prefix, so it is
**unmeasured** (reviewer item, not a ledger failure).

### 4.2 The one hidden-from-the-gate `ours` seam — fixed

`HomComplexConnecting.linearYonedaCupHomology_delta_left` and `…_homComplexδ_right` passed `(by exact hY)` with `hY :
Y ≫ SC.g = …` where `homComplexδ_homologyπ` expects `((homCochainComplexMap SC.g).f (p + q)).hom Y = …`: the `exact`
unfolds `homCochainComplexMap` (verdict `api-lemma`, whose `homCochainComplexMap_f_hom_apply` is the prescribed
interface). The rows are uncaptured, so the gate skipped them and `port-cup-l09-1` never saw it. Fix (commit
`c1b00dbec`): `((homCochainComplexMap_f_hom_apply SC.g (p + q) Y).trans hY)` at both sites. Build green, 0 warnings,
gate PASS; the module then compiles with all five `ours` trace constants irreducible. The two `.types` markers stay:
a copy without either fails (`rw` cannot find `(ModuleCat.Hom.hom (eqToHom ⋯)) ?u` on the `homCochainComplex`
carrier, Mathlib's `linearYonedaObj`).

### 4.3 Markers without an annotation (annotated by this task)

A script over every core `set_option … in` line of the 72 files (55 lines) looked up
`<Module>::<option>=<value>::<decl>`. Missing, and annotated here (`dashboard/annotations.json`, task
`port-slab-05-finalize`):

* `Cup.CochainDescent::…respectTransparency.types=false::cyclesCup` — a marker on a **`def`** (the slab-3 blind spot
  again: seamcheck checks Prop-typed constants only). Load-bearing (copy without it fails at the `rw
  [cochainCup_leibniz]`, carrier of `linearYonedaObj`) → `upstream`. Its body's `change` unfolds `cochainCupMap` /
  `cochainCupBilin` at default (shown by a `local irreducible` compile): invisible to the checker, see §7 item 6.
* `Cup.HomComplexConnecting::…types=false::linearYonedaCupHomology_delta_left`, `…_homComplexδ_right` → `upstream` (§4.2).
* `Cup.DiagonalNegPos::maxRecDepth=4000::termIso_conj_d_negInt_single` → `elab-depth` (§4.1).
* Three captured declared rows whose load-bearing sets hold non-convention Mathlib constants (Part II §20: `upstream`
  needs an annotation; the gate asks only for `ours`): `CochainDescent.tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero`
  (`tateCohomologyFunctor`), `HomologyIndIsoCoinf.indIso_coinflation_corLayer_compat` and
  `.coinflationIndBaseChange_normalForm_mediation` (`groupHomologyIso`, `groupHomology.indIso`, `groupHomologyIsoTor`,
  `Rep.barResolution`).

Left unannotated by design: 8 declared rows with convention-only `L`; `maxHeartbeats` markers on rows without `ours`
(the tree's one `maxHeartbeats` annotation is on a row with `ours` needs); the defs
`TateCorCoinvariants.coindCoinvIso`, `TransportTailNormalForm.transportTailPrefix`/`transportTailNormalForm`
(`maxHeartbeats`, resource bounds measured by their chunks) and `HomologyIndIsoCoinf.coinflationRelabelMap`
(`autoImplicit false`, not a transparency option; §7 item 7). `DeflationLayerPreservation.deflNegCyclesMap`'s def-level
marker was already annotated by its chunk.

## 5. `difficult` definitions

### 5.1 `CFT.ProfiniteCohomology.tateLayerRelabelIso` (task `port-profinitecohomology-l09-1`)

`Rep.mkIso` of a `Representation.Equiv.mk (LinearEquiv.refl …)` with an intertwining proof — a construction, not a
wrapper. The seam sits in the consumer's *hypothesis*: `deflationHomology_compatiblePair_naturality_transport_inv`
(`DeflationHomologyRelabel`, landed) takes `hψ`, an equation of linear maps whose right-hand composite
`Iso.refl (Rep.res (t.trans q)) ≪≫ (resFunctor t).mapIso (fixedRepCompatIso …) ≪≫ χ` is type-correct only at default
(`Rep.res (t.trans q)` vs `(resFunctor t).obj (Rep.res q _)`), so neither `Iso.trans_hom` nor carrier lemmas rewrite
inside it and the instance can only close by `rfl`. Tried: rewriting the `hψ` goal (`Did not find an occurrence of
(Functor.mapIso ?F ?i).symm`); `rw [corLayerBridgeCoeff]; rfl` (removed one of four `ours` needs). Removing it needs
that landed hypothesis restated pointwise — a statement change of a landed module, outside a port task. The record
is complete (tried / outcome / evidence / reason); the reviewer judges whether "intrinsic" is right. It is the only
`difficult` definition a slab-5 declared row cites (`…_corLayer_factor`, annotated `construction`).

## 6. Per-module measurements

`hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate judges); uncaptured rows are in §4.1.
`in main` = already on `main` before this PR (§2). `tags` = `implicit_reducible` occurrences in the file;
`tag verdicts` = slab-5 `tagged` verdicts whose definition lives in the file; `erw` outside comments.

| module | in `main` | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | tags | tag verdicts | `erw` |
|---|:-:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.CofinalH1ZeroResFormation` |  | 164 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.CofinalTrivializingSubsystem` |  | 127 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DeflationNormBridge` |  | 109 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FlexibilityAugLimit` |  | 132 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FlexibleFamilyResidual` |  | 206 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerTateNegOneIso` |  | 160 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneNormKernelLimit` |  | 129 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelativeTNDimShift` |  | 639 | 16 | 9 | 8 | 1 | 0 | 0 | 0 | 0 | 5 | 5 | 0 |
| `CFT.ClassFormations.RelativeTNDimShiftIso` |  | 98 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ResWLayerCofinalNorms` |  | 238 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.RestrictedDeflation` |  | 443 | 13 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedDeflationNeg` |  | 1678 | 38 | 17 | 9 | 8 | 0 | 0 | 0 | 0 | 14 | 12 | 0 |
| `CFT.ClassFormations.SurjectivityColumn` |  | 295 | 9 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakeDeflationKerMap` |  | 349 | 5 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.TateLESConnectingPosGen` |  | 137 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.TateLESExactA''Pos` |  | 107 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateProfiniteZeroIsoQuot` |  | 333 | 7 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ClassFormations.TateProfiniteZeroIsoQuotNaturality` |  | 305 | 12 | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ClassFormations.TransitionNormColumn` | yes | 491 | 16 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 6 | 6 | 0 |
| `CFT.Cup.CochainDescent` | yes | 1219 | 29 | 13 | 5 | 8 | 0 | 3 | 0 | 0 | 2 | 2 | 5 |
| `CFT.Cup.DegreeZeroCModelBridge` | yes | 185 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalChainPlusMinusBoundary` | yes | 341 | 8 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| `CFT.Cup.DiagonalCornerBridge` | yes | 183 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalCornerBridgeRHS1` | yes | 126 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedAW` | yes | 800 | 17 | 7 | 7 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedBridge` | yes | 580 | 10 | 8 | 8 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedCancel` | yes | 332 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedCancelMinusPlus` | yes | 480 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalNegEdgeBridge` | yes | 296 | 4 | 3 | 3 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalNegNeg` | yes | 659 | 19 | 11 | 11 | 0 | 0 | 0 | 3 | 3 | 0 | 0 | 2 |
| `CFT.Cup.DiagonalNegPos` | yes | 1155 | 27 | 19 | 18 | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.Cup.HomComplexConnecting` | yes | 922 | 27 | 21 | 15 | 6 | 0 | 0 | 3 | 3 | 3 | 3 | 0 |
| `CFT.Cup.TateCupCochainDefs` | yes | 116 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateNegChainRepr` | yes | 291 | 6 | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| `CFT.Cup.TateNegTwoChainRepr` | yes | 135 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `CFT.Duality.ConcreteLayerDeflationNonpos` |  | 144 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.ConcreteLayerTransition` |  | 207 | 4 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.DeflationCoeffCochainNegOne` |  | 129 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.DeflationLayerPreservation` |  | 303 | 11 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Duality.DeflationZeroCyclesMap` |  | 497 | 9 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Duality.DualPreValue` |  | 48 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.FreePresentation` |  | 236 | 16 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.PrimeToPTorsion` |  | 356 | 17 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CoeffColimitIso` |  | 181 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResContShiftLayerDelta` |  | 160 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResContShiftLayerSES` |  | 268 | 9 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 7 | 7 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInflationDelta` |  | 404 | 13 | 6 | 6 | 0 | 0 | 0 | 1 | 0 | 2 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInvariantsShortExact` |  | 260 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CorLayerCoinvShortComplex` |  | 164 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.DiscreteFinTrivialize` |  | 97 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.DoubleCosetMatching` |  | 326 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.FiniteLayerCoeffTrace` |  | 406 | 7 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.HMinusTwoAbelianization` |  | 191 | 5 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayer` |  | 179 | 4 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeInfTrans` |  | 228 | 2 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyIndIsoCoinf` |  | 993 | 19 | 11 | 4 | 7 | 0 | 1 | 3 | 3 | 4 | 4 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyHonestSES` |  | 326 | 13 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyMatching` |  | 179 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerBridgeTate` |  | 209 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerPontryaginDualNatural` |  | 295 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerTransport` |  | 131 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.LayerTransportCont` |  | 133 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerTransportRes` |  | 81 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ResSylow` |  | 765 | 15 | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateCorCoinvariants` |  | 240 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateSeamH1ChangeOfGroup` |  | 202 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateSeamNormLift` |  | 146 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TransportTailNormalForm` |  | 208 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TruncHomRelabel` |  | 547 | 14 | 7 | 7 | 0 | 0 | 0 | 1 | 1 | 4 | 4 | 0 |
| `CFT.ProfiniteCup.CompatPosDiscRepr` |  | 232 | 5 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCup.CtsDeltaWholeGroup` |  | 232 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCup.HomLayerFinGenRep` |  | 437 | 20 | 9 | 8 | 1 | 0 | 0 | 0 | 0 | 5 | 5 | 0 |
| **total (72 modules)** | **17** | **24100** | **554** | **274** | **233** | **41** | **0** | **6** | **17** | **12** | **69** | **65** | **12** |

## 7. What the PR reviewer should look at

1. **Reshaped statements (Edison's TopRep ruling, option b).** Over the PR diff `sigdiff` prints **38 statements for
   14 reshaped modules**. This slab's 7 print 24: `ContinuousInflationDelta` 8, `ResSylow` 7,
   `ContinuousInvariantsShortExact` 4, `ClassFormations.CofinalH1ZeroResFormation` 2,
   `ContinuousInfResContShiftLayerDelta` 2, `ContinuousInfResContShiftLayerSES` 1, `LayerTransportCont` 0; none records
   a drop. Three were *added* to `tasks/sources/reshaped_modules.json` by their chunks: `ContinuousInfResContShiftLayer{SES,Delta}`
   (port-source's `IsZero ((continuousCohomology k ↥V 1).obj …)` is a spelling the map row does not match) and
   `LayerTransportCont` (one def typed by the functor-level API). Check each against `CONTCOHOM_TOPREP.md` §2.
2. **The §4.2 Lean change** in `CFT/Cup/HomComplexConnecting.lean` (already on `main`): two arguments, statements
   untouched.
3. **Declarations over 40 lines.** 42 proof bodies exceed 40 code lines (non-blank, non-comment; script over the 72
   files); none exceeds 100 (largest: `DiagonalMixedCancel.mixedTauCancel_split_fixed` 88, extracted from a 113-line
   proof; `HomComplexConnecting.linearYonedaCupHomology_homComplexδ_right` 83, 129 → 83). **13 of the 42 (41–61 code
   lines) have no three-questions comment the script could find**: `DiagonalNegNeg.diagonalφ_neg_seam_interior_AW_match`
   (61), `.negneg_seam_face_frame` (48), `HomologyIndIsoCoinf.coinflationIndBaseChange_normalForm_mediation` (51),
   `.coinflationRelabelNormalFormChainMap_eq_comp` (43), `FreePresentation.resFunctor_shortExact` (49),
   `HomComplexConnecting.tateCupOfDiagonal_delta_right` (48), `ResSylow.coeffChange_injOn_primaryComponent` (47),
   `DiagonalChainPlusMinusBoundary.term2_reindexDiag_boundary_termIso_inv_single` (46),
   `ContinuousInvariantsShortExact.epi_invariantsMidMap_of_contH1_isZero` (45),
   `DegreeZeroCModelBridge.invariantCochainZero_cocyclesIso₀_cocyclesMk` (45),
   `RelativeTNDimShift.finite_tateCohomology_iff_of_finite_third` (45), `.epi_invariantsMidMap_of_h1_isZero` (42),
   `DiagonalMixedAW.negPos_AW_front_ct_split` (41). Not added here (the task changes Lean only where the ledger check
   fails); a candidate for the next slab's cleanup.
4. **`erw` (12 in 5 files)**, each with a site comment or a chunk note: `CochainDescent` 5 (`sweep_erw` verdict,
   `port-cup-l08-1`; two in the `linearYonedaCupHomology_homologyπ_tmul` annotation), `DiagonalChainPlusMinusBoundary`
   2, `DiagonalNegNeg` 2, `TateNegChainRepr` 2, `TateNegTwoChainRepr` 1 (each with the `rw` failure at the site).
5. **Tags and API lemmas in landed modules.** 17 `tagged` verdicts of slab-5 tasks are for definitions in pre-existing
   files: `Foundations.HMinusTwoNaturality` 3 (`charDualInduced`, `abMapLin`, `abMap`), `LayerPontryaginDual` 4,
   `LayerUniversalNorms` 2, `TateLESDefs` 2 (`tateLESMapj`, `LevelCompactSurjHyp`), `UniversalNormLimits` 2
   (`tateNegOneTransition`, `normKerTransition`), `LayerTateZeroIso`, `DiagonalBasis` (`mixedNegIso`),
   `ModifiedHomologyZero` (`normKer`), `RestrictionLimit` (`layerRes`); plus 17 `api-lemma` verdicts in 12 landed
   modules (incl. `ForMathlib/…/ContCohomology/Inflation` `relInvariantsIntertwining(')`, `IndComp` `indComp`,
   `indFunctorCompIso`). The wrapper licence (Part II §8) is the reviewer's call; `LevelCompactSurjHyp` (a predicate)
   and `normKer` deserve a look.
6. **Default unfolding inside `def` bodies is unmeasured.** `CochainDescent.cyclesCup`'s cocycle proof `change`s
   through `cochainCupMap`/`cochainCupBilin` (§4.3). seamcheck checks Prop-typed constants only, so neither gate nor
   ledger sees it; the route out is `cochainCupMap_tmul`. Same blind spot as slab 3's `tateNormSnakeInputHom`.
7. **Odd marker.** `HomologyIndIsoCoinf.coinflationRelabelMap` carries `set_option autoImplicit false in` (the lakefile
   sets only `relaxedAutoImplicit = false`, so this disables single-letter auto-bound implicits for that def; not a
   transparency option, not a seam marker). Harmless; probably a port-source debugging leftover.
8. **Linter suppression on a statement.** `DiagonalNegPos.diagonalφ_negPos_seam_lhs_single` keeps `set_option
   linter.unusedVariables false in` for port-source's unused `hq` (`port-cup-l08-2`'s note argues sigdiff forbids `_hq`);
   Part II §21 prescribes `have _ := h`. The ninth such suppression over slabs 3–5 — Edison's call.
9. **`omit … in` lines**: 161 in 41 of the 72 files (zero-warning rule after the `Fintype.ofFinite` replacement);
   `sigdiff` cannot see them (Part II §21: disclose).
10. **Unmeasured rows**: `ContinuousInflationDelta.contInfForgottenCochainMap_homologyMap` (heartbeat DEFAULT-FAIL, no
    `ours` in the prefix) and `ResSylow`'s private `exists_layer_res_zero_of_continuousInf_eq`, whose strict check hit the heartbeat
    budget (`hb_timeout 1`, 19 s; named by re-running seamcheck on the module and copying its `.rows` file mid-run,
    since the JSON does not record the name).

## 8. Retirement-map entries added by slab-5 chunks

Two, both by `port-duality-l08-1` (commit `b85688f19`), for `CFT/Duality/DeflationCoeffCochainNegOne.lean`:
* `Foundations.infTransEquiv` → `QuotientGroup.quotientQuotientEquivQuotient` — the partially qualified spelling of
  the existing `infTransEquiv` row (TechDebt §C4 alias table; Part I §7 item 9: `(?<![\w.])` never matches after a
  dot). Same term, no statement change.
* `deflCoeffNeg_hom_coe` → `deflCoeffNeg_hom_coe` (identity row) — a homonym collision made inside the port:
  `port-duality-l07-1` extracted the lemma into `DeflationChainMapNeg` under the same name, generalised to `{V U :
  Subgroup G}`; port-source's statement is its instance `V := ↑V` (checked by an `example`). The row tells sigdiff the
  declaration is expected to be absent here. **Reviewer: this is the one row that is not a Mathlib retirement.**

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma / other) | notable |
|---|---|---|
| `port-classformations-l08-1` | 0 / 2 | reshaped `CofinalH1ZeroResFormation` via `layerContAgreementIso`; `mem_` `Iff.rfl` lemmas for `where carrier` subgroups |
| `port-classformations-l08-2` | 9 / 4 | retired-name sed ate a live prefix (`Foundations.tateCohomologyIsoGroupCohomology`) |
| `port-classformations-l08-3` | 6 / 0 | dead BUMP `.types` option; `Eq.trans` ladder → one term after tagging |
| `port-cup-l08-1` (+`-1-1`, `-1-1-1`) | 2 / 9 | 120 unused simp args by script; element-level `eqToHom` transport: 179 → 15, 173 → 19 lines |
| `port-cup-l08-2` | 0 / 0 | primed `_single'` restatement turned two `erw` into `rw`; the `unusedVariables` suppression |
| `port-cup-l09-1` (+`-1-1`) | 4 / 1 | `homComplexFunctor` tag cleared 5 theorems; 177 → 34 lines by bound-arity frame lemmas |
| `port-cup-l09-2` | 0 / 1 | `unfold` → `rw` removed an `ours` seam |
| `port-duality-l08-1` | 1 / 1 | the two map rows (§8) |
| `port-duality-l09-1` | 1 / 5 | `have … := fun _ => rfl` ladders named the missing `_apply` lemmas |
| `port-profinitecohomology-l08-1` | 3 / 2 / 3 restructured | `ContinuousCohomology.zeroIso` naturality proved in ForMathlib |
| `port-profinitecohomology-l08-2` | 11 / 7 | `seamcheck --assume` what-if as evidence; ≈25 min seamcheck on `HomologyIndIsoCoinf` |
| `port-profinitecohomology-l08-3` | 4 / 0 | `maxRecDepth` `rfl` moved into an `_f_apply` lemma |
| `port-profinitecup-l08-1` | 9 / 1 | `inhomogCtsSES` tag freed all three `.types` markers |
| `port-classformations-l09-1` | 16 / 1 | `api-lemma` rewrite removed a whole declared seam; ≈25 min seamcheck runs |
| `port-classformations-l09-2` | 6 / 0 | tag the `Cone` literal, not the iso, for `Iso.trans_inv` |
| `port-profinitecohomology-l09-1` | 7 / 6 / 1 difficult | two modules added to the reshaped list; `.naturality` instead of `ext; rfl` |
| `port-profinitecohomology-l09-2` | 3 / 0 | `DEFAULT-FAIL` row bisected by splitting into scratch theorems |
| `port-profinitecup-l09-1` | 0 / 0 | `forget₂` ↔ `.hom` bridge by `rw`, no `change` |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4301 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings / sigdiff over the 105 PR files, base bc3127497
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 \
        --out .lake/slab-05-seams.json $(cat .lake/slab05-mods72.txt) > .lake/slab05-seamcheck.log 2>&1 </dev/null &  # 24 min
F=$(cat .lake/slab05-files.txt)
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-05-seams-final.json $F   # rules 2-4 OK
PORT_GATE_BASE=bc3127497 python3 scripts/port_gate_check.py seams .lake/slab-05-seams-final.json $F   # rules 2-4 OK
python3 tasks/sources/slab-02-analyse.py .lake/slab-05-seams-final.json   # every needs_ours row, its verdicts, annotations
python3 .lake/slab05-optann.py      # every core `set_option … in` line of the 72 files vs dashboard/annotations.json
python3 .lake/scratch/irr/mk.py <src> <dst> <D1,D2,…> [<decl>]; lake env lean <dst>   # §4.1 probe, ~5 s per module
```

`.lake/` is gitignored; this report is the durable record.
