# Slab 9 report — 59 modules (levels 16–19), PR `port/slab-09`

Task `port-slab-09-finalize`, session 1 (worktree_000248, base `733dd4743`), 2026-10-01 (UTC). Numbers below come from the
commands in §10; `.lake/` is gitignored, so this report is the durable record. **No Lean file changed.** The task title says
61 modules; its generated module list (description step 2) holds **59**, all landed and all measured.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4539 jobs)` |
| gate (no changed Lean files) | `bash scripts/port-gate.sh` | `GATE PASS`; tasks OK (512 files); sorry census: 1 licensed (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options), PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py global-options <190 PR files>` | OK — none added (5 inherited lines in pre-existing files) |
| rule 5 (warnings), PR view | the 190 files' lake `.trace` logs (`log` entries of level `warning`/`error`) | **0** besides the licensed `declaration uses sorry` of `CorLayerCoeffTransport` (exempt); 190 traces read, none missing |
| rule 5 (statements), PR view | `sigdiff port-source <144 new>` + `sigdiff a42a65732 <46 pre-existing>` | OK — preserved; 1 reshaped module prints 8 statements (slab 7's, unchanged); 2 retired-name skips, 2 new `ForMathlib` modules, 3 verbatim-move skips (slab 8's, §7 item 5) |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-09-seams.json <59 files>` | `430 theorems in 59 module(s); hidden ours 0; declared ours 4; mode attempt` → OK |
| rules 2–4, PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py seams …` | same → OK |
| slab-level ledger check | every `ours` row, captured or not, and every core `set_option … in` line of the 59 files | OK (§4); no fix task; one non-blocking follow-up filed (§7 item 1) |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 --out
.lake/slab-09-seams.json <the 59 modules>` — one run, 2026-10-01 23:01–23:09 UTC (**7 min**; the tail was
`FlexibilityNegOneCompatSquare`), `script_errors 0`, `timed_out 0`, `hb_timeout 0`, `unmeasured_modules []`.
`seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=… --repo slab=.`: all failures **ours 4** (the four
declared rows of §4.0), upstream 37, convention 81, unknown 5 (+2 `:= rfl` API lemmas); hidden only: ours 0, upstream 33,
convention 79, unknown 4.

## 2. What is in the slab, and what is not

* **All 59 listed modules landed** (20 chunks `port-{classformations,cup,profinitecohomology,profinitecup}-l16..l19-*`).
  17.9 kloc. `modules_measured` = 59.
* **6 of the 59 are on `main`** (`Cup.{Tate, TateAssocShiftUpA, TateAssocShiftUpB, TateAssocSlotB, TateDualShiftBridge}`,
  `ProfiniteCup.LayerDualColumn`; only `TateDualShiftBridge` was edited since, by `port-tatenakayama-l21-1`). 35 more landed
  early (slab-7/8 windows; 7 of them were listed by slab 8 as later-slab modules); the last **18** landed after the slab-8
  finalize's tip `b067fa2f7` (`ClassFormations.{CoeffFiltrationHomologyCompact, GeneralDegreeHomologyThread,
  NegOneUNKernelLayerDiagram, NormImageChainCycleCompact, TateLESLimitExactInputDelta, TateLESLimitExactInputZero,
  TateProfiniteTopologyLC, UNDegreeZeroFlexibilityQuot, UNSurjectivityColumnResidualEndpoint}`, `ProfiniteCohomology.{
  HomologyCoindTateShDimShift, HomologyDeflationRestrictionLayer, HomologyDoubleCosetDelta, HomologyMackeyBaseEquality,
  HomologyMackeyGeneralEquality, HomologyRestrictionBridge, ShapiroHomologyIsoNegBridge, TateDeflationRestrictionFinite,
  TateShapiroNegBaseDegOne}`), and 2 earlier ones were edited in the window (`TateProfiniteGrpLC`, `WholeLayerHomologyCompact`).
* **The PR diff.** `main` is still at `a42a65732` (slab 6; the slab-7 and slab-8 PRs are not merged), so a PR cut now carries
  slabs 7–9: **190 Lean files** (`git diff a42a65732 HEAD -- CFT`: 144 A, 46 M, +66.9k/−1.4k). All 190 pass rule 1 / rule 5
  above. Since `b067fa2f7` the window adds **50 Lean files** (33 A, 17 M, +25.4k/−0.3k): the 18 slab-9 modules above,
  15 later-slab modules (`ClassFormations.{GeneralDegreeHomologyDescent, GeneralDegreeNormKernelInjective,
  GeneralDegreeUniversalNormCarrier, LayerUniversalNormsCoherence, NormImageInjective, TateLESLimitExactLevelInput,
  TateLESLimitExactZero, TateLESMapContinuityLC, TateLESUNNormQuotZeroTermIso, TateProfiniteGrpMapLC, UNResidualTermCompact,
  UNSnakeTermMapContinuity, UNSurjectivityColumnTermContinuitySurj}`, `Cup.TateExplicit`, and the new upstream-staging
  `ForMathlib/Algebra/Homology/Embedding/Restriction.lean`) and 17 edited pre-existing files: 5 in `Foundations/` (`HomologyDimensionShiftRes`, `Tate`, `TateConnectingReprNeg`,
  `TateConnectingReprNegGeneral`, `TateNegModel`) and `Cup.{Cohomology, TateCupCochainDefs}` by `port-cup-l22-1-1-1` /
  `port-profinitecohomology-l16-1-1`, `TateNakayama.Duality` by `port-slab-10-fix-1`, and 9 `ClassFormations`/`ProfiniteCohomology`
  modules plus `CFT/ForMathlib.lean` by slab-9/10 chunks (`-l18-1-1`, `-l18-1-2`, `-l19-2`, `-l20-1`, `port-profinitecohomology-l17-1`,
  `-l19-1`): tags, `_apply`/`_spec`/bridge API lemmas, `rw` repoints. The later-slab modules' seams belong to their own finalizes.
* Open tasks in the slab's tree: none (all 20 chunk tasks `complete`). The one licensed `sorry` (`CorLayerCoeffTransport`,
  slab 8, `OPERATOR-ACCEPTED`, fill task `sorry-cor-layer-coeff-transport` open) is unchanged; no tracked `proof:` hole.
* **Retirement map: no row added in the window** (`git diff b067fa2f7 HEAD -- tasks/sources/retirement_map.json` is empty).
  **Reshaped modules: none added. Gate/tool commits in the window: none** (`git log b067fa2f7..HEAD -- scripts/ dashboard/tools/
  PORT_STANDARD.md` is empty).
* **Ledger.** 116 verdict files name a slab-9 chunk (or its children): **91 `tagged`, 24 `api-lemma`, 1 `restructured`**
  (`Foundations.shiftDownIter_δ_res`, `port-profinitecohomology-l16-1`), no `difficult`, no `deferred`. Ledger-wide: 1449
  verdicts (1165 tagged, 255 api-lemma, 14 restructured, 15 difficult), **0 `deferred`**. Every `tagged` slab-9 definition
  carries the tag in the tree (text check over the 91 names; `unSurjColumnδFlex'` by an `attribute [implicit_reducible]` line).

## 3. Slab totals (seams), `.lake/slab-09-seams.json`

* 59 modules, 17 865 lines, theorems checked **430**, strict-check failures **129** (30.0 %): declared 11, hidden 118;
  weak-only 15; `DEFAULT-FAIL` 5; `captured: false` **5**.
* `ours` rows: captured hidden **0**, captured declared **4** (all annotated `construction`, all citing a verdict, §4.0);
  **2 uncaptured rows name an `ours` constant (`tateCup`)** in their raw trace, both hidden; all 5 uncaptured rows judged clean
  by irreducible probes (§4.1).
* `checked = 0` in six modules, theorem-free (grepped: 0 `theorem`/`lemma`): `ClassFormations.{NegOneFlexibilityQuot,
  TateLESUNNormQuotZeroLimit, UNDegreeZeroFlexibilityCompare, UNDegreeZeroFlexibilityQuot, UNResidualLayerZeroVanish}`, `Cup.Tate`.
* 118 `implicit_reducible` occurrences in the 59 files; **0 `erw`**; 147 `omit … in` lines; 13 `set_option … in` lines
  (5 `respectTransparency`, 5 `respectTransparency.types`, 2 `maxHeartbeats` (400000, 800000), 1 `linter.defProp`).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (11)

| module | row | marker | cause / needs | verdict |
|---|---|---|---|---|
| `FlexibilityNegOneCompatSquare` | `flexibilityComparison_negOne_layer` | `respectTransparency` | `construction`, `ProfiniteCohomology.coeffMapNormKer` | `api-lemma` (`-l10-1-1`) |
| `FlexibilityNegOneCompatSquare` | `flexibilityComparison_negOne_invLim_apply` | `respectTransparency` + `maxHeartbeats 400000` | `construction`, `FlexibleFamily.negOneQuotProj` | `api-lemma` (`-l15-2`) |
| `FlexibilityNegOneCompatSquare` | `flexibilityComparison_negOne_compatSquare` | `maxHeartbeats 800000` only | Mathlib-only `needs` (NOT-A-PI `Function.Surjective Submodule.Quotient.mk`): convention | — |
| `TateDeflationRestrictionFinite` | `deflation_comp_tateRes_layer_zero` | `respectTransparency` | `construction`, `ProfiniteCohomology.tateLayerRelabelIso` | `difficult` (`-l09-1`), §7 item 1 |
| `TateDeflationRestrictionFinite` | `coeffMapNormKer_relabel_res_coeffNormNormKer_coe` | `respectTransparency` | same | same |
| `UNSurjectivityColumnBoundaryConeZeroLayerTopology` | `flexLayerZero_cochainsIso₀_mem`, `tateCohomologyZeroIso_hom_flexLayerZeroLift` | `.types`, `respectTransparency` | `upstream` (Mathlib `ConnectData`, `shortComplexFunctor'`, …) | — |
| `WholeLayerHomologyCompact` | `wholeTransitionLift_desc`, `wholeLayerLayer_continuous_transition_of_lift`, `wholeInfTransTateTerm_negSucc_single` | `.types` ×3 | `upstream` | — |
| `TateTransitionContinuity` | `interLayerTopology_continuous_deflationNeg` | tactic-level `.types` on one `simp only` | uncaptured, §4.1 | — |

The four `construction` rows are the gate's `declared ours 4`; each annotation names the definition and its verdict, and each
verdict has `tried`/`outcome`/`evidence`/`reason` → compliant. The api-lemma rows say why the existing API lemma does not reach
the closing `exact` (the evaluated carrier is the consumer's statement shape).

### 4.1 Uncaptured rows (5)

Probe (Part II §20; §F34's rule): a scratch copy under `.lake/scratch/irr9/` with `set_option allowUnsafeReducibility true`
and `attribute [local irreducible] <D…>` right after the imports (module-wide; all `D` are imported), followed by a `run_cmd`
printing `getReducibilityStatus` of every `D` (all printed `irreducible`: the attribute bites); `lake env lean
-DmaxSynthPendingDepth=3`, the three compiles in parallel, < 100 s. `D` = the semireducible `CFT/` defs used directly by each
row's proof term and statement (`getUsedConstants` + `getReducibilityStatus`, `.lake/scratch/irr9/list.lean`, ~3 s), per §P7's
lesson, which for the two `tateCup` rows includes the trace constant.

| module | row | `ours` in raw trace | probe set `D` | result |
|---|---|---|---|---|
| `Cup.TateAssocShiftUpA` | `tateCup_shift_mid_up_lhs`, hidden, heartbeat `DEFAULT-FAIL` | `tateCup` (`difficult`, `port-cup-l22-1-1-1`) | `tateCup`, `shiftUpPairingLeft`, `shiftUpPairingRight` | **clean** (whole module, rc 0, no message besides the `run_cmd` lines) |
| `Cup.TateAssocShiftUpA` | `tateCup_shift_left_up_lhs`, hidden, heartbeat | — | (same compile) | **clean** |
| `Cup.TateAssocSlotB` | `tateShiftDownδ_tateCup_delta_left`, hidden | `tateCup` | `tateCup`, `shiftDownPairingLeft`, `shiftDownPairingRight` | **clean** |
| `Cup.TateAssocSlotB` | `tateShiftDownδ_tateCup_delta_right`, hidden | — | (same compile) | **clean** |
| `ClassFormations.TateTransitionContinuity` | `interLayerTopology_continuous_deflationNeg`, declared (tactic-level `.types`), heartbeat | — | `interLevelCompact`, `ProfiniteCohomology.deflation` | **clean** with the marker in place; its comment records the Mathlib cause (`moduleCatLeftHomologyData.H` carrier) |

The four `Cup` rows were listed but not probed by their chunks (`port-cup-l16-1`, `-l18-1`: "not judged by the gate").

### 4.2 Markers without an annotation

`dashboard/generate.py`'s `scan_files` + `occurrence_key` over the 59 files: 13 option occurrences, 4 without an annotation.
9 of the 10 transparency markers are annotated; the tenth is the tactic-level `set_option
backward.isDefEq.respectTransparency.types false in simp only […]` inside `TateTransitionContinuity.interLayerTopology_continuous_deflationNeg`,
which the scanner keys as `…::backward.isDefEq.respectTransparency.types=false::simp` (the tactic, not the theorem): no annotation
can be filed under the theorem's name (§7 item 3). Its trace names no `ours` constant and the probe is clean. The other 3: the two
measured heartbeat bounds of `FlexibilityNegOneCompatSquare` and `set_option linter.defProp false in` on
`Cup.TateAssocShiftUpA.tateCup_shift_left_up_lhs_master` (an inferred-type port-source `def` of a Prop, `port-cup-l16-1`) —
hygiene policy, no annotation.

## 5. `difficult` definitions

None from slab 9. One is cited by a slab-9 declared row: `ProfiniteCohomology.tateLayerRelabelIso` (`port-profinitecohomology-l09-1`):
"`Rep.mkIso` of a `Representation.Equiv.mk (LinearEquiv.refl …)` … a construction, not a transparent wrapper; the seam is
intrinsic to the consumer `deflationHomology_compatiblePair_naturality_transport_inv`" — a judgement about *another* consumer
(§7 item 1). Six `difficult` verdicts entered the ledger in the window, all from the later-slab `port-cup-l22-1-1`/`-1-1-1`
(`Cup.tateCup`, `Cup.tateNegOneClass`, `Cup.shiftUpPairingRight`, `Cup.shiftDownPairingLeft`, `Foundations.negDegSeamPullback`,
`Foundations.negDegSeamLiftCanon`). Their reasons: "not a wrapper (`Classical.choose` / universal-property construction /
element with an in-term proof); named only in NOT-CAPTURED rows of `Cup.TateExplicit`; the irreducible test / what-if tag
shows it is not load-bearing; nothing to fix, recorded because uncaptured rows name it." §4.1's probes confirm three of them
(`tateCup`, `shiftUpPairingRight`, `shiftDownPairingLeft`) are not load-bearing in the slab-9 rows either. They describe
definitions that are **not seams anywhere measured**, which is not what `difficult` ("intrinsic seam only") means (§7 item 2,
TechDebt §F37).

## 6. Per-module measurements

`decl`/`hidden` count failing rows; `uncaptured` rows are in §4.1. `in main` = already on `main` before this PR; `in window` =
added or edited since the slab-8 finalize's tip `b067fa2f7`. `tags` = `implicit_reducible` occurrences in the file; `erw` =
lines outside comments.

| module | in `main` | in window | lines | thms | fail | hidden | declared | uncaptured | uncapt. w/ `ours` | tags | `erw` |
|---|:-:|:-:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.CoeffFiltrationHomologyCompact` |  | yes | 1525 | 73 | 19 | 19 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.DualTorsionFreeSESHom` |  |  | 77 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FlexibilityNegOneCompatSquare` |  |  | 374 | 7 | 5 | 2 | 3 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.GeneralDegreeHomologyThread` |  | yes | 279 | 4 | 2 | 2 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.NegOneFlexibilityQuot` |  |  | 74 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneUNKernelLayerDiagram` |  | yes | 171 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NormImageChainCycleCompact` |  | yes | 195 | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NormImageChainsTermLimit` |  |  | 330 | 4 | 2 | 2 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.NormImageCyclesLimit` |  |  | 322 | 9 | 4 | 4 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.NormImageShortComplexDiagram` |  |  | 241 | 7 | 4 | 4 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.ResidualTrivialTermCompact` |  |  | 322 | 12 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormCycleLiftSurj` |  |  | 470 | 12 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormSESDeltaNaturalityLE` |  |  | 235 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.SurjColumnBoundaryContinuity` |  |  | 206 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESLimitExactInput` |  |  | 367 | 8 | 3 | 3 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.TateLESLimitExactInputDelta` |  | yes | 288 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESLimitExactInputZero` |  | yes | 505 | 15 | 1 | 1 | 0 | 0 | 0 | 10 | 0 |
| `CFT.ClassFormations.TateLESQuotZeroInput` |  |  | 281 | 10 | 2 | 2 | 0 | 0 | 0 | 14 | 0 |
| `CFT.ClassFormations.TateLESQuotZeroLimitIso` |  |  | 294 | 5 | 2 | 2 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.TateLESUNNormQuotZeroInput` |  |  | 573 | 17 | 3 | 3 | 0 | 0 | 0 | 14 | 0 |
| `CFT.ClassFormations.TateLESUNNormQuotZeroLimit` |  |  | 83 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateProfiniteGrpLC` |  | yes | 217 | 3 | 1 | 1 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.TateProfiniteTopologyLC` |  | yes | 334 | 8 | 3 | 3 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.TateTransitionContinuity` |  |  | 274 | 4 | 1 | 0 | 1 | 1 | 0 | 0 | 0 |
| `CFT.ClassFormations.TransportLayerContinuity` |  |  | 137 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibilityCompare` |  |  | 126 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibilityCompareAlg` |  |  | 216 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibilityQuot` |  | yes | 52 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibilitySurjective` |  |  | 123 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNFlexibilityLimitCoeffMap` |  |  | 377 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNResidualFaithfulLayerCompact` |  |  | 249 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNResidualFibreSystem` |  |  | 277 | 9 | 2 | 2 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.UNResidualLayerZeroNormSurj` |  |  | 125 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNResidualLayerZeroVanish` |  |  | 53 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnBoundaryConeZero` |  |  | 159 | 2 | 1 | 1 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnBoundaryConeZeroLayerTopology` |  |  | 443 | 12 | 6 | 4 | 2 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnCofinal` |  |  | 150 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnCofinalZero` |  |  | 86 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnCompositeZero` |  |  | 154 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnFiniteLayerBridge` |  |  | 132 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnResidualEndpoint` |  | yes | 131 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNWholeGroupKernelTateZeroBridge` |  |  | 104 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.WholeLayerHomologyCompact` |  | yes | 1829 | 50 | 26 | 23 | 3 | 0 | 0 | 10 | 0 |
| `CFT.Cup.Tate` | yes |  | 74 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateAssocShiftUpA` | yes |  | 621 | 14 | 4 | 4 | 0 | 2 | 1 | 1 | 0 |
| `CFT.Cup.TateAssocShiftUpB` | yes |  | 996 | 18 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.Cup.TateAssocSlotB` | yes |  | 646 | 13 | 2 | 2 | 0 | 2 | 1 | 0 | 0 |
| `CFT.Cup.TateDualShiftBridge` | yes |  | 199 | 4 | 1 | 1 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.HomologyCoindTateShDimShift` |  | yes | 152 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDeflationRestrictionLayer` |  | yes | 89 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDoubleCosetDelta` |  | yes | 435 | 12 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyBaseEquality` |  | yes | 90 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyGeneralEquality` |  | yes | 179 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionBridge` |  | yes | 128 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ShapiroHomologyIsoNegBridge` |  | yes | 158 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateDeflationRestrictionFinite` |  | yes | 473 | 10 | 7 | 5 | 2 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateShapiroNegBaseDegOne` |  | yes | 85 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCup.LayerDualColumn` | yes |  | 315 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCup.LayerDualColumnDeltaNaturality` |  |  | 265 | 8 | 3 | 3 | 0 | 0 | 0 | 4 | 0 |


## 7. What the PR reviewer should look at

1. **`tateLayerRelabelIso`'s `difficult` verdict is cited for a seam with a named cure.** The two declared rows of
   `ProfiniteCohomology.TateDeflationRestrictionFinite` cite it, but their own annotations say "an elementwise API lemma in
   TateRestrictionLimit would remove it": the lemma exists (`tateLayerRelabelIso_hom_hom_apply`,
   `HomologyMackeyInvariantsSideBaseAssembly.lean:125`, a later module) and `port-profinitecohomology-l19-1`'s lessons say moving
   it would clear both rows. Compliant by the letter (rule 3: a complete verdict is cited), so no blocking fix task; filed as
   the non-blocking follow-up **`port-slab-09-followup-1`** (move the lemma, repoint, delete the two markers and annotations).
2. **Six `difficult` verdicts for non-seams** (§5, all `port-cup-l22-1-1*`, later slab): each says the definition is *not*
   load-bearing. They inflate the ledger's `difficult` count from 9 to 15 and, being global, invite later consumers to "cite and
   move on" past a seam that may be cheap (the slab-8 lesson "a `difficult` verdict is per consumer"). Suggest a ledger
   convention for "named only by uncaptured rows, probed clean" (TechDebt §F37); not changed here (the finalize does not rewrite
   other tasks' verdicts).
3. **A tactic-level marker the annotation key cannot name** (§4.2): `TateTransitionContinuity`, key `…::simp`. Harmless here
   (Mathlib cause, probe clean); a dashboard/scanner gap: a tactic-level `set_option … in` should key on the enclosing
   declaration.
4. **Five `Foundations/` files and `Cup.{Cohomology, TateCupCochainDefs}` edited in the window** by later-slab tasks
   (`port-cup-l22-1-1-1`, `port-profinitecohomology-l16-1-1`; `TateNakayama.Duality` by `port-slab-10-fix-1`: tags, `_apply`/`_spec` API lemmas, `rw`
   repoints). rule 1/5 clean; reviewed with their chunks; the wrapper licence (Part II §8) is the reviewer's call.
5. **sigdiff skips** (PR view): `restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` and `tateZeroTransition_mk` (identity map
   rows, slab 8 report §8), and the two `instFintypeOfFiniteLocal` verbatim-move skips that slab 8 showed to be a false match
   (§F36) — unchanged since; plus the private helper `moduleCatHomologyIso_hom_homologyMap_mkQ` now public in `ForMathlib`.
   Two new `ForMathlib` modules have no source to compare (`Algebra/Homology/Embedding/Restriction.lean`, in this window;
   `RepresentationTheory/Homological/TateCohomology/Topology.lean`, earlier).
6. **Linter suppressions on statements.** 1 `set_option linter.defProp false in` (§4.2). 147 `omit … in` lines (zero-warning
   rule; sigdiff cannot see them, Part II §21: disclose).
7. **Declarations over 40 lines.** 13 bodies exceed 40 code lines (`.lake/plen.py`: non-blank non-comment lines after the first
   `:=`, top-level declarations); **none exceeds 100**; the longest are `WholeLayerHomologyCompact.wholeTransitionLift_desc` (82),
   `…wholeLayerTermTopology_continuous_chain_d` (77), `TateTransitionContinuity.interLayerTopology_continuous_deflationNeg` (77).
   All carry the three-questions comment (above or at the head of the proof) except `Cup.TateAssocSlotB.isTateCupAssoc_shift_mid_down_core_seam`
   (51 lines, on `main` unedited since PR #26; its comment explains the migration but answers none of the three questions) — a
   candidate for the next cleanup.

## 8. Retirement-map entries added in the PR window

None (`git diff b067fa2f7 HEAD -- tasks/sources/retirement_map.json` is empty). The PR as a whole carries slabs 7–8's rows
(slab-7 report §8, slab-8 report §8).

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma / restructured) | notable |
|---|---|---|
| `port-classformations-l16-1` | 12 / 0 / 0 | (lessons harvested by slab 7 or 8) |
| `port-classformations-l16-2` | 14 / 3 / 0 | `UNFlexibleFamily.flexTateZero*` API lemmas |
| `port-classformations-l16-3` | 9 / 0 / 0 | |
| `port-classformations-l16-4` | 0 / 3 / 0 | `normCoker*` API lemmas (harvested by slab 8) |
| `port-classformations-l17-1` | 12 / 1 / 0 | tactic-level marker in `TateTransitionContinuity` (§4.2) |
| `port-classformations-l17-2` | 6 / 5 / 0 | |
| `port-classformations-l17-3` | 0 / 0 / 0 | |
| `port-classformations-l18-1` (+ `-1-1`, `-1-2`) | 22 / 3 / 0 | universe-general lemma + tagged specialisation; restricted-complex lifts |
| `port-classformations-l19-1`, `-l19-2` | 10 / 1 / 0, 3 / 0 / 0 | 6 of 7 port-source flags dead after tagging; four-proof skeleton extracted |
| `port-cup-l16-1` .. `-l19-1` | 0 / 1, 0 / 2, 0 / 2, 0 / 0 | uncaptured `tateCup` rows listed, probed here (§4.1) |
| `port-profinitecohomology-l16-1` (+ `-1-1`) | 0 / 2 / 1 | recursive `shiftDownIter` consumers end in `eqToHom` along `_succ`; marker moved onto one tactic restored a captured row |
| `port-profinitecohomology-l17-1`, `-l18-1` | 0 / 0 / 0 | `:= rfl` bridge between two generalities; `rw [def]` instead of `change` |
| `port-profinitecohomology-l19-1` | 1 / 1 / 0 | declared `tateLayerRelabelIso` rows (§7 item 1) |
| `port-profinitecup-l16-1`, `-l17-1` | 0 / 0 / 0, 4 / 0 / 0 | (lessons harvested by slab 7 or 8) |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4539 jobs)
bash scripts/port-gate.sh                                    # GATE PASS (no changed Lean files)
python3 scripts/sorry_check.py --tracked-json                # []
B=a42a65732                                                  # git merge-base main HEAD
git diff --name-only --diff-filter=A $B HEAD -- CFT > .lake/pr-new.txt   # 144
git diff --name-only --diff-filter=M $B HEAD -- CFT > .lake/pr-mod.txt   # 46
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py global-options $(cat .lake/pr-new.txt .lake/pr-mod.txt)   # rule 1 OK
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff port-source $(cat .lake/pr-new.txt)              # rule 5 OK, 1 reshaped
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff $B $(cat .lake/pr-mod.txt)                       # rule 5 OK
# warnings: read .lake/build/lib/lean/<file>.trace "log" entries of level warning/error   # 1 (licensed sorry) of 190
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 \
        --out .lake/slab-09-seams.json $(cat .lake/slab09-mods.txt) > .lake/slab-09-seamcheck.log 2>&1 &   # 7 min
F=$(tr ' ' '\n' < .lake/slab09-mods.txt | sed 's#\.#/#g; s#$#.lean#')
PORT_GATE_BASE=port/cft python3 scripts/port_gate_check.py seams .lake/slab-09-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=$B       python3 scripts/port_gate_check.py seams .lake/slab-09-seams.json $F   # rules 2-4 OK
python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-09-seams.json --repo slab=.
lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr9/list.lean                       # §4.1 proof-term ours defs, ~3 s
lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr9/{ShiftUpA,SlotB,TTC}.lean       # §4.1 probes, < 100 s in parallel
python3 .lake/plen.py                                                                        # §7 item 7
```
