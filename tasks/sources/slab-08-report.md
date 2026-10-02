# Slab 8 report — 52 modules (levels 14–15), PR `port/slab-08`

Task `port-slab-08-finalize`, session 1 (worktree_000228, base `331602662`), 2026-10-01. Numbers below come from the
commands in §10; `.lake/` is gitignored, so this report is the durable record. **No Lean file changed.** The task title says
50 modules; its generated module list (description step 2) holds **52**, all landed and all measured.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4500 jobs)` |
| gate (no changed Lean files) | `bash scripts/port-gate.sh` | `GATE PASS`; tasks OK (508 files); sorry census: 1 licensed (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options), PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py global-options <141 PR files>` | OK — none added (2 inherited lines in pre-existing files) |
| rule 5 (warnings), PR view | the 141 files' lake `.trace` logs (`log` entries of level `warning`/`error`) | **0** besides the licensed `declaration uses sorry` of `CorLayerCoeffTransport` (exempt: the census saw that `sorry`); 141 traces read, none missing |
| rule 5 (statements), PR view | `sigdiff port-source <105 new>` + `sigdiff a42a65732 <36 pre-existing>` | OK — preserved; 1 reshaped module prints 8 statements (slab 7's, unchanged); one exemption is a false match (§7 item 2) |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-08-seams.json <52 files>` | `375 theorems in 52 module(s); hidden ours 0; declared ours 1; mode attempt` → OK |
| rules 2–4, PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py seams …` | same → OK |
| slab-level ledger check | every `ours` row, captured or not, and every core `set_option … in` line of the 52 files | OK (§4); no fix task |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 --out
.lake/slab-08-seams.json <the 52 modules>` — one run, 2026-10-01 20:59–21:06 UTC (**7 min**), `script_errors 0`,
`timed_out 0`, `hb_timeout 0`, `unmeasured_modules []`. `seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree
slab=… --repo slab=.`: all failures **ours 1** (the declared `interTermTopology_continuous_coeffNormNormKer`), upstream 22,
convention 92, unknown 12 (+4 `:= rfl` API lemmas); hidden only: ours 0, upstream 21, convention 84, unknown 11.

## 2. What is in the slab, and what is not

* **All 52 listed modules landed** (13 chunks `port-{classformations,cup,profinitecohomology}-l14-*`/`-l15-*`). 17.8 kloc.
  `modules_measured` = 52.
* **Only 2 of the 52 are on `main`** (`Cup.TateAssocSlotA`, `Cup.TateAssocShiftRight`, PR #26 or earlier, unedited since).
  40 more landed early, inside the slab-7 PR window, and slab 7 judged them only as "later-slab modules" (rules 1/5); the last
  10 landed after the slab-7 finalize's base `689c2cadc` (`CorLayerCoeffTransport`, `HomologyRestrictionBaseTransferSum`,
  `HomologyRestrictionShapiroChainIdentityDegOne`, `UContCochainLayerColim`, `RestrictedDeflationTateZeroLE`,
  `RestrictedNormSnakeDeltaTransport`, and the four of `port-profinitecohomology-l15-1`). This check is the first slab-level
  seam measurement of 50 of them.
* **The PR diff.** `main` is still at `a42a65732` (slab 6; the slab-7 PR is not merged), so a PR cut now carries slabs 7 and 8:
  **141 Lean files** (`git diff a42a65732 HEAD -- CFT`: 105 A, 36 M, +38.3k/−1.2k). All 141 pass rule 1 / rule 5 above.
  Since the slab-7 finalize's base `689c2cadc` the window adds **26 Lean files**: the 10 slab-8 modules above, 7 later-slab
  modules (`ClassFormations.{FlexibilityNegOneCompatSquare, NormImageCyclesLimit, RestrictedNormSESDeltaNaturalityLE,
  SurjColumnBoundaryContinuity, TateLESQuotZeroLimitIso, TateLESUNNormQuotZeroLimit, TateTransitionContinuity}`) and 9 edited
  pre-existing files; the later-slab modules' seams belong to their own finalizes.
* Open tasks in the slab's tree: none (all 13 chunk tasks `complete`). **One licensed `sorry`** entered with
  `port-profinitecohomology-l14-1`: `CorLayerCoeffTransport.corLayerCoeff_transport_tail_lhs_eq_normalForm`, `sorry --
  OPERATOR-ACCEPTED`, reserved in `scripts/sorry-baseline.json`; its fill task `sorry-cor-layer-coeff-transport` (operator,
  2026-10-01) is `open`. It is not a tracked `proof:` hole, so it does not block this finalize (§7 item 1).
* **Retirement map: 3 rows added in the window** (§8). **Reshaped modules: none added.**
* **Ledger.** 67 verdict files name a slab-8 chunk: **48 `tagged`, 19 `api-lemma`**, no `difficult`, no `deferred`, no
  `restructured`. Ledger-wide: 1359 verdicts (1108 tagged, 229 api-lemma, 13 restructured, 9 difficult), **0 `deferred`**.
  Every `tagged` slab-8 definition carries the tag in the tree (text check over the 48 names: `@[implicit_reducible]` above
  the declaration or an `attribute [implicit_reducible] X` line; the two primed `restrictedNormSnakeQL…Iso'` by the latter).

## 3. Slab totals (seams), `.lake/slab-08-seams.json`

* 52 modules, 17 809 lines, theorems checked **375**, strict-check failures **131** (34.9 %): declared 11, hidden 120;
  weak-only 21; `DEFAULT-FAIL` 10; `captured: false` **12**.
* `ours` rows: captured hidden **0**, captured declared **1** (annotated `construction`, verdict `api-lemma`, §4.0);
  **5 uncaptured rows with `ours` constants in the raw trace** (1 declared, 4 hidden), all judged clean by irreducible probes (§4.1).
* `checked = 0` in two modules, theorem-free (grepped: 0 `theorem`/`lemma`): `ClassFormations.DegreeZeroFlexibilityCompare`,
  `ClassFormations.LayerTateProfiniteGrp` (defs only).
* 28 `implicit_reducible` occurrences in the 52 files; 1 `erw` line (4 rewrites, §7 item 4); 95 `omit … in` lines;
  17 `set_option … in` lines (8 `respectTransparency.types`, 2 `respectTransparency`, 4 `maxHeartbeats`, 3 `linter.defProp`).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (11)

All 11 carry an annotation. 8 are captured with Mathlib-only `needs` and annotated `upstream` by their chunks
(`DeflationLayerNegLift.deflationTateNegLift_cycles`, `DegreeZeroFlexibilityResidualLift` 1, `…ResidualLiftWellDefFibre` 3,
`TateProfiniteZeroDeflationProjBridge` 1, `TransportReindexContinuity` 1, `HomologyRestrictionShapiroChainIdentityDegOne` 1);
one is a `perf` heartbeat bound (`RestrictedNormSnakeDeltaTransport.restrictedNormCokerConjIso_tateZeroCokernelIso'`,
`maxHeartbeats 400000`). The captured `ours` row: `DeflationTermCompactNegOne.interTermTopology_continuous_coeffNormNormKer`,
`construction`, needs `CFT.ClassFormations.interLevelCompact` — verdict `api-lemma` (`port-classformations-l13-1`), and the
annotation records why the API lemma `interLevelCompact_topology` does not match here (its elaborated instance arguments
differ from the statement's) → compliant. The eleventh is the uncaptured `deflationTateNeg_desc` row of §4.1.

### 4.1 Uncaptured rows (12)

Probe (Part II §20; §F34's rule): a scratch copy under `.lake/scratch/irr8/` with `set_option allowUnsafeReducibility true`
after the imports and `attribute [local irreducible] <D…>` (module-wide for imported defs, directly above the theorem's
docstring and its `set_option` lines for module-local ones), followed by a `run_cmd` printing `getReducibilityStatus` of every
`D` (all printed `irreducible`: the attribute bites); `lake env lean -DmaxSynthPendingDepth=3`, 4–15 s per module. For rows
whose trace names nothing of ours, `D` = the semireducible `CFT/` defs used directly by the proof term and statement
(`getUsedConstants` + `getReducibilityStatus`, `.lake/scratch/irr8/list.lean`, ~3 s), per §P7's lesson.

| module | row | `ours` in raw trace (verdict) | probe set `D` | result |
|---|---|---|---|---|
| `DeflationLayerNegLift` | `deflationTateNeg_desc`, declared (`.types`), annotated `construction`, heartbeat `DEFAULT-FAIL` | `deflationHomology` (`api-lemma`), annotation adds `coinflationHomology` (`tagged`) | both, above the lemma | **clean** with the marker in place; without the marker it fails at the same `rw [h1, h2, h3, ← ModuleCat.comp_apply, …]` with and without the attribute → the marker is load-bearing for a Mathlib reason, the two defs are not: annotation over-states its cause (§7 item 3) |
| `RestrictedNormSnakeDeflationKerMap` | `restrictedNormKerConjIso_kernelBridgeNegOne'_coinvBridge`, hidden, heartbeat | `compatibleNormKerMap`, `tateCohomologyNegOneIsoKerNorm`, `restrictedH0CoeffNormNormKer_changeOfGroupIso`, `normKerIsoEquiv`, `coinvariantsResEquiv`, `normKerResEquiv`, `coinvariantsIsoEquiv` | all 7, module-wide | **clean** (whole module, rc 0) — the chunk (`-l15-5`) had listed the row but not probed it |
| `RestrictedNormSnakeDeltaTransport` | `restrictedNormKerBridge_a'_conj`, `restrictedNormCokerBridge_a'_conj`, hidden | `kernelBridgeNegOne`/`tateZeroCokernelIso`, `SUdown`, `restrictedH0CoeffNormNorm{Ker,Coker}_changeOfGroupIso`, `restrictedNorm{Ker,Coker}ConjIso` | probed by the chunk (`port-classformations-l16-4`, all seven module-wide, bite checked by MetaM `isDefEq`) | **clean** (recorded in the annotation of `restrictedNormSESδ_bridgeTransport'`); not re-run |
| `Cup.TateAssocShiftRight` | `isTateCupAssoc_shift_right_up_rhs`, hidden, heartbeat | `tateCup` | `tateCup`, `shiftDownPairingRight`, `IsTateCupAssoc`, module-wide | **clean** (also judged by `port-cup-l15-1`) |
| `Cup.TateAssocShiftRight` | `tateCup_shift_right_down_lhs`, `_rhs` (heartbeat), private `shiftRightDownδ_tateCup_delta_right` (ARG) | — | proof-term defs `tateCup`, `shiftDownPairingRight`, `IsTateCupAssoc` (same compile) | **clean** |
| `Cup.TateAssocShiftRight` | `evalPairing_hom_tmul` (ARG `Eq.refl` on `ihom.ev`), `tateCup_delta_both_eval_accum_sign` (ARG `mul_zero`/`Finset.range 0`) | — | proof terms use no semireducible def of ours | no `ours` seam |
| `RestrictedNormSnakeDeflation'` | `restrictedNormSnakeCokerLeg_subrepU'`, hidden, heartbeat (the primed twin of slab 7's row) | — | proof-term defs `restrictedNormCokerBridge_a'`, `restrictedNormCokerLegTransport'`, above the theorem | **clean** |
| `ProfiniteCohomology.CorLayerCoeffTransport` | `corLayerCoeff_transport_tail_rhs_eq_normalForm`, hidden, heartbeat, annotated `upstream` | — | proof term uses no semireducible def of ours | no `ours` seam |

### 4.2 Markers without an annotation

`dashboard/generate.py`'s `scan_files` + `occurrence_key` over the 52 files: 17 option lines, 5 without an annotation key.
All 10 transparency markers are annotated. The 5: 3 `linter.defProp false in` (`RestrictedNormSnakeDeflation'.restrictedNormSnakeQ_e_{cok,ker}'`,
`UNSurjectivityColumnTransitionSquare.unSurjColumnShortExactVQ`: proof-valued port-source `def`s; `sigdiff` compares the keyword)
and 2 `maxHeartbeats 400000` resource bounds measured by their chunks (`RestrictedNormSnakeDeflation'.restrictedNormSnakeδ_naturality_QLegTransport'`;
`RestrictedNormSnakeDeflationKerMap.restrictedNormKerConjIso_kernelBridgeNegOne'`, the `reassoc_of% hcollapse` rewrite times out at
200000, `-l15-5`): no annotation (hygiene policy).

## 5. `difficult` definitions

None from slab 8, no slab-8 declared row cites one, and no `difficult` or `deferred` verdict entered the ledger in this window
(`git diff 689c2cadc HEAD -- dashboard/definitions/`: 26 files, 19 `tagged` + 7 `api-lemma` of `port-classformations-l17-1`, `-l16-4`,
`port-profinitecohomology-l14-1`, `-l15-1`). The ledger's 9 `difficult` verdicts are judged by earlier finalizes
(`corNorm`/`resInv` of `port-cup-l22-1` by theirs).

## 6. Per-module measurements

`decl`/`hidden` count failing rows; `uncaptured` rows are in §4.1. `in main` = already on `main` before this PR. `tags` =
`implicit_reducible` occurrences in the file; `erw` = lines outside comments.

| module | in `main` | lines | thms | fail | hidden | declared | uncaptured | uncapt. w/ `ours` | tags | `erw` |
|---|:-:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.DeflationLayerNegLift` |  | 322 | 4 | 4 | 2 | 2 | 1 | 1 | 1 | 0 |
| `CFT.ClassFormations.DeflationLayerNegOne` |  | 536 | 10 | 5 | 5 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.DeflationTermCompactNeg` |  | 290 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DeflationTermCompactNegOne` |  | 168 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityCompare` |  | 102 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityResidualLift` |  | 484 | 12 | 4 | 3 | 1 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityResidualLiftFibre` |  | 261 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityResidualLiftWellDefFibre` |  | 482 | 12 | 5 | 2 | 3 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilitySurjective` |  | 121 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerTateProfiniteGrp` |  | 79 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerUniversalNormsSurj` |  | 77 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneFlexibilityCompare` |  | 355 | 12 | 2 | 2 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.NegOneQuotFibreSystem` |  | 350 | 13 | 2 | 2 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.NormImageHomologyFibreSystem` |  | 199 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NormImageTowerLimit` |  | 204 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.NormImageTransitionContinuity` |  | 191 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NormImageTrivialTermCompact` |  | 609 | 26 | 10 | 10 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ResidualFamilyClosed` |  | 76 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedDeflationTateZeroLE` |  | 657 | 11 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormSnakeDeflation'` |  | 1058 | 19 | 6 | 6 | 0 | 1 | 0 | 2 | 0 |
| `CFT.ClassFormations.RestrictedNormSnakeDeflationKerMap` |  | 415 | 9 | 3 | 3 | 0 | 1 | 1 | 0 | 0 |
| `CFT.ClassFormations.RestrictedNormSnakeDeltaTransport` |  | 308 | 7 | 3 | 2 | 1 | 2 | 2 | 0 | 0 |
| `CFT.ClassFormations.RestrictedTatePresReconcile` |  | 117 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateCoeffMapContinuity` |  | 100 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateDeltaLayerContinuity` |  | 321 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESLimitExactNormSideExactFibre` |  | 141 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESUNNormQuotIntersection` |  | 98 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateProfiniteNegOneIsoQuot` |  | 202 | 5 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.TateProfiniteZeroDeflationProjBridge` |  | 223 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateSgTermContinuitySurj` |  | 139 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TransportReindexContinuity` |  | 340 | 10 | 9 | 8 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TransportTermContinuity` |  | 349 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibility` |  | 376 | 13 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UNDegreeZeroFlexibilityLimit` |  | 206 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNExactNegOneFibreSystem` |  | 288 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNMapSurjective` |  | 282 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNRelNegOneFibreNonempty` |  | 135 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNResidualFixedClosed` |  | 164 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNResidualInvariantsCompact` |  | 162 | 7 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnBoundaryCone` |  | 170 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnTransitionSquare` |  | 1220 | 18 | 5 | 5 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.UNWholeGroupKernelSES` |  | 467 | 14 | 5 | 5 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateAssocShiftRight` | yes | 1707 | 32 | 9 | 9 | 0 | 6 | 1 | 2 | 0 |
| `CFT.Cup.TateAssocSlotA` | yes | 1283 | 36 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CorLayerCoeffTransport` |  | 311 | 4 | 3 | 3 | 0 | 1 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDoubleCoset` |  | 536 | 13 | 6 | 6 | 0 | 0 | 0 | 0 | 1 |
| `CFT.ProfiniteCohomology.HomologyMackeyInvariantsSideBaseAssembly` |  | 217 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionBaseTransferSum` |  | 102 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroChainIdentityDegOne` |  | 201 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroDegOneKernel` |  | 103 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.UContCochainLayerColim` |  | 334 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.WhiskerEvalColim` |  | 171 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |

## 7. What the PR reviewer should look at

1. **The licensed `sorry` in `ProfiniteCohomology.CorLayerCoeffTransport`** (`corLayerCoeff_transport_tail_lhs_eq_normalForm`,
   line ~271, `sorry -- OPERATOR-ACCEPTED`): the hole the operator accepted at the 2026-07-20 decision gate, reserved in
   `scripts/sorry-baseline.json`, arrived with `port-profinitecohomology-l14-1` (commit `27ec47a57`). Its fill task
   `sorry-cor-layer-coeff-transport` is open (two-session budget, memo fallback). The build's only warning is its `declaration
   uses sorry`. The census reports "1 licensed (baseline 2)": the other reserved entry is `ProfiniteCup.ResCupCompat`
   (slab 17, not yet ported).
2. **A false verbatim-move exemption in `sigdiff`.** `port-profinitecohomology-l15-1` made the public local instance
   `instFintypeOfFiniteLocal` `private` in `ProfiniteCohomology.{HomologyRestrictionShapiroDesc, TateShapiroNegDesc}` (the fix of
   slab 7's §7 item 11 clash). `sigdiff a42a65732` excuses both as "moved verbatim, same signature, to CFT/Foundations/Tate.lean":
   `verbatim_home` matches the *declared* name text, and `Foundations/Tate.lean` declares a homonym in another namespace
   (`CFT.Foundations.instFintypeOfFiniteLocal`). The change itself is harmless (a local instance made private), but the
   exemption would equally excuse a real signature change of any declaration with a public homonym elsewhere. Read every
   `skipping …` line of `sigdiff` (§F36). Still public: `Foundations.Tate`, `ProfiniteCohomology.{Deflation,
   TateShapiroNegDeltaRHS, TateNormSnakeMorphism}` — the last three share the namespace `CFT.ProfiniteCohomology`, so the first
   module importing two of them breaks.
3. **Annotation over-states its cause**: `DeflationLayerNegLift::backward.isDefEq.respectTransparency.types=false::deflationTateNeg_desc`
   (`construction`, needs `deflationHomology`, `coinflationHomology`) — the irreducible probe compiles (§4.1), and without the
   marker the lemma fails at the same `rw` with or without the attribute, so the marker is needed for a Mathlib-side keyed match
   (`← ModuleCat.comp_apply` across `tateNegIsoHomology_inv_mkQ`). Left as filed (the finalize changes Lean and annotations only
   where the ledger check fails); the reviewer may downgrade it to `upstream`. Third instance of the pattern (slab 6 report §7
   item 3, slab 7 §7 item 3).
4. **`erw` (1 line, 4 rewrites)**: `HomologyDoubleCoset.dcTermHomology_zero_H0Iso`,
   `erw [hom_eqToHom_res_apply, conjCoeffHomology_hom_apply, hom_eqToHom_res_apply, map_sum]`, with its `rw` failure at the site
   ("did not find an occurrence of the pattern (Hom.hom (eqToHom ?h)) ?x": the pattern matches only after the nested `Rep.res`
   unfolds).
5. **Tags in landed modules.** The 48 `tagged` slab-8 verdicts include definitions in modules that existed before their chunk
   (e.g. `-l14-4`'s 11, `-l15-1`'s 7, `port-profinitecohomology-l14-1`'s 7); they were reviewed with their chunks, and the
   tagged modules are among the PR diff's 141 files. The wrapper licence (Part II §8) is the reviewer's call.
6. **Three map rows added in the window** (§8), two of them identity rows for homonyms an earlier port had already
   extracted. Check each against its `techdebt` text.
7. **Linter suppressions on statements.** 3 `set_option linter.defProp false in` (proof-valued port-source `def`s, §4.2).
   Edison's call, as for slabs 3–7. 95 `omit … in` lines (zero-warning rule; `sigdiff` cannot see them, Part II §21: disclose).
8. **Declarations over 40 lines.** 23 bodies exceed 40 code lines (`.lake/plen.py`, non-blank non-comment after `:=`). **One
   exceeds 100**: `TateDeltaLayerContinuity.scLayer_continuous_tateδ` (125), whose three-questions comment records the
   extraction already done (`snake_d_mem_range_f`, `snake_lift_d_eq_zero`) and why the rest stays (≈15 local topology
   arguments would have to be re-threaded per lemma). The others are 41–89 lines and carry the comment, except four `def`
   bodies (structure/functor literals): `UNSurjectivityColumnTransitionSquare.unSurjColumnCompatibleRestrictedSES` (78),
   `DegreeZeroFlexibilityResidualLiftWellDefFibre.normWitnessFibreFunctor` (47), `UNWholeGroupKernelSES.subLevelCompact` and
   `.subLevelCompact_weakImage` (45 each). A candidate for the next cleanup.

## 8. Retirement-map entries added in the PR window

`git diff 689c2cadc HEAD -- tasks/sources/retirement_map.json` (slab 7's report listed the one row before its base):

* `restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` → itself (`port-classformations-l16-4`, **slab-8 module**
  `RestrictedDeflationTateZeroLE`): identity row; an earlier port (`-l10-1-1`) extracted the identical lemma into
  `RestrictedDeflationTransition` under port-source's name; the texts differ only in a proof argument (same term by proof
  irrelevance), so sigdiff's byte-identical move exemption does not fire.
* `tateZeroTransition_mk` → itself (`port-classformations-l17-1`, later slab, `TateLESQuotZeroLimitIso`): identity row; an
  earlier API lemma (`UniversalNormLimits`, commit `a34f09646`) owns the name; port-source's copy differs only in an
  implicit/explicit binder of `B`, and has no consumer.
* `shiftDown.{u, u, u}` → `shiftDown` (`port-cup-l22-1-1`, later slab): the universe pin only (§C15 removed the spare universe).

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma) | notable |
|---|---|---|
| `port-classformations-l14-1` | 6 / 2 | `quotOfQuotONS` tagged; `interTermTopology_continuous_coeffNormNormKer` declared (`interLevelCompact` API lemma does not match) |
| `port-classformations-l14-2` | 6 / 0 | (lessons harvested by slab 7) |
| `port-classformations-l14-3` | 2 / 5 | (lessons harvested by slab 7) |
| `port-classformations-l14-4` | 11 / 1 | tag family in landed UN/FlexibleFamily modules |
| `port-classformations-l15-1` | 7 / 0 | `deflationTateNeg_desc` declared `construction` (over-stated, §7 item 3) |
| `port-classformations-l15-2` | 5 / 7 | `-DmaxSynthPendingDepth=3` for scratch compiles |
| `port-classformations-l15-3` | 1 / 1 | |
| `port-classformations-l15-4`, `-l15-5` | 0 / 0 | `-l15-5`: `coinvBridge` uncaptured, listed, probed here (§4.1) |
| `port-cup-l14-1`, `port-cup-l15-1` | 1 / 0, 2 / 0 | `TateAssocShiftRight` 113 → 95-line max proof; uncaptured rows probed (lessons harvested by slab 6) |
| `port-profinitecohomology-l14-1` | 7 / 0 | brought the licensed `CorLayerCoeffTransport` sorry; 4 of 6 port-source markers dead |
| `port-profinitecohomology-l15-1` | 0 / 3 | privatised two clashing local instances; `conjCoeffHomology`/`dcRep` API lemmas |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4500 jobs)
bash scripts/port-gate.sh                                    # GATE PASS (no changed Lean files)
python3 scripts/sorry_check.py --tracked-json                # []
B=a42a65732                                                  # git merge-base main HEAD
git diff --name-only --diff-filter=A $B HEAD -- CFT > .lake/pr-new.txt   # 105
git diff --name-only --diff-filter=M $B HEAD -- CFT > .lake/pr-mod.txt   # 36
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py global-options $(cat .lake/pr-new.txt .lake/pr-mod.txt)   # rule 1 OK
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff port-source $(cat .lake/pr-new.txt)              # rule 5 OK, 1 reshaped
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff $B $(cat .lake/pr-mod.txt)                       # rule 5 OK
# warnings: read .lake/build/lib/lean/<file>.trace "log" entries of level warning/error   # 1 (licensed sorry) of 141
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 \
        --out .lake/slab-08-seams.json $(cat .lake/slab08-mods.txt) > .lake/slab-08-seamcheck.log 2>&1 &   # 7 min
F=$(tr ' ' '\n' < .lake/slab08-mods.txt | sed 's#\.#/#g; s#$#.lean#')
PORT_GATE_BASE=port/cft python3 scripts/port_gate_check.py seams .lake/slab-08-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=$B       python3 scripts/port_gate_check.py seams .lake/slab-08-seams.json $F   # rules 2-4 OK
python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-08-seams.json --repo slab=.
lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr8/list.lean                 # §4.1 proof-term ours defs, ~3 s
lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr8/{KerMap,DeflP,ShiftRight,NegLift,NegLift2}.lean   # §4.1 probes, 4-15 s each
python3 .lake/plen.py                                                                  # §7 item 8
```

## Correction (operator, 2026-10-02)

§4.1 records the two uncaptured rows of `ClassFormations.RestrictedNormSnakeDeltaTransport` (`restrictedNormKerBridge_a'_conj`,
`restrictedNormCokerBridge_a'_conj`) as **clean**, on the chunk's module-wide `attribute [local irreducible]` compile ("not re-run").
They were hidden `ours` seams: the stored-term probe run before PR #27 merged (the checker's `.implicit` re-typecheck of the stored
proof terms with every `CFT.*` constant of the recorded default set blocked, at 4M and 40M heartbeats) failed both with an
application-type mismatch and passed with `restrictedInvCoeffNormRow'` allowed; a leave-one-out over the five `CFT.*` constants named
that definition alone. Fixed by `port-slab-08-fix-1` (proof-only: `rw` with the `rfl` leg lemma instead of `simp only`; verdict
`api-lemma`), on `port/cft` at `f4a67282e` and on `main` with PR #27. The slab-level numbers above are otherwise unchanged; the
module-wide irreducible compile is no longer accepted as the verdict on an uncaptured row (TechDebt.md Part II §20, §P8).
