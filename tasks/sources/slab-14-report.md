# Slab 14 report — 32 modules (levels 33–35)

Task `port-slab-14-finalize` (worktree_000401, base `e7f9d719c`), 2026-10-05. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **No Lean file changed.** The finalize adds the probes of §4, the tool/gate
follow-up `port-slab-14-finalize-1` and the probe follow-up `port-slab-14-followup-1` (§4, both non-blocking), the harvest (§7) and this report.
The task's generated list holds 53 modules; **32 are present** (the title's "33" predates the re-levelling); the other 21
(`ClassFormations.{FiniteNakayamaTatePontryagin*, LayerHomTN*, CofinalLayerHomTN*, NakayamaTateNonposResidual*, HomStationaryLeg,
DualFreeBiproductIso, CofinalH1ZeroDualHomFormation, GenuineCSlotCollapse, HomLayerReductionEquivNat, InflationForwardMorphismNTNat}`)
were re-levelled by the operator (`import CFT.<Part>` aggregators; the moves are in the chunks' notes); `port-classformations-l35-1`,
`-l35-3` ended empty.

**PR base.** `main` is at `0809f3009` (PR #33, slab 13, merged) = `git merge-base main HEAD`. 12 of the 32 modules are already on
`main` (landed early, measured as slab 13's PR-window extras), **19 are new**, 1 modified (`TateLESExactA'Limit`, the
`port-slab-13-followup-1` restructure). The PR diff (`git diff 0809f3009 HEAD -- CFT/`) is **127 Lean files (70 A, 57 M,
+32.2k/−1.2k)**: the 20 new/modified slab modules plus **107 other files** (§2) — later-slab modules that landed early (51 new) and
the idle-slot debt tasks of §F40 (Foundations, ProfiniteCohomology, Cup, TateNakayama: 56 modified). Every check below was run
against `port/cft` and `0809f3009`; the PR-relevant base is `0809f3009` (against `port/cft` every file is "inherited").

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4780 jobs)`; the only warning is the licensed `ResCupCompat` sorry |
| gate | `bash scripts/port-gate.sh` (`.lake/gate1.log`) | `GATE PASS (no changed Lean files)`; `SORRY GATE PASS: 1 licensed sorries (baseline 1), 0 tracked` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-14-seams.json <32 files>` | both bases: `260 theorems in 32 module(s); hidden ours 0; declared ours 8; mode attempt; hb-recheck OK 16, FAIL 3; uncaptured ours-blocked OK 5, HB-TIMEOUT 6` → `rules 2-4 OK`; the 6 undecided rows are probed in §4 |
| rules 2–4, PR-window extras | same over `.lake/pr-extra-seams.json` (107 files, run in the orchestrator's `--upstream superset-ours` mode) | `1945 theorems in 107 module(s); declared ours 22; hb-recheck FAIL 1; uncaptured ours-blocked OK 27, FAIL 5, HB-TIMEOUT 10`; base `0809f3009`: **hidden ours 2** (rule 2 FAIL); base `port/cft`: rule 3 FAIL on 1 row. All three are `superset-ours` over-reports: the `min` re-run of the three modules (`.lake/pr-min3-seams.json`) gives `23 theorems in 3 module(s); hidden ours 0; declared ours 1` → `rules 2-4 OK` (§3) |
| statements | `PORT_GATE_BASE=0809f3009 python3 scripts/port_gate_check.py sigdiff port-source <70 added>`; `sigdiff 0809f3009 <57 modified>` | `rule 5 OK` in 70 and 57 files; 5 reshaped modules print 17 statements for the reviewer (§2) |
| slab-level ledger check | every declared row naming an `ours` constant in the 139 measured files against `dashboard/definitions/` and `annotations.json` (`.lake/fin/analyse.py`) | OK — every such row is annotated and every definition has a non-hollow verdict, except the over-reported `snakeTargetπ₂Iso` (§3) and two unannotated declared rows whose `min` row is Mathlib-only or uncaptured (§3) |

## 2. What is in the slab

* **32 modules landed**, 11.9 kloc, by 12 non-empty chunk tasks (`port-{classformations,profinitecohomology,profinitecup}-l33..l35-*`,
  plus `port-profinitecohomology-l34-1-1`). New against `main`: `ProfiniteCohomology.{ContinuousInfResErrorLayerColim, ContinuousInfResRecSES,
  ContinuousInfResRecSESGeneric, ContinuousInfResShiftLayerLeft, ContinuousInfResUSideColimitConj, ContinuousInfResUSideColimitConjIntrinsic,
  ContinuousInfResUSideConjDelta, SeamPSylowForward, SeamStabBridge, SeamStabBridgeDelta, SylowVanish, TateSeamH1System, TateSeamH1TargetBridge}`,
  `ProfiniteCup.{CompatDeltaBothPosDiscSeamZeroRepr, CompatDeltaBothPosDiscSeamZeroReprAt, CompatDeltaBothPosDiscStage2NegFactorNegOne,
  CompatDeltaBothPosDiscStage2PassNegOne, CompatPosLayerModelBridge, CompatPosLayerModelBridgeComparison}`.
* **PR-window extras** (107 files, measured too, TechDebt §P9 rule (b)): 51 added by later-slab chunks that landed early
  (`port-classformations-l36-1` … `-l47-1`: the `TateLESBoundary*`/`TateLESBoundaryZeroSnake*` family, 30 modules; `port-profinitecup-l36-1` …
  `-l48-1-1`: `Compat`, `CompatDeltaBothPosDisc*`, `CompatDeltaFstLC*`, `ResCupCompat`, …, 21 modules) and 56 modified — 30 debt tasks
  (`port-debt-*`, §F40) plus tags/API lemmas from the chunks. Debt reduction in the 57 modified files: `set_option … in` lines 273 → 207,
  `erw` lines 150 → 87 (`git show 0809f3009:<f> | grep -c`). 259 `@[implicit_reducible]` lines added in the window, 2 removed.
* **Retirement map: 1 row added** (`unSnakeTargetInvLimIso_inv_π` → `unSnakeTargetInvLimIso_inv_π_apply`, `port-classformations-l46-1`: a
  homonym created inside the port by an earlier API-lemma commit; the row's `techdebt` field gives the reasoning — reviewer item).
  **Reshaped modules: 4 entries added** (`ContinuousInfResErrorLayerColim`, `ContinuousInfResUSideConjDelta`, `SylowVanish`,
  `CompatPosLayerModelBridgeComparison`); sigdiff prints 17 reshaped statements in 5 modules (`ErrorLayerColim` 3, `USideColimitConjIntrinsic` 8,
  `USideConjDelta` 4, `SylowVanish` 1, `CompatPosLayerModelBridgeComparison` 1), each against `CONTCOHOM_TOPREP.md` §2.
* **Ledger.** 76 verdict files name a slab-14 chunk: **73 `tagged`, 3 `api-lemma`** (8 of them, `port-classformations-l33-2`/`-l34-3`, were
  already counted by slab 13 as window extras). The window's other tasks add 71 tagged, 54 api-lemma, 2 restructured and **5 `difficult`**
  (§3). Ledger-wide: 1983 verdicts (1558 tagged, 377 api-lemma, 23 restructured, 25 difficult, 0 deferred).
* **Gate/tool commits in the window** (`git log cd0b6e8b1..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): `eaa7a2b67`
  (`port-slab-13-finalize-1`: the ours-blocked check also on uncaptured heartbeat-`DEFAULT-FAIL` rows), `497dc4d75`/`805db71c6`
  (`-1-1`: deferred check-only Lean processes, TateLES 2980 → 1541 s), `b7685e419`/`52583283e` (`--upstream superset-ours`, the
  `--cache none` gate default), `20b3a39d2` (checker `maxRecDepth` 2048).

## 3. Declared rows and their verdicts (rule 3)

* **Slab, declared rows naming `ours` constants** (9; the gate's `declared ours 8` counts the captured ones): all annotated
  `construction`, every definition with a verdict — `ErrorLayerColim.errorLayerModuleIsoObj_naturality` (`finiteGroupCohomologyIso` →
  api-lemma, uncaptured), `ShiftLayerLeft.layerInfResShiftLeftInflMap_{refl,comp}` (`layerInfResShiftCoeffIncl` → api-lemma),
  `USideColimitConjIntrinsic.uSideLayerQuotConj_ordinary_square` (`layerGroupEquiv` → api-lemma), `…uSideConj_rho_mem_relInvariants`
  (`ContRepresentation.relInvariants` → api-lemma), `SeamPSylowForward.tateProfiniteδSeam_pSylow_ker_le_range_of_{finiteSylow,pDivisible}`,
  `SeamStabBridge.tateProfiniteZeroPSylow_stab_bridge_{factor12,map_naturality}` (`tateProfinite` → api-lemma). The other 18 declared slab
  rows have Mathlib-only `needs` (annotated `upstream` by their chunks).
* **Extras, declared rows naming `ours` constants** (42): annotated `construction`, verdicts present; the `difficult` ones cited are
  `Cup.tateCup` (×11, `Exists.choose`, reviewed in slab 12) and `ProfiniteCohomology.tateLayerRelabelIso` (×4, reviewed in slab 9). Three
  exceptions, all artefacts of the `superset-ours` run: `TateProfiniteZeroSnakeTargetProjection.snakeTargetInducedMap_layerQuotMap_mk` names
  `snakeTargetπ₂Iso` (no verdict) — in `min` mode its `needs_ours` holds only `coeffInvariantsMapG` (api-lemma), rules 2–4 OK;
  `Compat.profiniteCup_compat_delta_fst_fg_perU_fine` (declared, captured, no annotation, superset `needs_ours` `tateProfinite`) — the `min`
  probe (`scripts/seamprobe.py`, full row via `lake env lean`) gives `needs_ours []`, a Mathlib-only `ARG TateCohomology.δ …` row, so the gate
  asks for nothing (reviewer: an `upstream` annotation would be tidy); `ResCupCompat.profiniteLayerCup_layerRes_compat_id` (uncaptured; the
  licensed-sorry theorem) — skipped by the gate.
* **The two hidden rows against `0809f3009`** (`TateLESBoundaryZeroSnakeFactoredLimitContinuity.unSnakeδFactoredLimit_leg1_continuous`,
  `TateLESCompositeZero.tateProfiniteMap_comp_limMap_unSnakeδFactored_zero`, naming `layerNormTransition`, `restrictedDeflationTransition`, …):
  superset rows; `min` re-run: hidden ours 0 (`unSnakeδFactoredLimit_leg1_continuous` uncaptured, ours-blocked OK). Not seams. They show
  §F42: the orchestrator's mode over-reports on these modules, so the *next* contribution that touches them will need the same `min` evidence
  or a verdict file for a non-load-bearing definition (follow-up `port-slab-14-finalize-1`, item 2).
* **`difficult` verdicts added in the window** (5), all with tried/outcome/evidence: `ProfiniteCohomology.{transportTailCoeffLSigma,
  indEquivResLinearEquiv}` (`port-debt-…corlayercoefftransportdelta-1-1`: *not load-bearing* — written only because the `superset-ours` row named
  them; §F42), `Foundations.standardCochain` (`port-debt-foundations-standardresolution-1`: an `up ℕ` functor on a `(down ℕ).symm` complex,
  Mathlib's shapes; the restructure is multi-module), `ClassFormations.{unSnakeScNegOneMor, unSnakeCycleLift}` (`port-classformations-l41-3`:
  the residual is Mathlib's `isoSc'`/`ConnectData`). `ClassFormations.layerNormTransition` moved `difficult` → `restructured`
  (`port-slab-13-followup-1`).

## 4. Uncaptured rows

**16 uncaptured rows in the slab, 98 in the extras.** The in-run ours-blocked check (1M units) judged the slab's 5 selected rows plus 6
undecided (`HB-TIMEOUT`, 650–1100 s each); in the extras 27 OK, 5 FAIL, 10 HB-TIMEOUT. The 5 extras FAILs
(`InflationRestriction.resTgComplex_exact`, `InflationRestrictionGroupChange.{invSESbChangeτ₂_comp_resH0NatIso_inv, kerInfShiftCompNatTrans_change,
invSESbChangeτ₂_comp_g}`, `StandardResolution.standardAugShortComplex_forget₂_exact`) and 8 of the 10 HB-TIMEOUTs (`InflationRestrictionGroupChange` ×7,
`TateLESBoundaryZeroSnake.unSnakeSourceTransition_comp_unSnakeQ`) are in theorems whose text is unchanged since `0809f3009`: inherited debt of
modules a debt task edited elsewhere, not charged to this PR (rule 2's inherited test) and not probed here — listed for the dashboard and for
the next debt task on those modules. Neither of the 5 FAIL theorems lost a marker in the window (`.lake/fin/lostmarker.py`). The 8 undecided
rows that are this PR's were probed at 6M units, one process each
(`PROBE_TAG=s14<row> BLOCK_UNITS=6000000 setsid nohup python3 dashboard/tools/seam_blockours_probe.py <Module> <row>`):

| module | row | why selected | ours-blocked `.default` at 6M |
|---|---|---|---|
| `ProfiniteCohomology.CorLayerCoeffTransportDelta` (extra) | `transportTailPrefix_δ_naturality` | heartbeat `DEFAULT-FAIL`, marker removed in the window | OK (1084 s) |
| `ProfiniteCohomology.CorLayerCoeffTransportDelta` (extra) | `homologyMackeyCoinvariantsSide_δ_naturality_tail` | heartbeat `DEFAULT-FAIL`, marker removed in the window | **undecided** (> 70 min, stopped) |
| `ProfiniteCohomology.ContinuousInfResRecSES` | `layerKerInfLeftMap_refl` | `needs_ours` names 3 CFT defs | OK (1389 s) |
| `ProfiniteCohomology.ContinuousInfResRecSES` | `layerKerInfLeftMap_comp` | `needs_ours` names 4 CFT defs | **undecided** (> 55 min, stopped) |
| `ProfiniteCohomology.ContinuousInfResRecSES` | `layerKerInfRightMap_comp` | `needs_ours` names 6 CFT defs | **undecided** (> 55 min, stopped) |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` | `uSideLayerConjEndo_eq_id_of_mem` | `needs_ours` names CFT defs | OK (1537 s) |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` | `uSideLayerInvariantsToApex_mem_invariants` | `needs_ours` names CFT defs | OK (2166 s) |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` | `uSideInflationMap_layerConjEndo` | `needs_ours` names CFT defs | **undecided** (> 55 min, stopped) |

4 OK, 4 undecided. The undecided four go to the non-blocking **`port-slab-14-followup-1`** (precedent `port-slab-13-followup-1`: find the
candidate step with an irreducible compile, extract or cure it, re-measure). The gate's own verdict on all eight is "listed, not judged".

**Markers removed in the window and the inherited test.** `port_gate_check.py`'s inherited test compares the text from the declaration keyword
to the next top-level command, so a `set_option … in` removed *above* an unchanged theorem leaves it "inherited": if the marker was its only
declaration, the now-hidden row is never judged (`port-debt-…corlayercoefftransportdelta-1-1` found this by hand). Slab-level check of the
window (`.lake/fin/lostmarker.py 0809f3009`): 27 theorems in the 57 modified files lost a marker; 11 rows are OK, 2 stay declared
(`CorLayerCoeffTransportDelta`, other markers kept), 14 FAIL with `needs_ours []` — 11 of them carry a `<Module>::upstream::<decl>`
annotation (PORT_STANDARD rule 6), 3 do not (`TateCorHomComplexRelabel.{restrRelabelHomComplexXIso_comm, relabelTransportLift_covers,
relabelTransportLift_homSquare}`: the debt task judged their residue convention-only; reviewer item 5). The two `CorLayerCoeffTransportDelta` rows above
lost their markers too, but their text changed, so the gate saw them. No seam slipped through; the hole is item 1 of `port-slab-14-finalize-1`.

## 5. Per-module measurements

Slab (`.lake/slab-14-seams.json`, `--upstream min`). `where`: `new` = new in this PR, `mod` = on `main` and edited since, `main` = unchanged
on `main`. `erw` and `set_option … in` count occurrences outside comments.

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.AStationaryLeg` | main | 132 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FlexibilityUNCarrierDescent` | main | 659 | 11 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.InflationIsoTrivialLayer` | main | 186 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualGeneralDegreeHomologyDescent` | main | 219 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualNormImageChainCycleCompact` | main | 263 | 6 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualNormImageCyclesToHomology` | main | 154 | 3 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLESExactA'Limit` | mod | 166 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateProfiniteSeamZeroDeltaBridgeCompat` | main | 553 | 12 | 10 | 9 | 1 | 3 | 0 | 1 | 4 | 1 |
| `ClassFormations.TateProfiniteSeamZeroDeltaLayerIndep` | main | 146 | 3 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.TateProfiniteSeamZeroKerRange` | main | 108 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResErrorLayerColim` | new | 474 | 12 | 4 | 3 | 1 | 1 | 0 | 4 | 0 | 1 |
| `ProfiniteCohomology.ContinuousInfResRecSES` | new | 1175 | 29 | 9 | 6 | 3 | 3 | 0 | 13 | 1 | 3 |
| `ProfiniteCohomology.ContinuousInfResRecSESGeneric` | new | 641 | 14 | 3 | 2 | 1 | 1 | 0 | 7 | 0 | 2 |
| `ProfiniteCohomology.ContinuousInfResShiftLayerLeft` | new | 573 | 11 | 6 | 3 | 3 | 0 | 0 | 8 | 1 | 3 |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` | new | 850 | 34 | 7 | 7 | 0 | 5 | 0 | 7 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConjIntrinsic` | new | 863 | 20 | 10 | 8 | 2 | 0 | 0 | 7 | 1 | 2 |
| `ProfiniteCohomology.ContinuousInfResUSideConjDelta` | new | 313 | 8 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.SeamPSylowForward` | new | 432 | 7 | 5 | 2 | 3 | 0 | 0 | 0 | 0 | 4 |
| `ProfiniteCohomology.SeamStabBridge` | new | 239 | 3 | 3 | 1 | 2 | 0 | 0 | 1 | 0 | 3 |
| `ProfiniteCohomology.SeamStabBridgeDelta` | new | 186 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.SylowVanish` | new | 113 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateSeamH1System` | new | 1056 | 25 | 8 | 4 | 4 | 0 | 0 | 6 | 0 | 5 |
| `ProfiniteCohomology.TateSeamH1TargetBridge` | new | 149 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscSeamZeroRepr` | new | 284 | 5 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatDeltaBothPosDiscSeamZeroReprAt` | new | 86 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2NegFactor` | main | 332 | 6 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2NegFactorNegOne` | new | 257 | 5 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2PassNegOne` | new | 479 | 11 | 8 | 5 | 3 | 0 | 0 | 1 | 0 | 3 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2PassNegOneBridge` | main | 202 | 4 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatPosLayerModelBridge` | new | 159 | 1 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatPosLayerModelBridgeComparison` | new | 115 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatPosLayerModelBridgeLayerModel` | main | 379 | 7 | 6 | 6 | 0 | 1 | 0 | 0 | 0 | 0 |
| **total** | | **11943** | **260** | **118** | **91** | **27** | **16** | **0** | **58** | **7** | **31** |

Seam totals (`seam_report.py`): 118 strict failures (45.4 % of 260), declared 27, hidden 91; buckets (hidden only): ours **0**, upstream 32,
convention 44, unknown 14; all failures: ours 8 (the declared rows of §3), upstream 41, convention 50, unknown 16; 3 `:= rfl` API lemmas excluded.
Top non-convention upstream constants: `Rep.quotientToInvariantsFunctor` ×17, `Set.Iic` ×11, `Representation.subrepresentation` ×5.

PR-window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`, aggregated by part; the per-module table is in
`.lake/fin/extras-analysis.md` of the finalize worktree, regenerated by `.lake/fin/analyse.py`):

| part | where | modules | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ClassFormations | mod | 11 | 4959 | 115 | 32 | 29 | 3 | 2 | 0 | 31 | 0 | 4 |
| ClassFormations | new | 30 | 8807 | 164 | 49 | 43 | 6 | 2 | 0 | 16 | 0 | 8 |
| Cup | mod | 3 | 4391 | 132 | 63 | 56 | 7 | 0 | 0 | 5 | 2 | 8 |
| Foundations | mod | 13 | 23818 | 723 | 328 | 279 | 49 | 28 | 0 | 166 | 23 | 69 |
| ProfiniteCohomology | mod | 26 | 21354 | 510 | 263 | 190 | 73 | 24 | 0 | 118 | 22 | 98 |
| ProfiniteCup | mod | 2 | 1262 | 26 | 15 | 13 | 2 | 1 | 0 | 2 | 5 | 2 |
| ProfiniteCup | new | 21 | 12905 | 176 | 107 | 55 | 52 | 34 | 0 | 8 | 17 | 60 |
| TateNakayama | mod | 1 | 3912 | 99 | 59 | 48 | 11 | 7 | 0 | 11 | 0 | 25 |
| **total** | | **107** | **81408** | **1945** | **916** | **713** | **203** | **98** | **0** | **357** | **69** | **274** |

Extras (`seam_report.py`): 916 failures (47.1 %), declared 203, hidden 713. The `superset-ours` rows are unminimised, so the buckets
(hidden: ours 82, upstream 564, convention 1) are not comparable with the slab's: 80 of the 82 "ours" rows are inherited rows of modified
modules, and the 2 in new modules are the over-reports of §3.

## 6. Long proofs

Each chunk answered the three questions in its notes. The declaration-span scan (`.lake/fin/spans.py`, statement + docstring + proof) over
the 127 PR files finds 40 spans over 100 lines; every theorem span in a module new in this PR carries the comment (above the declaration or at the
head of the proof; the two `Stage2Output*` spans are `Prop` bundles, statements only). Over 200: `Compat.
profiniteCup_delta_both_pos_seam` (206) and `profiniteCup_delta_both_seam_pos` (204) — both proofs ~170 lines with the comment (extracted
`bswL_seam_peel`/`cupLeft_pos_peel`; "not circular"); `TotalComplexAssembly.augmentedTotalSES_X₁_extendComponent_comm` (248) and
`TotalComplexQuasiIso.outerTruncStepTotalSES_δ_eq_homologyMap_φ` (227) are inherited Foundations proofs a debt task edited (flags removed),
without a comment — reviewer item 4. `port-profinitecup-l48-1` split a 336-line proof into 69 + 109 + 92.

## 7. For the PR reviewer

1. The retirement-map row `unSnakeTargetInvLimIso_inv_π` (§2) and the 17 reshaped statements against `CONTCOHOM_TOPREP.md` §2.
2. The `superset-ours` over-reports (§3, §F42): the two `difficult` verdicts for non-load-bearing definitions
   (`transportTailCoeffLSigma`, `indEquivResLinearEquiv`) and the three extras rows whose `min` measurement is clean.
3. The probes of §4, and the inherited ours-blocked FAILs of the debt-touched Foundations modules (not this PR's debt, but now visible).
4. Long inherited proofs in `TotalComplexAssembly`/`TotalComplexQuasiIso` touched by debt tasks without a three-questions comment (§6).
5. Three removed markers in `TateCorHomComplexRelabel` whose rows still FAIL (Mathlib-only) without the `::upstream::` relocation key
   (§4): rule 6 as `port-debt-foundations-totalcomplexassembly-1` reads it ("convention-only is not an exemption") asks for one.
6. Harvest (TechDebt §P14, §F42): 79 tasks marked `harvested: port-slab-14-finalize` (§P14 lists them); net growth of `TechDebt.md`
   within the 120-line budget (§8).

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-14-seams.json <the 32 present modules>` — 2026-10-05 01:13–01:53 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`; the tail was `ContinuousInfResRecSES`).
* `seamcheck.py … --jobs 24 --upstream superset-ours … --out .lake/pr-extra-seams.json <107 PR-window modules>` (in parallel, 01:13–01:45);
  `--upstream min --jobs 6 … --out .lake/pr-min3-seams.json` on the three over-reported modules (01:46–01:59).
* `PORT_GATE_BASE={port/cft,0809f3009} python3 scripts/port_gate_check.py seams <json> <files>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-14-seams.json --repo slab=.`
  (`dashboard/convention.json` has no `summary` key and is rejected as `--mathlib` input).
* Probes: §4; `python3 scripts/seamprobe.py CFT.ProfiniteCup.Compat profiniteCup_compat_delta_fst_fg_perU_fine`, full row by
  `lake env lean` on the generated file (seamprobe truncates rows at 400 characters).
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate1.log`; tables `.lake/fin/analyse.py`, spans
  `.lake/fin/spans.py`, removed markers `.lake/fin/lostmarker.py`, inherited classification `.lake/fin/classify.py`.
