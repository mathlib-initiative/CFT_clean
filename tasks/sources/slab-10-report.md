# Slab 10 report — 57 modules (levels 20–23)

Task `port-slab-10-finalize` (worktree_000272, base `9bc5c3a1a`), 2026-10-02. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean file changed** (§4: a hidden `ours` seam behind an uncaptured row).
The task title says 57 landed modules; its generated list holds 60 — `ClassFormations.CleanFiniteTateDuality`,
`FiniteReciprocity.Inflation` and `TateNakayama.Theorem` were re-levelled by the operator (2026-09-29) to levels 48, 49 and 43
(`port-classformations-l48-2`, `port-finitereciprocity-l49-1`, `port-tatenakayama-l43-1`) and are not in this slab.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4586 jobs)` (after the §4 fix) |
| gate | `bash scripts/port-gate.sh` | `GATE PASS` (§8) |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]`; census: 0 licensed (baseline 1 discharged by `sorry-cor-layer-coeff-transport`, commit `90be113b1`), 0 tracked, 0 bare, 0 axioms |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft python3 scripts/port_gate_check.py seams .lake/slab-10-seams.json` | `945 theorems in 57 module(s); hidden ours 0; declared ours 9; mode attempt` → OK |
| rules 2–4, PR view | same with `PORT_GATE_BASE=49aeac6c8` (= `git merge-base main HEAD`) | same → OK |
| later-slab modules in the PR window | `seamcheck.py` over the 27 early-landed modules (`.lake/pr-extra-seams.json`) + `port_gate_check.py seams`, both bases | `236 theorems in 27 module(s); hidden ours 0; declared ours 2` → OK |
| uncaptured rows | stored-term probe (`probe7d.py`, 40M heartbeats, ours blocked vs allowed; TechDebt §P9 addendum) | 37 hidden rows naming an `ours` constant: **1 seam** (fixed, §4), 36 clean; 3 more in the PR's `Cup.TateConnectingCochain`, clean |
| slab-level ledger check | every declared `ours` row's annotation `needs` against `dashboard/definitions/` | OK — every definition has a verdict (§3); no fix task |

## 2. What is in the slab

* **57 modules landed**, 42.6 kloc, by 25 chunk tasks (`port-{classformations,cup,cyclic,duality,finitereciprocity,profinitecohomology,
  profinitecup,tatenakayama,triviality}-l20..l23-*`; `port-finitereciprocity-l23-1` and `port-tatenakayama-l23-1` ended empty after
  the re-level). **37 of the 57 are already on `main`** (they shipped in the slab-9 PR #29 or earlier); **20 are new in this PR** (`git diff 49aeac6c8 HEAD`).
* **The PR diff** (`main` = `49aeac6c8`, PR #29 merged): **48 Lean files** (34 A, 14 M, +13.0k/−0.02k): the 20 slab-10 modules,
  27 later-slab modules that landed early (slab 11: `ClassFormations.{AugLimitJFibreSystem, FlexibilityResidualTransitionFunctoriality,
  NormSystemMittagLeffler, ResidualHomologyCompact, ResidualHomologyFibreSet, TransitionNormColumn, TransitionNormColumnDelta,
  TransitionNormColumnDeltaExact, TransitionNormColumnDeltaMap, TransitionNormColumnLimitSystem, UniversalNormLimits}`,
  `Cup.TateConnectingCochain`, `Duality.{FiniteLayerCompact, FiniteLayerHomologyTransitionContinuous, HomRepProfiniteTopologyLC,
  ProfiniteAssembly}`, `ProfiniteCohomology.{DeflationHomologyRelabel, HomologyDeflationTransitionBridgeCorLayer,
  HomologyDeflationTransitionBridgeInfTrans, HomologyMackeyInvariantsSideBaseAssembly, LayerBridgeTate, TateCorCoinvariants,
  TateDeflationRestrictionFinite, TateRestrictionLimit}`, `ProfiniteCup.{DeflationFiberSum, DeflationTateNeg, DeflationTateNegOne}`;
  14 of them added, 13 — already on `main` — edited: tags, API lemmas, repoints, the `tateLayerRelabelIso_hom_hom_apply` verbatim move of
  `port-slab-09-followup-1`) and `ProfiniteCohomology.Deflation` (one tag, `port-profinitecup-l23-1`). The early-landed
  modules were measured here (§1, row 4) because the PR carries them (TechDebt §P9, rule (b)).
* **Retirement map: no row added** (`git diff 4873f1f9b HEAD -- tasks/sources/retirement_map.json` empty). **Reshaped modules: no
  entry added** in the window (`reshaped_modules.json` unchanged); `ProfiniteCohomology.CupColimitCont` is a reshaped module
  (`port-profinitecohomology-l23-1`): sigdiff prints 2 statements for the reviewer (`contLayerIso_hom`, `continuousLayerCup_apply`),
  0 differ from `port-source` modulo the table. **Gate/tool commits in the window**: `90be113b1` (sorry-baseline discharge only).
* **Ledger.** 163 verdict files name a slab-10 chunk or its child: **89 `tagged`, 60 `api-lemma`, 4 `restructured`, 10 `difficult`**,
  0 `deferred`. Ledger-wide: 1520 verdicts (1201 tagged, 284 api-lemma, 17 restructured, 18 difficult).

## 3. Declared `ours` rows and their verdicts (rule 3)

The gate's `declared ours 9` (captured rows): each is annotated `construction` in `dashboard/annotations.json`, and every definition
its annotation names has a verdict file:

| module | row | definitions → verdict |
|---|---|---|
| `Cup.Functorial` | `cupH_inf`, `cupH_conj` | `Cup.cupCoeff` → api-lemma (`port-cup-l21-1`) |
| `Cup.Functorial` | `corNorm_cup00` | `Foundations.corNorm`, `Foundations.resInv` → **difficult** (`port-cup-l22-1`); `Cup.cup00` → api-lemma |
| `Cup.TateGroupIso` | `tateCup_compatiblePair` | `Cup.cupCoeff` → api-lemma |
| `ProfiniteCohomology.DeflationCompatiblePair` | `deflation_compatiblePair_naturality_negOne`, `_zero` | `fixedRepCompatIso`, `fixedRepCompatLinearEquiv` → api-lemma (`-l02-2`); `compatibleNormKerMap` → api-lemma; `normEndo` → api-lemma |
| `ProfiniteCohomology.TateCorLayerBridgeCollapse` | `tateCorLayerBridge_relabel_chain` | `corLayerBridgeCoeffIso` → **difficult** (`-l23-1`); `Foundations.compatiblePairSubCoeffIso` → **difficult** (`-l21-1`); `layerBridgeCoeffIncl`/`Lin`, `corLayerCoeffIso` → api-lemma |
| `ProfiniteCohomology.TateCorLayerCoeffTransport` | `tateTransportTailPrefix_conj` | `corLayerIndCoeff` → api-lemma (`-l08-2`) |
| `ProfiniteCohomology.TateDeflationRestrictionCompat` | `tateLayerRes_transport_lhs_coeffRelabel_chain` | `compatiblePairSubCoeffIso` → difficult; `tateLayerRelabelIso` → **difficult** (`-l09-1`); `layerBridgeCoeffIncl`/`Lin` → api-lemma |

The 14 declared **uncaptured** rows that name an `ours` constant (2 `CoeffNormCoindBridge`, 3 `TateDeflationRestrictionCompat`,
1 `Cup.Functorial.cupH_res`, 1 `Triviality.HomTensor.pre_app_eq_precompIH`, 7 in `TateNakayama.Duality`, a module from the original
extraction whose `respectTransparency.types` markers are baseline and carry no annotation key) are declared and outside the gate's
count; the first 6 carry annotations naming verdict-holding definitions.

**`difficult` definitions** cited by the slab (reasons verbatim in `dashboard/definitions/<name>.json`):
* `Foundations.corNorm`, `Foundations.resInv` (`port-cup-l22-1`) — intrinsic to `corNorm_cup00`'s port-source statement, which applies
  `corNorm (A ⊗ B)` to an element of `(res A ⊗ res B)ᴴ` and so crosses Mathlib's `Rep.res`/tensor seam.
* `Foundations.compatiblePairSubCoeffIso` (`port-profinitecohomology-l21-1`) and `ProfiniteCohomology.corLayerBridgeCoeffIso` (`-l23-1`) —
  identity-on-vectors coefficient isos closed by defeq inside a seven-factor Tate chain composite; the rfl API lemma exists but
  `rw` cannot abstract the pattern within the heartbeat budget; the cure is a coefficient-level `Rep` lemma for the whole composite,
  which the restriction-side twin has not reached either.
* `ProfiniteCohomology.tateLayerRelabelIso` (`-l09-1`, slab 9) — `Rep.mkIso` of a refl equivalence; intrinsic while
  `DeflationHomologyRelabel`'s hypothesis `hψ` is stated as an equation of linear maps.
* Six more `difficult` verdicts from the window (`Cup.tateCup`, `tateNegOneClass`, `shiftUpPairingRight`, `shiftDownPairingLeft`,
  `Foundations.negDegSeamPullback`, `negDegSeamLiftCanon`, `port-cup-l22-1-1*`) were reviewed by slab 9 (TechDebt §F37: they record
  non-seams); the probes of §4 confirm none is load-bearing in this slab's 30 `Cup.TateExplicit` rows.

## 4. Uncaptured rows (74) and the one seam

74 rows `captured: false`: 37 hidden + 14 declared name an `ours` constant in their raw trace, 23 name only Mathlib. Each hidden row
with an `ours` constant was probed (`PROBE_ROOT=$PWD python3 .lake/probe7d.py <Module> 40000000 <rows…>`; criterion of TechDebt §P9:
`upstream-only: OK`, or byte-identical error texts with ours blocked and allowed, is clean; a failure that moves when ours is
blocked is a seam):

| module | rows | result |
|---|---|---|
| `Cup.TateExplicit` | 30 | clean — identical texts |
| `Cup.HomogNormalization` (`xSum_w_append_pair_eq`), `ProfiniteCohomology.CupColimit` (`tensorCoeff_comp_fixedIncl`), `ProfiniteCohomology.TensorCoeffNaturality` (`tensorCoeff_naturality`) | 3 | clean — identical texts |
| `ProfiniteCohomology.CupColimitCont` (`contLayerIso_eq_bridgeU`), `ProfiniteCohomology.TateDeflationRestrictionCompat` (`hSide_deflation_transition_transport_inner_neg`), `TateNakayama.Duality` (`tateNakayama_A_seam_family`) | 3 | clean — `upstream-only: OK` |
| `Duality.FiniteLayerCompatSquare` | `finiteLayerCompatSquare_negOne` | **seam** — upstream-only fails at `have hzUval : zU.val = … := hbb`, which equates `deflNegCyclesMap … z` with `deflNegTermMap … z.val` by unfolding `CFT.Duality.deflNegCyclesMap` (+ `deflCoeffNeg`, `deflCoeffThird`) |

**Fix (proof-only, commit `e5ad57398`)**: `hzUval := (deflNegCyclesMap_apply_coe A C hVU 0 z).trans hbb` — the module's own API lemma.
Re-probed: `upstream-only-allowed: OK` (s0 175 → 150; the `deflCoeffNeg`/`deflCoeffThird` unfoldings are gone). Module and full
build green. `deflNegCyclesMap` already had its API lemma; no verdict file is needed for a repointed consumer.

The PR's early-landed `Cup.TateConnectingCochain` has 3 hidden uncaptured rows (`tateδ_cup_left_descent`, `tateδ_cup_right_descent`,
private `tateCupOfDiagonal_tmul_of_bridge`) naming `cyclesCup`/`homCochainMap`/`linearYonedaCupHomology`: identical texts, clean.

## 5. Per-module measurements (`.lake/slab-10-seams.json`)

`on main` = present at `49aeac6c8`. `erw` and `set_option … in` count occurrences outside comments. The 8 `erw` in new modules
(`ProfiniteCup.DeflationTateNegBridge` 6, `ProfiniteCohomology.TateCorestrictionLimit` 1, `HomologyDeflationTransitionBridge` 1) each carry a
comment with the `rw` failure; the other 12 are in modules already on `main`.

| module | on `main`? | lines | thms | fail | hidden | declared | uncaptured | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FiniteLayerClassModule` | main | 262 | 2 | 2 | 2 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.FlexibilityResidualTransition` | main | 163 | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.GeneralDegreeHomologyDescent` | main | 583 | 13 | 10 | 10 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.GeneralDegreeNormKernelDescent` | main | 440 | 6 | 3 | 2 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.GeneralDegreeNormKernelInjective` | main | 96 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.GeneralDegreeUniversalNormCarrier` | main | 95 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.LayerUniversalNormsCoherence` | main | 158 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NegOneCoreTateH0PullbackId` | main | 166 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NormImageInjective` | main | 180 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.RelBaseVJPullback` | main | 96 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualClassModule` | main | 295 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactLevelInput` | main | 136 | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactNormSideExact` | main | 287 | 8 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactResidualFibre` | main | 185 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactResidualFibreSystem` | main | 212 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactZero` | main | 175 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESMapContinuityLC` | main | 127 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESUNNormQuotZeroTermIso` | main | 482 | 12 | 6 | 6 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.TateProfiniteGrpMapLC` | main | 266 | 3 | 1 | 1 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TransitionNormColumnLimitMiddleExact` | main | 192 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNResidualTermCompact` | main | 270 | 8 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSnakeTermMapContinuity` | main | 125 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSurjColumnResidualLayerTateH0` | main | 142 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.UNSurjectivityColumnTermContinuitySurj` | main | 151 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `Cup.ChangeOfGroup` | main | 226 | 11 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `Cup.Cohomology` | main | 1292 | 44 | 22 | 19 | 3 | 2 | 3 | 0 | 4 |
| `Cup.Functorial` | main | 946 | 38 | 18 | 10 | 8 | 2 | 4 | 1 | 8 |
| `Cup.GradedCommShift` | main | 522 | 29 | 5 | 5 | 0 | 0 | 3 | 0 | 0 |
| `Cup.HomogNormalization` | main | 634 | 13 | 3 | 3 | 0 | 2 | 0 | 0 | 0 |
| `Cup.TateExplicit` | main | 17004 | 297 | 167 | 161 | 6 | 39 | 7 | 2 | 29 |
| `Cup.TateGroupIso` | main | 589 | 17 | 7 | 6 | 1 | 0 | 2 | 2 | 1 |
| `Cyclic.HerbrandG` | main | 399 | 10 | 4 | 4 | 0 | 0 | 3 | 0 | 0 |
| `Cyclic.Periodicity` | main | 1454 | 69 | 29 | 29 | 0 | 0 | 13 | 0 | 0 |
| `Duality.DeflationCompatPairBridge` | new | 125 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerCompatSquare` | new | 368 | 7 | 4 | 4 | 0 | 2 | 0 | 0 | 0 |
| `Duality.PresentationHomologyIso` | new | 614 | 11 | 8 | 3 | 5 | 0 | 0 | 0 | 5 |
| `Duality.ThirdIsoPresentationCompat` | new | 120 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.CoeffNormCoindBridge` | new | 260 | 7 | 5 | 3 | 2 | 3 | 0 | 0 | 2 |
| `ProfiniteCohomology.CupColimit` | new | 813 | 27 | 10 | 10 | 0 | 6 | 5 | 0 | 0 |
| `ProfiniteCohomology.CupColimitCont` | new | 344 | 6 | 2 | 2 | 0 | 1 | 0 | 0 | 0 |
| `ProfiniteCohomology.DeflationCompatiblePair` | new | 408 | 9 | 3 | 1 | 2 | 0 | 1 | 0 | 2 |
| `ProfiniteCohomology.HomologyCoindIsoCoinf` | new | 259 | 5 | 1 | 0 | 1 | 1 | 1 | 0 | 5 |
| `ProfiniteCohomology.HomologyDeflationTransitionBridge` | new | 373 | 6 | 6 | 6 | 0 | 0 | 1 | 1 | 0 |
| `ProfiniteCohomology.TateCorLayerBridgeCollapse` | new | 502 | 6 | 2 | 0 | 2 | 0 | 0 | 0 | 2 |
| `ProfiniteCohomology.TateCorLayerCoeffTransport` | new | 338 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 2 |
| `ProfiniteCohomology.TateCorestrictionLimit` | new | 1321 | 23 | 13 | 8 | 5 | 1 | 2 | 1 | 6 |
| `ProfiniteCohomology.TateCorestrictionLimitReindex` | new | 193 | 5 | 1 | 1 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCohomology.TateDeflationRestrictionCompat` | new | 1568 | 30 | 17 | 13 | 4 | 4 | 1 | 0 | 5 |
| `ProfiniteCohomology.TateRestriction` | new | 88 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateRestrictionLimitAssembly` | new | 134 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TensorCoeffNaturality` | new | 71 | 1 | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| `ProfiniteCup.DeflationTateNegBridge` | new | 452 | 11 | 4 | 3 | 1 | 0 | 1 | 6 | 1 |
| `ProfiniteCup.TateNegOnePresentation` | new | 231 | 5 | 4 | 2 | 2 | 0 | 0 | 0 | 2 |
| `TateNakayama.ClassModule` | main | 281 | 6 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.Duality` | main | 3951 | 88 | 51 | 32 | 19 | 9 | 10 | 7 | 36 |
| `TateNakayama.SplittingModule` | main | 690 | 28 | 14 | 14 | 0 | 0 | 6 | 0 | 0 |
| `Triviality.HomTensor` | main | 762 | 25 | 7 | 5 | 2 | 1 | 0 | 0 | 2 |
| **total** | | **42616** | **945** | **465** | **399** | **66** | **74** | **73** | **20** | **114** |

Seam totals: 465 strict failures (49.2 %), declared 66, hidden 399; `seam_report.py` buckets (hidden only): ours **0**, upstream 66,
convention 262, unknown 58; all failures: ours 9, upstream 86, convention 283, unknown 73; 14 `:= rfl` API lemmas excluded.
Top non-convention upstream constants: `tateCohomologyFunctor` ×28 (Mathlib has no `map = homologyMap (tateComplex.map f)` lemma),
`Set.Iic` ×9, `Rep.subtype` ×6, `tateComplexConnectData` ×6.

## 6. Long proofs

Each chunk answered the three questions in its notes; no proof > 200 lines landed. Examples: `ResidualClassModule` extracted a
sub-object lemma from a 100+-line proof (`port-classformations-l23-1`); `HomogNormalization` 58 → 18 lines by a `simp only … at h;
abel` restatement (`port-cup-l23-1`); `PresentationHomologyIso` 56 → 7 lines (`port-duality-l22-1`).

## 7. For the PR reviewer

1. `Duality/FiniteLayerCompatSquare.lean`: the one-line §4 fix (finalize, not a chunk).
2. `ProfiniteCohomology/CupColimitCont.lean` (reshaped): the 2 statements sigdiff prints; `contLayerIso`'s body now reuses the
   landed `finiteLayerContApexIso` (`port-profinitecohomology-l23-1`).
3. The five `difficult` definitions of §3 cited by declared rows; two (`compatiblePairSubCoeffIso`, `corLayerBridgeCoeffIso`) name the
   same missing coefficient-level composite lemma — a candidate for one follow-up across restriction and corestriction sides.
4. `TateNakayama.Duality`'s 7 declared uncaptured rows with `ours` constants and no annotation are inherited from the original
   extraction (baseline); one probed (`phi0GeneralTransportedQZ_apply_tmul_eq`) fails with `maxRecDepth` even at default in the probe
   harness — not a gate matter.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --out .lake/slab-10-seams.json <the 57 modules>` — finished
  2026-10-02 15:34 CEST (`script_errors 0`, `timed_out 0`, `hb_timeout 0`, `unmeasured_modules []`), before the §4 fix (its row was
  then `captured: false`).
* `python3 dashboard/tools/seam_report.py --mathlib dashboard/convention.json --tree slab=.lake/slab-10-seams.json --repo slab=.`
* `seamcheck.py … --out .lake/pr-extra-seams.json <27 early-landed modules>` (15:31 CEST).
* `PORT_GATE_BASE={port/cft,49aeac6c8} python3 scripts/port_gate_check.py seams <json>`.
* Probes: `.lake/probe10/*.log`, `.lake/probe-tcc.log`, `.lake/seamcheck/hbprobe7d-*.rows`.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`.
