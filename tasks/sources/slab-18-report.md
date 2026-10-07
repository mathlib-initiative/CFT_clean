# Slab 18 report — 98 modules (levels 50–59)

Task `port-slab-18-finalize` (worktree_000552, base `b87b07d33`), 2026-10-07. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean change**: the closing `simp only [homReducedN, finiteHeartHomInflation,
tateSurjInflation, …]` of `CofinalLayerHomTNPosResidualCoeffClause.cofinalHomSidePosLayerReducedHomTransition_tateSquare` became
`rw [finiteHeartHomInflation, tateSurjInflation]` + the same `simp only` without the two definitions (§4): the row was uncaptured
with `blockours: HB-TIMEOUT` (undecided at 1M), and the stored-term allow probe showed it was a **hidden `ours` seam on
`CFT.ClassFormations.tateSurjInflation`** (simp applies the rfl equation by `dsimp`, so the term carries no equation lemma).
The finalize also files one non-blocking follow-up, `port-slab-18-followup-1` (§3, TechDebt §F45). **Status: complete.**

All **98 listed modules are present**. **PR base.** `git merge-base main HEAD` = `a11f88e2f` (the merge of PR #37, slab 17): the
`port/cft` → `main` window is `a11f88e2f..HEAD`. In it: **75 slab modules are new**, **5 are modified**
(`CofinalLayerHomTNPosResidualCoeffTransport`, `DeflationCupProjection`, `ReciprocityInflationBridge`,
`Duality.FiniteLayerCupCochainZeroHomology`, `Duality.FiniteLayerCupNegOne` — landed in slab 17's window by early slab-18 chunks,
then edited by later chunks / §F40 debt tasks), and **18 are already on `main`** (landed in slab 17's window by 11 early commits of
`port-classformations-l50-2/-l50-3/-l51-3`, `port-duality-l50-3/-l51-2/-l52-1`, `port-finitereciprocity-l51-1/-l52-1/-l53-1`,
`port-profinitecup-l50-1`, `port-tatenakayama-l50-1`; two of them were report-17's extras). The window also carries **34 extras**:
pre-existing files touched by slab-18 chunks (tags/API lemmas in their defining modules) and by §F40 debt batches 21–28 and
`port-slab-17-followup-1`. `git diff --stat a11f88e2f HEAD -- CFT/`: 114 files, +22561/−430. Every check was run against `port/cft`
and `a11f88e2f`.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` (`.lake/worker-build.log`; after the fix `.lake/worker-build2.log`) | `Build completed successfully (5134 jobs)`, no warning |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`; after the fix `.lake/gate2.log`) | `GATE PASS (no changed Lean files)`; after the fix `GATE PASS` with `CofinalLayerHomTNPosResidualCoeffClause` changed (rule 1 OK, rule 5 OK — 0 warnings, statements preserved —, rules 2-4 OK: `3 theorems; hidden ours 0; declared ours 0; uncaptured ours-blocked HB-TIMEOUT 1`); `SORRY GATE PASS: 0 licensed sorries (baseline 0), 0 tracked` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-18-seams.json <98 files>` | both bases: `533 theorems in 98 module(s); hidden ours 0; declared ours 10; mode attempt; uncaptured ours-blocked OK 18, HB-TIMEOUT 2` → `rules 2-4 OK` |
| rules 2–4, re-measured module | same over `.lake/slab-18-recheck.json` (`CofinalLayerHomTNPosResidualCoeffClause` after the fix) | both bases: `3 theorems in 1 module(s); hidden ours 0; declared ours 0; mode attempt; uncaptured ours-blocked HB-TIMEOUT 1` → `rules 2-4 OK` (the row is still `.default`-uncaptured; decided by the allow probe, §4) |
| rules 2–4, window extras | same over `.lake/pr-extra-seams.json` (34 files, `--upstream superset-ours`) | both bases: `519 theorems in 34 module(s); hidden ours 0; declared ours 6; mode attempt; hb-recheck OK 4, FAIL 4; uncaptured ours-blocked OK 7, HB-TIMEOUT 4` → `rules 2-4 OK` (§4) |
| rule 1 | `PORT_GATE_BASE=a11f88e2f python3 scripts/port_gate_check.py global-options <114 window files>` | `rule 1 OK: no file-level options added in 114 file(s) (2 inherited line(s) in pre-existing files)` |
| statements | `PORT_GATE_BASE=a11f88e2f python3 scripts/port_gate_check.py sigdiff port-source <75 new>`; `… sigdiff a11f88e2f <39 modified>` | `rule 5 OK` in 75 and 39 files; no reshaped statement printed; one verbatim-move skip (`coaugXIso_one`, now public in `CompleteResolutionComparisonExplicit`) |
| slab-level ledger check | every declared row naming an `ours` constant against `dashboard/definitions/` (`.lake/fin/ledger.py`), plus every `construction` annotation's `needs` | **PASS**: 17 declared rows name `ours` constants (10 captured, 7 uncaptured), every name has a verdict file; the 17 `construction` annotations' `needs` all have verdicts (the one non-file name, `tateCohomologyFunctor`, is Mathlib's) |

## 2. What is in the slab

* **98 modules**, 28.7 kloc, by 30 chunk tasks (`port-{classformations,duality,finitereciprocity,profinitecup,tatenakayama}-l50..l59-*`).
  New against `main`: 75 modules, +21784 lines (largest: `ClassFormations.DeflationCupProjection` (modified, 1219 lines),
  `DeflationCupProjectionNegSucc`, `Duality.TopologicalDual`, `DeflationCupProjectionNegOne`).
* **Reshaped statements: 0.** No slab module is in `reshaped_modules.json`'s new rows; sigdiff printed none.
* **Retirement map: 0 rows in the window.** The slab's two rows — the dropped `[T2Space X]` positional argument of
  `pSylowRetraction`, spelled with `hlcA''` (`port-classformations-l50-2`, `4fb711438`) and with `hA''` (`-l51-3`, `df52ceb63`) — are
  not retirements but a binder the zero-warning pass `omit`ted (TechDebt §12 `unusedSectionVars` row, §21); both merged with PR #37.
* **Ledger.** 138 verdict files name a slab-18 chunk: **96 `tagged`, 38 `api-lemma`, 3 `restructured`, 1 `difficult`**. The
  harvest window's tasks (chunks + debt tasks + follow-ups, 53) own 148 (99 / 45 / 3 / 1). Ledger-wide: 2400 verdicts (1837 tagged,
  506 api-lemma, 28 restructured, 29 difficult, 0 deferred). `port-classformations-l50-2` turned its own two `difficult` verdicts
  (`homReducedCoeffMap`, `coeffTransportMor`) into `api-lemma` in review (TechDebt §F45).
* **Window extras** (§5): against `a11f88e2f`, comments stripped (`.lake/fin/static.py`): `set_option … in` 79 → 43, `erw` 12 → 9,
  `implicit_reducible` 92 → 111.
* **Gate/tool commits in the window** (`git log a11f88e2f..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): none.

## 3. Declared rows and their verdicts (rule 3)

The slab has 35 declared rows. **17 name `ours` constants; all 17 cite complete verdicts** (`.lake/fin/ledger.py`). The 10 captured
ones (the gate's `declared ours 10`):

| row | definitions (verdict) |
|---|---|
| `DeflationCupProjection.inflCupProj_gen` | `Cup.pull`, `Cup.leftCupHom`, `resInvariantToInvariant` (api-lemma) |
| `DeflationCupProjectionNegOne.deflCupProj_negOne_cochain`, `DeflationCupProjectionNegSucc.{pull_tateNegCupCochain, Phi_pull, Psi_pull}` | `Cup.pull` (api-lemma) |
| `DeflationSurjNegCochain.tateSurjDeflation_tateNegClass` | `tateSurjDeflation`, `kerQuotEquiv` (api-lemma) |
| `ReciprocityRecNaturality.recDomainTransport_apply_compatiblePair` | `layerQuotientInvariantsLinearEquiv`, `layerQuotientInvariantsIso` (api-lemma) |
| `Duality.FiniteLayerCupTNAgreementPos.profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing` | `tensorCoeff` (api-lemma) |
| `Duality.FiniteLayerDegOneCharCoord.finiteLayerDualityPairing₁_eq_charCoord` | `zmodQZTorsionEquiv` (api-lemma) |
| `FiniteReciprocity.InvTopGroupIso.tateCohomologyResTopIso_naturality` | `Foundations.resTopCompIso` (api-lemma) |

The 7 uncaptured declared rows (all `construction`): `DeflationCupProjectionGenuineDecoupled.evalPairing_genuineFixed_bridge`
(`tensorCoeff`, `genuineFixedComp`, `resFixedTrivIso` api-lemma; `genuineResIhomFixedIso` difficult),
`DeflationCupProjectionNegOne.deflCupAt_negOne`, `DeflationCupProjectionNegSucc.deflCupAt_negSucc` (`tateSurjInflation` api-lemma,
`Cup.tateCup` difficult), `GenuineCoeffDescentReconcile.genuineCoeffDescent_eq_genuinePhiOfPsi` (`genuineFixedComp`,
`resFixedTrivIso` api-lemma; `homFixedRepIsoOfSubgroup`, `genuineResIhomFixedIso` difficult),
`NakayamaTateNonposResidualNTRecon.nakayamaPairing_moduleIso_eq` (`Cup.tateCup`), `Duality.FiniteLayerCupTNAgreementPos.evalPairing_fixedLayer_coeff_square_swapped`
(`tensorCoeff`; `homFixedRepIsoOfSubgroup` difficult), `FiniteReciprocity.NakayamaPairingGroupIso.evalPairing_gen_compatiblePair_groupIso`
(`Cup.cupCoeff` api-lemma). 18 declared rows are Mathlib-only (`upstream`/`perf` annotations or empty `needs_ours`).

**The slab's one new `difficult` verdict**: `CFT.ClassFormations.genuineResIhomFixedIso` (`port-classformations-l57-1`, a
`Rep.mkIso` of a `Representation.Equiv` literal, not a wrapper): its reason is the `AddCommGroup.toIntModule` vs `Rep.hV2` diamond
at `LinearMap.ext` on an `invariants`/ihom carrier. **Finding (non-blocking):** that is exactly the error pair
`port-classformations-l50-2` (review round 1) got past with `Rep.hom_ext (DFunLike.ext …)` + `@LinearMap.ext ℤ ℤ … (Rep.hV2 _) (Rep.hV2 _)`
— which turned l50-2's own two diamond-based `difficult` verdicts into `api-lemma`. The slab-17 verdict
`homLayerCoeffReductionIso` (`-l49-3`) cites the same pair and never tried the explicit-instance form. Both records are complete
(tried / outcome / pasted error / reason), so the ledger check passes; their conclusion ("intrinsic") is stale.
**`port-slab-18-followup-1`** (open, `depends_on: []`) re-spends the two attempts with that idiom (TechDebt §F45);
`homFixedRepIsoOfSubgroup` stays out of scope (its consumer statement is ill-typed at `.implicit`, a different obstruction).

## 4. Hidden and uncaptured rows

* **29 uncaptured rows.** 7 are the declared rows of §3. Of the 22 undeclared ones, 20 name `ours` constants; seamcheck's in-run
  ours-blocked check (1M units) decided **18 OK** and left **2 HB-TIMEOUT**, both decided here with the stored-term allow probe
  (`seam_allow_probe.py`, 4M units; TechDebt §20):
  - **`TateNakayama.InvGroupIso.inv_top_naturality` — not a seam.** `WITH-ALLOW(124) OK` (63.6 s) with only the row's 124 recorded
    Mathlib constants allowed (no `CFT.*` name): no `ours` definition is load-bearing. Agrees with the chunk's own `.implicit` probe
    (`port-tatenakayama-l50-1`: `{Representation.trivial}`, convention set). Minimisation not run to the end (killed after the
    decision; the set is Mathlib-only by construction).
  - **`CofinalLayerHomTNPosResidualCoeffClause.cofinalHomSidePosLayerReducedHomTransition_tateSquare` — a hidden `ours` seam, now
    removed.** Before the fix: `WITH-ALLOW(79) FAIL` (the recorded Mathlib constants), `WITH-ALLOW(80) FAIL` with the recorded
    `ours` name `homLayerReducedInflationOrdinary` added, `WITH-ALLOW(3043) OK` with `ALLCFT`; the 12000-character `ARG` message
    (`.lake/fin/allow_long.py`) showed the failing `Eq.mpr` step comparing the unfolded `isoGC.hom ≫ groupCohomology.map … ≫
    isoGC.inv` at `(↑n).toNat` against `finiteHeartHomInflation … (↑n) hi` — i.e. `tateSurjInflation` (under the tagged alias
    `finiteHeartHomInflation`) unfolded by the closing `simp only [homReducedN, finiteHeartHomInflation, tateSurjInflation, …]`;
    `WITH-ALLOW(81) OK` (172.9 s) with `tateSurjInflation` added. `tateSurjInflation` already has an `api-lemma` verdict
    (`port-classformations-l50-2`; its `tateSurjInflation_natCast` is not in this module's import closure), so the finalize
    applied TechDebt §8's rule ("simp's delta-unfold of a def is a seam; `rw` with its equation is not"): `rw [finiteHeartHomInflation,
    tateSurjInflation]`, then the old `simp only` without the two definitions (+3 comment lines). Module rebuilt green (leaf module,
    no importer); after the fix: `WITH-ALLOW(79) OK` (175.6 s) with the 79 recorded Mathlib constants and **no** `CFT.*` name allowed — the seam is gone; the in-run ours-blocked check at 1M still times out on the row (931 s in `.lake/slab-18-recheck.json`), so the gate keeps listing it as undecided: the allow probe is the decision (as for `apexIso_hom_tateProfiniteι`, report-17 §4).
* No hidden captured row names an `ours` constant (`hidden ours 0` against both bases; `seam_report.py`: hidden buckets ours 0,
  upstream 52, convention 147, unknown 21).
* Extras: `port_gate_check.py seams` over the 34 extras: `hidden ours 0; declared ours 6` (all 6 captured declared `ours` rows cite `api-lemma` verdicts: `Explicit.deltaIso_hom_eq_tateδ_qSES`, `HomologyIndIsoCoinf.indIso_coinflation_corLayer_compat_functorForm_sealed`, `HomologyMackeyCoinvariantsBridge.{homologyMackeyCoinvariantsSide_eq_homologyRes_deflation, coinflation_slide_compat_sealed}`, `SeamPSylowForward.tateProfiniteδSeam_pSylow_ker_le_range_of_{finiteSylow, pDivisible}`). 11 uncaptured declared rows name `ours` constants, all verdicted except the inherited `FiniteNakayamaTatePontryaginNat.nakayamaTateDualIso_toAddEquiv_apply`, whose superset names verdict-less constants but was decided by report-17 §3a's assume-list probe (only `nakayamaTateDualIso`, api-lemma, load-bearing). Four `blockours: HB-TIMEOUT` rows: `TateDeltaZeroConcrete.seamLayerClass_eq_layerTateConnecting` and `TopologicalPairing.apexIso_hom_tateProfiniteι` were decided clean by report-17 §4's allow probes (text unchanged since); **`ContinuousInfResRecSES.layerKerInfLeftMap_refl` is decided clean here** (`WITH-ALLOW(68) OK`, 93.5 s, its 68 recorded Mathlib constants only); `CoinvariantsIndCorLayer.quotientToCoinvariantsIndCorLayerIso_hom_mk` stays undecided: `WITH-ALLOW(136)` with its recorded Mathlib constants hits the 4M heartbeat limit at `whnf` (180 s) — a timeout, not a FAIL; with the four recorded `ours` names added (`WITH-ALLOW(140)`) it times out the same way (180 s), so the stored-term probe cannot decide it at 4M either. The row is inherited (text unchanged since `a11f88e2f`; the module was touched only by `…-homologymackeycoinvariantsbridge-1`'s universe pin), its proof carries a `maxRecDepth 8000` for the unfolding chain `quotientToCoinvariantsIndCorLayerIso → quotientToCoinvariantsIndIso → Rep.indComp/Rep.indFunctorCompIso` (all four have `api-lemma` verdicts), and that task already listed it as undecided. 9 undeclared captured rows of the extras carry a non-empty `needs_ours` in superset-ours mode (`CompleteResolutionComparisonExplicit` 6, `CompleteResolutionRestrictedLift` 3; report-17 listed the first six too): inherited text, not charged against either base — baseline debt for a later debt pass.

## 5. Per-module measurements

Slab (`.lake/slab-18-seams.json`, `--upstream min`; measured before the §4 fix). `where`: `new` = new in this PR, `mod` = on `main`
and modified, `main` = unchanged on `main`. `erw` and `set_option … in` count occurrences outside comments (`.lake/fin/static.py`).

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.CofinalHomLayerReductionEquivNat` | new | 196 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonpos` | new | 180 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposCoeffTransportMor` | new | 121 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposRecon` | new | 240 | 4 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPos` | new | 495 | 9 | 2 | 1 | 1 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNPosResidualCoeffClause` | new | 412 | 3 | 3 | 3 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport` | mod | 325 | 6 | 5 | 5 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPosResidualNTReconSpec` | new | 164 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjection` | mod | 1218 | 29 | 15 | 13 | 2 | 6 | 0 | 2 | 0 | 1 |
| `ClassFormations.DeflationCupProjectionGen` | new | 145 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionGenuine` | new | 189 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionGenuineDecoupled` | new | 279 | 3 | 2 | 1 | 1 | 1 | 0 | 1 | 0 | 1 |
| `ClassFormations.DeflationCupProjectionGenuinePairingBridge` | new | 117 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionLeg` | new | 127 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionNakayama` | new | 309 | 6 | 5 | 5 | 0 | 4 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionNegOne` | new | 540 | 11 | 7 | 5 | 2 | 1 | 0 | 1 | 0 | 2 |
| `ClassFormations.DeflationCupProjectionNegSucc` | new | 689 | 14 | 10 | 6 | 4 | 1 | 0 | 0 | 0 | 5 |
| `ClassFormations.DeflationForwardMorphismNTNat` | new | 280 | 4 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.DeflationSurjNegCochain` | new | 299 | 5 | 5 | 1 | 4 | 0 | 0 | 1 | 0 | 4 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDefl` | new | 418 | 4 | 3 | 2 | 1 | 0 | 0 | 3 | 0 | 2 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine` | new | 142 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon` | new | 269 | 5 | 4 | 4 | 0 | 0 | 0 | 1 | 3 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatInfl` | new | 257 | 3 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.GenuineCSlotCollapse` | new | 350 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.GenuineCoeffDescent` | new | 99 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.GenuineCoeffDescentReconcile` | new | 87 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.HomLayerProfiniteFinite` | new | 162 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.HomLayerReductionEquivNat` | new | 238 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.HomLayerReductionIsoPair` | new | 148 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.InflationForwardMorphismNTNat` | new | 351 | 6 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.LayerHomTNNatural` | new | 182 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.LayerHomTNNaturalPos` | new | 245 | 4 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.LayerHomTNPosPerU` | new | 472 | 12 | 3 | 2 | 1 | 0 | 0 | 2 | 0 | 1 |
| `ClassFormations.LayerHomTNPosPerUHomCoeff` | new | 246 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.LayerHomTNPosPerUHomTransition` | new | 167 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposResidualCSideOrdinarySquare` | new | 128 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposResidualCoeffIsoBridge` | new | 73 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposResidualNTRecon` | new | 895 | 18 | 9 | 7 | 2 | 3 | 0 | 1 | 0 | 2 |
| `ClassFormations.NakayamaTateProfiniteTarget` | new | 389 | 12 | 3 | 3 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ClassFormations.PontryaginColimitLimitGeneral` | new | 540 | 18 | 7 | 7 | 0 | 0 | 0 | 11 | 0 | 0 |
| `ClassFormations.PontryaginLimitColimit` | new | 811 | 12 | 8 | 7 | 1 | 0 | 0 | 5 | 0 | 2 |
| `ClassFormations.ReciprocityDomainBridge` | new | 261 | 6 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.ReciprocityInflGamma` | new | 454 | 12 | 4 | 4 | 0 | 0 | 0 | 1 | 1 | 1 |
| `ClassFormations.ReciprocityInflationBridge` | mod | 148 | 7 | 4 | 4 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.ReciprocityRecNaturality` | new | 219 | 4 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.ReciprocitySurjInflGamma` | new | 206 | 2 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.RelativeHomTN` | new | 217 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.RelativeHomTNPontryagin` | new | 182 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.RelativeTNFaithfulPontryagin` | new | 78 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.SeamKerDivisionLift` | main | 290 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.SeamPSylowAssembly` | main | 156 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.SeamPSylowAssemblyGen` | main | 386 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateDeltaZeroBoundaryPMap` | new | 825 | 12 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateDeltaZeroBoundaryPMapGen` | new | 808 | 12 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateDeltaZeroConcreteUnbounded` | new | 175 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateDeltaZeroPSylow` | main | 215 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactA''Unbounded` | main | 170 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactA'Unbounded` | main | 197 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESStatementPPart` | new | 353 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESStatementTwoSided` | main | 181 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.CodomainDualBridge` | new | 153 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.CoordinateAgreementPosThetaLayer` | new | 101 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.DualExactRow` | new | 128 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerCupCochainZero` | main | 316 | 8 | 4 | 4 | 0 | 0 | 0 | 3 | 0 | 0 |
| `Duality.FiniteLayerCupCochainZeroHomology` | mod | 220 | 5 | 5 | 5 | 0 | 1 | 0 | 1 | 0 | 0 |
| `Duality.FiniteLayerCupNegOne` | mod | 789 | 12 | 8 | 7 | 1 | 1 | 0 | 6 | 0 | 1 |
| `Duality.FiniteLayerCupTNAgreementPos` | main | 237 | 3 | 3 | 1 | 2 | 1 | 0 | 0 | 0 | 4 |
| `Duality.FiniteLayerDegOneCharCoord` | new | 217 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 1 |
| `Duality.FiniteLayerDegOneInvMapBridge` | main | 228 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 |
| `Duality.FiniteLayerDegOnePontryaginCoord` | new | 132 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.HomRepCokerTateVanish` | new | 106 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.HomRepPPartIsoDisc` | new | 357 | 13 | 7 | 7 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.HomRepPPartIsoProf` | main | 128 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PPrimaryReductionCapstone` | new | 357 | 12 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.PSylowDualExactRow` | new | 370 | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PairingCompatQuotient` | new | 130 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PrimaryComponentPackaging` | new | 217 | 6 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 0 |
| `Duality.PrimeToPTorsionPPartIsoDisc` | new | 202 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.PrimeToPTorsionPPartIsoProf` | new | 355 | 8 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.PrimeToPTorsionTateVanish` | new | 216 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TateFunctorialityContinuity` | new | 84 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TateLESDeltaRungOne` | main | 427 | 5 | 5 | 5 | 0 | 2 | 0 | 0 | 0 | 0 |
| `Duality.TateLESDeltaRungOneSquare` | new | 294 | 3 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Duality.TateLESDeltaRungPos` | new | 259 | 4 | 4 | 4 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Duality.TateLESDeltaRungPosSquare` | new | 184 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Duality.TateProfiniteOnePadicPrimaryBridge` | new | 198 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TopologicalDual` | new | 1306 | 40 | 23 | 23 | 0 | 0 | 0 | 12 | 0 | 0 |
| `Duality.TopologicalIsoPackaging` | new | 211 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TopologicalPairingSeamBridge` | new | 269 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TopologicalPairingSwappedBridge` | new | 295 | 7 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `FiniteReciprocity.InvTopGroupIso` | main | 211 | 6 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 1 |
| `FiniteReciprocity.InvTopGroupIsoZmodQZ` | main | 77 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `FiniteReciprocity.NakayamaPairingGroupIso` | new | 212 | 3 | 3 | 2 | 1 | 1 | 0 | 1 | 4 | 1 |
| `FiniteReciprocity.NaturalityGroupIsoReciprocity` | main | 161 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `FiniteReciprocity.NaturalityGroupIsoTnZeroDual` | main | 136 | 2 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatEvalDeltaDivisibleSeamLC` | main | 523 | 7 | 4 | 4 | 0 | 2 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.UNSurjHypProvider` | new | 202 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.InvGroupIso` | main | 201 | 3 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| **total** | | **28724** | **533** | **265** | **230** | **35** | **29** | **0** | **75** | **9** | **44** |

Seam totals (`seam_report.py`, before the §4 fix): 265 strict failures (49.7 % of 533), declared 35, hidden 230; 10 `:= rfl` API
lemmas excluded; buckets (all failures): ours 10, upstream 57, convention 159, unknown 29; hidden only: ours **0**, upstream 52,
convention 147, unknown 21. Top non-convention upstream constants: `ProfiniteGrp.ofFiniteGrp` ×16, `CategoryTheory.Iso.toLinearEquiv`
×7, `tateCohomologyFunctor` ×7, `PontryaginDual.instFunLikeCircle._aux_1` ×6, `Rep.quotientToInvariants…`.

Window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.CofinalLayerNakayamaTatePontryagin` | mod | 152 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.FiniteLayerDegOneTNPontryagin` | mod | 180 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteLayerPontryaginBridge` | mod | 59 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNat` | mod | 651 | 14 | 5 | 4 | 1 | 1 | 0 | 3 | 0 | 2 |
| `ClassFormations.FlexibilityNegOneCompatSquare` | mod | 368 | 7 | 5 | 5 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.GenuineHomFixedRepIso` | mod | 97 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.HomLayerDegreeOneCoeffTransport` | mod | 92 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ProfinitePSylowExact` | mod | 140 | 4 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.ProfinitePSylowMap` | mod | 62 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.ReciprocityLayerData` | mod | 179 | 3 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.ReciprocityLayerTransport` | mod | 173 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateDeltaZeroConcrete` | mod | 2499 | 51 | 35 | 35 | 0 | 2 | 0 | 7 | 0 | 0 |
| `ClassFormations.TateDeltaZeroConcreteGen` | mod | 1196 | 28 | 19 | 19 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESConnectingUnbounded` | mod | 292 | 9 | 5 | 5 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateProfiniteNegOneIsoQuot` | mod | 210 | 6 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.AlgDualPontryagin` | mod | 63 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.PrimaryComponent` | mod | 110 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.TopologicalPairing` | mod | 1757 | 42 | 16 | 15 | 1 | 4 | 0 | 11 | 1 | 1 |
| `FiniteReciprocity.Explicit` | mod | 3166 | 67 | 37 | 28 | 9 | 10 | 0 | 14 | 0 | 9 |
| `FiniteReciprocity.NaturalityGroupIso` | mod | 913 | 23 | 10 | 8 | 2 | 1 | 0 | 9 | 2 | 3 |
| `Foundations.CompleteResolutionComparisonExplicit` | mod | 720 | 34 | 12 | 11 | 1 | 0 | 0 | 0 | 3 | 1 |
| `Foundations.CompleteResolutionRestrictedLift` | mod | 698 | 27 | 15 | 15 | 0 | 0 | 0 | 6 | 0 | 0 |
| `Foundations.Corestriction` | mod | 1647 | 49 | 18 | 18 | 0 | 0 | 0 | 6 | 0 | 0 |
| `ProfiniteCohomology.CoinvariantsIndCorLayer` | mod | 296 | 6 | 2 | 2 | 0 | 1 | 0 | 2 | 3 | 0 |
| `ProfiniteCohomology.ContinuousInfResRecSES` | mod | 1228 | 33 | 8 | 5 | 3 | 1 | 0 | 13 | 0 | 3 |
| `ProfiniteCohomology.ContinuousInfResShiftLayerLeft` | mod | 603 | 13 | 6 | 6 | 0 | 0 | 0 | 8 | 0 | 0 |
| `ProfiniteCohomology.CorLayerCoeffTransportRep` | mod | 523 | 8 | 6 | 6 | 0 | 1 | 0 | 5 | 0 | 0 |
| `ProfiniteCohomology.HomologyIndIsoCoinf` | mod | 994 | 19 | 11 | 5 | 6 | 3 | 0 | 6 | 0 | 9 |
| `ProfiniteCohomology.HomologyMackeyCoinvariantsBridge` | mod | 220 | 5 | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| `ProfiniteCohomology.SeamPSylowForward` | mod | 419 | 8 | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 2 |
| `ProfiniteCohomology.TateCohomologyZero` | mod | 241 | 7 | 4 | 2 | 2 | 0 | 0 | 1 | 0 | 3 |
| `ProfiniteCohomology.TateCohomologyZeroNat` | mod | 341 | 14 | 8 | 6 | 2 | 0 | 0 | 2 | 0 | 2 |
| `ProfiniteCohomology.TateProfiniteGrpTransport` | mod | 134 | 4 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ProfiniteCup.SeamCtsEngineInputS` | mod | 658 | 22 | 9 | 5 | 4 | 0 | 0 | 4 | 0 | 4 |
| **total** | | **21081** | **519** | **250** | **214** | **36** | **24** | **0** | **111** | **9** | **43** |

## 6. Long proofs

Each chunk answered the three questions in its notes. Declarations in the 75 new files whose body exceeds 40 lines
(`.lake/fin/spans.py`, a line heuristic that also counts `letI`-telescope statements): 30; over 100 by the heuristic: 1 —
`CofinalLayerHomTNPosResidualCoeffClause.cofinalHomSidePosLayerReducedHomTransition_tateSquare`, whose proof proper is ~80 lines
(l. 247–328) with a "Length (~70 lines, rule 6)" comment above it: half is the load-bearing instance prelude; it names the general
`hconv` (Tate-functor map as a conjugate of `groupCohomology.map`) as the lemma to extract into `Foundations/TateGroupIso.lean`
once a second consumer lands (several later `ClassFormations` modules re-derive it). None over 200. `port-classformations-l59-1`
shrank `coeffClause` 66 → 6 lines by citing the previous theorem instead of restating it.

## 7. For the PR reviewer

1. The finalize's proof edit in `CofinalLayerHomTNPosResidualCoeffClause` (§4): a hidden `ours` seam behind a 1M-undecided row;
   the allow-probe evidence is in §4 and in the `tried` entry appended to `dashboard/definitions/CFT.ClassFormations.tateSurjInflation.json`.
2. The slab's `difficult` verdict `genuineResIhomFixedIso` and slab 17's `homLayerCoeffReductionIso` (§3): both cite the
   `toIntModule`/`hV2` diamond that `port-classformations-l50-2`'s explicit-instance idiom gets past; `port-slab-18-followup-1` re-tries them.
3. The two `pSylowRetraction` `T2Space` map rows (§2, merged with PR #37 but belonging to this slab's chunks): not retirements, a
   binder `omit`ted by the zero-warning pass.
4. The uncaptured `inv_top_naturality` row (§4): clean by the allow probe; no annotation needed (undeclared, Mathlib-only).
5. The inherited extras row `CoinvariantsIndCorLayer.quotientToCoinvariantsIndCorLayerIso_hom_mk` (§4): undecided by every probe at
   4M (heartbeat-bound, `maxRecDepth 8000` proof); its four `ours` names all have `api-lemma` verdicts. Not charged against either base.
6. Harvest (TechDebt §P18, §F45, Part II §8/§16/§20/§F44 sharpening): 53 tasks marked `harvested: port-slab-18-finalize`;
   `git diff --stat TechDebt.md`: +68/−6.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-18-seams.json <the 98 modules>` — 2026-10-07 02:58–03:21 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`).
* `seamcheck.py … --jobs 12 --upstream superset-ours … --out .lake/pr-extra-seams.json <34 window extras>` (in parallel, from 02:58).
* `PORT_GATE_BASE={port/cft,a11f88e2f} python3 scripts/port_gate_check.py seams <json> <files>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-18-seams.json --repo slab=.`
  (`dashboard/convention.json` has no `summary`, so it is not a valid `--mathlib` input).
* `python3 dashboard/tools/seam_allow_probe.py <Module> <decl> <recorded Mathlib constants>[,<CFT names>|,ALLCFT] 4000000` for the two
  §4 rows; `.lake/fin/allow_long.py` is the same script with the `ARG` message cut at 12000 characters instead of 400.
* After the fix: `seamcheck.py --cache none --jobs 4 --timeout 3600 --hb-recheck-units 40000000 --uncaptured-ours-check-units 1000000
  --out .lake/slab-18-recheck.json CFT.ClassFormations.CofinalLayerHomTNPosResidualCoeffClause`.
* `lake build` → `.lake/worker-build.log`, `.lake/worker-build2.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`, `.lake/gate2.log`;
  tables `.lake/fin/table.py`, `.lake/fin/static.py`, `.lake/fin/spans.py`; ledger `.lake/fin/ledger.py`.
