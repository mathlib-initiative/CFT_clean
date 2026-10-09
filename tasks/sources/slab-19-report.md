# Slab 19 report — 96 modules (levels 60–81)

Task `port-slab-19-finalize` (worktree_000705, base `de96f7b68`), 2026-10-09. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean change**: `CFT.ClassFormations.cofinalNonposCoeffTransportTate`
(`CofinalLayerHomTNNonposRecon`, a slab-18 module) is now `@[implicit_reducible]` (§4): the slab run left
`NakayamaTateNonposLayerNatural.cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul` uncaptured with
`blockours: HB-TIMEOUT` (undecided at 1M, so the gate passed it), and `port-classformations-l66-1` had already probed it at 4M:
**FAIL** at the definitional `simp only [cofinalNonposEL, …, cofinalNonposCoeffTransportTate, …] at happ ⊢` cast — a hidden `ours`
seam on the one untagged definition of that simp set, a `(tateCohomologyFunctor i).mapIso` wrapper with no verdict. The finalize
also files one non-blocking follow-up, `port-slab-19-followup-1` (§3, §4). **Status: complete.**

All **96 listed modules are present**. **PR base.** `git merge-base main HEAD` = `ea7e83f80` (the merge of PR #38, slab 18): the
`port/cft` → `main` window is `ea7e83f80..HEAD`. In it: **85 slab modules are new**, **7 are modified**
(`CofinalLayerCodomainBridge`, `CofinalLayerF2Collapse`, `CofinalLayerHomTNNonposDomain`, `CofinalLayerHomTNPosResidualASideMatch`,
`DeflationCupProjectionGenuineDecoupledBase`, `DeflationCupProjectionGenuineDecoupledRange`, `ResidualNTAsideTransport` — landed in
slab 18's window by early slab-19 chunks, then edited by later chunks / §F40 debt tasks), and **4 are already on `main`**
(`CofinalResidualQuotConjugation`, `NakayamaTateNonposResidualCollapse`, `ResidualReciprocityBridge`, `ResidualResClassInputs`).
The window also carries **98 extras**: 96 pre-existing files touched by slab-19 chunks (tags/API lemmas in their defining modules)
and by the §F40 debt batches, plus two new non-slab files (`Duality.SeamZeroPSylowComapRange`, slab-20 chunk
`port-duality-l82-2`, landed early; `ForMathlib/Topology/Algebra/ContinuousMonoidHom.lean`, `port-duality-l76-1`'s staged
`coe_mk`). `git diff --stat ea7e83f80 HEAD -- CFT/` (before this task): 190 files, +31313/−1553.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` (`.lake/worker-build.log`; after the tag `.lake/worker-build2.log`) | `Build completed successfully (5232 jobs)`, no warning |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`; after the tag `.lake/gate2.log`) | `GATE PASS (no changed Lean files)`; after the tag `GATE PASS` with `CofinalLayerHomTNNonposRecon` changed (rule 1 OK, rule 5 OK — 0 warnings, statements preserved —, rules 2–4 OK: `6 theorems; hidden ours 0; declared ours 0`); `SORRY GATE PASS: 0 licensed sorries (baseline 0), 0 tracked` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab (min) | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-19-seams.json <96 files>` | both bases: `529 theorems in 96 module(s); hidden ours 0; declared ours 11; mode attempt; hb-recheck OK 1, FAIL 1; uncaptured ours-blocked OK 16, HB-TIMEOUT 5` → **FAIL** on one row: `CoordinateAgreementNonpos.codomainDualBridge_thetaLeZeroCts_apply_layer` "missing for `ratCircleToRealCircle`" (§3: a min-mode artefact; the orchestrator's mode passes it) |
| rules 2–4, re-measured (superset-ours) | same over `.lake/slab-19-recheck.json` (the 5 slab modules naming the tagged def + `CoordinateAgreementNonpos`, after the tag, `--upstream superset-ours`) | both bases: `13 theorems in 6 module(s); hidden ours 0; declared ours 0; hb-recheck OK 1; uncaptured ours-blocked HB-TIMEOUT 3` → `rules 2-4 OK` (the 3 rows are decided by probes, §4) |
| rules 2–4, window extras | same over `.lake/pr-extra-seams.json` (98 files, `--upstream superset-ours`) | both bases: `1357 theorems in 98 module(s); hidden ours 0; declared ours 5; mode attempt; hb-recheck OK 6, FAIL 2; uncaptured ours-blocked OK 15, HB-TIMEOUT 4` → `rules 2-4 OK` (§4); the tag made `CofinalLayerHomTNNonposRecon` a 99th window file, measured by the gate (`6 theorems; hidden ours 0; declared ours 0`) |
| rule 1 | `PORT_GATE_BASE=ea7e83f80 python3 scripts/port_gate_check.py global-options <190 window files>` | `rule 1 OK: no file-level options added in 190 file(s) (10 inherited line(s) in pre-existing files)` |
| statements | `PORT_GATE_BASE=ea7e83f80 python3 scripts/port_gate_check.py sigdiff port-source <85 new slab + 2 new extras>`; `… sigdiff ea7e83f80 <103 modified>` | `rule 5 OK` in 87 and 103 files; no reshaped statement printed; one new ForMathlib staging module (no source); one moved private helper (`spanToZmultiples_eq_qModAddCircleEquiv`, now public in `Duality.FiniteLayerDegOneInvMapBridge`) |
| slab-level ledger check | every declared row naming an `ours` constant against `dashboard/definitions/` (`.lake/fin/ledger.py`), plus every `construction` annotation's `needs` | **PASS** after §3/§4: the 11 captured declared `ours` rows cite verdict files except the min-mode-only `ratCircleToRealCircle` (§3); the 29 `construction` annotations' 25 distinct `needs` all have verdicts; the 23 uncaptured declared rows are judged by their annotations and chunk probes (§3) |

## 2. What is in the slab

* **96 modules**, 33.2 kloc, by 35 chunk tasks (`port-classformations-l60..l74-*`, `port-duality-l66..l81-*`) and two children
  (`port-classformations-l63-1-1`, `port-duality-l71-1-1`). New against `main`: 85 modules (largest: `CofinalLayerHomTNNonposResidualPrimalMatch`
  1164 lines, `…HfixCFreeReconcile` 1115, `…PrimalMatchGenuine` 906).
* **Reshaped statements: 0.** No slab module is in `reshaped_modules.json`; `git diff ea7e83f80 HEAD -- tasks/sources/retirement_map.json
  tasks/sources/reshaped_modules.json` is empty.
* **Retirement map: 0 rows in the window.** (`port-classformations-l60-1`'s whole-application `@tateCohomology … (Fintype.ofFinite G)`
  row is the slab's only map idiom; it merged with PR #38.)
* **Ledger.** 146 verdict files name a slab-19 chunk: **88 `tagged`, 52 `api-lemma`, 5 `restructured`, 1 `difficult`** (+1 `tagged`
  by this finalize). The harvest window's 150 tasks own 197 (101 / 82 / 11 / 3). Ledger-wide: 2585 verdicts (1938 tagged, 581 api-lemma,
  39 restructured, 27 difficult, 0 deferred).
* **Window extras** (§5): against `ea7e83f80`, comments stripped (`.lake/fin/static.py`): `set_option … in` 188 → 86, `erw` 54 → 22,
  `implicit_reducible` 185 → 209 — the §F40 debt batches of this window. In the slab: `implicit_reducible` 71, `erw` 13, `set_option … in` 70.
* **Gate/tool commits in the window** (`git log ea7e83f80..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): none.

## 3. Declared rows and their verdicts (rule 3)

The slab has 49 declared rows (85 annotations on slab modules: 49 `upstream`, 29 `construction`, 7 `perf`). In min mode **34 name
`ours` constants**, 11 of them captured (the gate's `declared ours 11`):

| row | definitions (verdict) |
|---|---|
| `CofinalLayerF2DomainCoeff.ihomPreIso_trivialFixedZrep_symm_comp_coeffModuleTateHomMap` | `layerQuotientInvariantsLinearEquiv`, `layerQuotientInvariantsIso`, `trivialQuotInvIso` (api-lemma) |
| `CofinalLayerHomTNPosResidualASideMatch.cofinalHomSidePosLayerResidualASidePrimalMatchPRE`, `NakayamaTateNonposResidualCollapse.cofinalResidualLayer_collapse`, `ResidualInflationHgamma.residualInflationForwardHgammaClassId` | `layerQuotientInvariantsLinearEquiv`, `layerQuotientInvariantsIso` (api-lemma) |
| `ResidualInflationHgamma.residualInflationHgammaPsi_hom` | the same + `residualCoeffReconLinearEquiv`, `residualCoeffReconIso` (api-lemma) |
| `CofinalLayerHomTNPosResidualASideMatch.tateCP_symm_hom_eq` | `reverseCoeff` (**difficult**) |
| `Reciprocity.nakayamaTateProfiniteNonpos_apply` | `nakayamaTateProfiniteNonpos` (api-lemma) |
| `ReciprocityNakayama.layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge` | `trivialQuotInvIso` (api-lemma) |
| `Duality.FiniteLayerPairingReconcile{Nonpos,Pos}.finiteLayerDualityPairing(₂)_eq_spanZmodInvTop` | `IsFundamentalClass` (api-lemma) |
| `Duality.CoordinateAgreementNonpos.codomainDualBridge_thetaLeZeroCts_apply_layer` | min mode: `zmodQZTorsionEquiv`, `tensorCoeff`, `invTop` (api-lemma), **`ratCircleToRealCircle` (no verdict)** |

**The one rule-3 failure is a min-mode artefact.** `codomainDualBridge_thetaLeZeroCts_apply_layer` carries an `upstream` annotation
(`port-duality-l71-1`) whose note records that the orchestrator's `--upstream superset-ours` measurement passes the block-all-ours
check (`needs_ours []`). Re-measured here after the tag in that mode (`.lake/slab-19-recheck.json`): `declared ours 0`, `rules 2-4 OK`
against both bases. `port-duality-l71-1`'s lessons (and its review) settled the case: min's leave-one-out is non-monotone, the
orchestrator's mode decides, and a `difficult` record for the min-mode names was rejected. No verdict is written for
`ratCircleToRealCircle`; nothing to fix.

The 23 uncaptured declared rows: 17 `construction`/`upstream` rows whose annotations name only verdicted definitions (the
`construction` annotations' 25 distinct `needs` all have verdict files); `GeneralBijectivityPosPrimaryDeltaSquareLHS.ladderMapG2Pos_core`'s
superset also names verdict-less `profiniteCupSwapped`, `invG`, `thetaGeTwoPrimaryMap`, but `port-duality-l81-1` showed with
`--assume CFT.Duality.eTgtRaised` + the ours-blocked check OK that only `eTgtRaised` (verdict `restructured`) is load-bearing. 5 are
**perf**-declared (a port-source heartbeat/recursion marker), which the gate never ours-checks (TechDebt §20, sharpened here):
`cofinalPosLayerTransitionNaturality` (OK at 4M, `-l66-1`), `cofinalNonposASideTransportRecon` (FAIL → tag
`cofinalNonposGenuineAInputTransport` → OK at 4M, `-l66-1`), `cofinalNonposLayerResidualNTEquiv_naturality` (OK, `-l65-1`),
`cofinalHomSidePosLayerRelativeNTEquiv_naturality` (OK at 4M, `-l65-1`) and `cofinalNonposRelativeNTFactor_naturality` (FAIL →
tag `cofinalNonposGenuineCoeffDescent` → undecided at 4M after 3407 s, `-l67-1`; re-probed here, §4).

**The window's `difficult` verdicts** (complete records; non-blocking finding): `reverseCoeff` (`-l61-1`; the reason names its own
fix, a `_trans` lemma with an explicit `res`-composition iso), `finiteHeartADeflation` (`port-debt-…-cofinallayerhomtnposresidualasidematch-1`;
statement-side `(tateCohomologyFunctor n).obj X` vs `tateCohomology X n` carrier — the same day
`port-debt-…-nakayamatatenonposresidualasideleg-1` removed exactly such a need, `pontryaginDualLayerCongr`, with a whole-side
evaluation lemma), and `homFixedRepIsoOfSubgroup` (re-cited by `…-cofinallayerhomtnnonposdomain-1`; statement-level `Rep.ihom`/`ihom`
mismatch, out of scope as in report-18). **`port-slab-19-followup-1`** (open, `depends_on: []`) re-spends the first two with those idioms.

## 4. Hidden and uncaptured rows

* **48 uncaptured rows** (`seamcheck` min run): 27 declared (23 of them name `ours` constants, §3) and 21 undeclared. seamcheck's in-run
  ours-blocked check (1M units) ran on all 21: **16 OK**, **5 HB-TIMEOUT** (undecided; `port_gate_check.py` lists them and passes).
  Decisions:
  - **`NakayamaTateNonposLayerNatural.cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul` — a hidden `ours` seam, now
    removed.** `port-classformations-l66-1` had probed it at 4M (FAIL, 1525 s) at the cast of the definitional
    `simp only [cofinalNonposEL, cofinalLayerCoeffEquiv_eq_mapIso, cofinalNonposReducedHomTransition, cofinalNonposReductionFactor,
    cofinalNonposHomTransition, cofinalNonposCoeffTransportTate, finiteHeartHomDeflationMul, residualNonposHomCoeffRecon] at happ ⊢`;
    every definition of that set is `@[implicit_reducible]` except `cofinalNonposCoeffTransportTate` (`CofinalLayerHomTNNonposRecon`,
    `(tateCohomologyFunctor i).mapIso (cofinalNonposCoeffTransport …)`, no verdict) — l66-1 named it "the next candidate for a tag
    (follow-up for the slab-19 debt sweep)" and no task picked it up. The finalize tagged it (a transparent wrapper: one `mapIso` of a
    `Rep` iso; verdict file `dashboard/definitions/CFT.ClassFormations.cofinalNonposCoeffTransportTate.json`); 76 dependents rebuilt,
    full build green; `PROBE_TAG=nt BLOCK_UNITS=4000000 seam_blockours_probe.py …` → **OK** (1549 s). No proof text changed.
  - `CofinalLayerHomTNNonposCoeffClause.…_hfixCFree` and `CofinalLayerHomTNNonposGenuineCoeffClause.…_eq_finiteHeartHomDeflationGenuineMul`:
    decided **OK** at 4M by `port-classformations-l66-1` (1723 s / 1517 s; the tag here can only help); still HB-TIMEOUT at 1M in
    `.lake/slab-19-recheck.json`.
  - `Reciprocity.recLayer_compatible` — **undecided, inherited.** `Reciprocity` is on `main`; the window touched it only with
    `port-classformations-l72-1`'s tag (the theorem text is unchanged). The stored-term allow probe with its 241 recorded Mathlib
    constants hits the 4M heartbeat limit at `whnf` (196 s) — a timeout, not a FAIL; `BLOCK_UNITS=6000000 seam_blockours_probe.py`
    had not finished after 45 min when this report was written. Not charged against either base.
  - `Duality.FiniteLayerPairingReconcilePos.finiteLayerDualityPairing₂_eq_cofinalHomSidePos` (new module) — **undecided.**
    `port-duality-l68-1` recorded it FAIL before its `hnat` repoint and HB-TIMEOUT after. The allow probe fails both with the 180
    recorded Mathlib constants and with `ALLCFT` added, at the same `ARG ModuleCat.comp_apply …` step (111 s each): the
    recorded set lacks a Mathlib constant (the row is uncaptured), so the stored-term probe cannot decide; the 6M ours-blocked
    probe had not finished after 45 min. Handed to `port-slab-19-followup-1` (item 3).
* `cofinalNonposRelativeNTFactor_naturality` (perf-declared, §3): `port-classformations-l67-1` fixed its 4M FAIL with the tag on
  `cofinalNonposGenuineCoeffDescent`, then the re-probe ran out of budget (3407 s) and the chunk asked this finalize to re-probe
  at 20M. The allow probe fails with the recorded constants, with `Function.Injective` added and with `ALLCFT` (`ARG fun r hr x y h =>
  zsmul_right_injective …` — a `Rep.hV2`/`Int.cast_smul_eq_zsmul` instance step, Mathlib convention; 146 s each): not decidable by
  the stored-term probe either; the 20M ours-blocked probe had not finished after 45 min. Handed to `port-slab-19-followup-1` (item 3).
* No hidden captured row names an `ours` constant (`hidden ours 0` against both bases; `seam_report.py`: hidden buckets ours 0,
  upstream 71, convention 111, unknown 20). One `hb-recheck` FAIL at 40M (`FiniteLayerPairingReconcileSlotsPos.cofinalPosHomSlotReconcile`)
  is captured with `needs_ours []` (Mathlib-only).
* Extras (`.lake/pr-extra-seams.json`, superset-ours): `hidden ours 0; declared ours 5` (all cite verdict files: rules 2–4 OK against
  both bases). Four `blockours: HB-TIMEOUT` rows, all inherited and untouched by the window's edits:
  `TopologicalPairing.apexIso_hom_tateProfiniteι` (decided clean by report-17 §4's allow probe), `CoinvariantsIndCorLayer.quotientToCoinvariantsIndCorLayerIso_hom_mk`
  (undecided by every probe at 4M, report-18 §4), `MixedTargetCocone.mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap` and
  `TateLES.tateProfiniteLES_exact₂` (listed as pre-existing undecided by `port-debt-profinitecohomology-mixedtargetcocone-1` /
  `…-tateles-1`). Not charged against either base.

## 5. Per-module measurements

Slab (`.lake/slab-19-seams.json`, `--upstream min`; measured before the §4 tag). `where`: `new` = new in this PR, `mod` = on `main`
and modified, `main` = unchanged on `main`. `erw` and `set_option … in` count occurrences outside comments (`.lake/fin/static.py`).

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.CofinalLayerCodomainBridge` | mod | 253 | 6 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.CofinalLayerCodomainBridgeCompat` | new | 175 | 1 | 1 | 1 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.CofinalLayerF2Bridged` | new | 176 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerF2Collapse` | mod | 217 | 7 | 0 | 0 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ClassFormations.CofinalLayerF2DomainCoeff` | new | 233 | 2 | 2 | 1 | 1 | 0 | 0 | 1 | 0 | 2 |
| `ClassFormations.CofinalLayerF2ResidualCore` | new | 281 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposASideTransportRecon` | new | 340 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 2 |
| `ClassFormations.CofinalLayerHomTNNonposApply` | new | 227 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposCoeffClause` | new | 177 | 1 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposDomain` | mod | 646 | 6 | 4 | 3 | 1 | 1 | 0 | 5 | 2 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposGenuineCoeffClause` | new | 194 | 1 | 1 | 1 | 0 | 1 | 0 | 1 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposRelativeNTNatural` | new | 253 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposResidualNTNatural` | new | 331 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatch` | new | 1163 | 12 | 9 | 5 | 4 | 4 | 0 | 5 | 0 | 4 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchGenuine` | new | 905 | 6 | 5 | 1 | 4 | 4 | 0 | 3 | 0 | 4 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFree` | new | 400 | 3 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeBridge` | new | 311 | 5 | 2 | 1 | 1 | 0 | 0 | 2 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeDefs` | new | 480 | 7 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 2 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeReconcile` | new | 1114 | 17 | 12 | 10 | 2 | 2 | 0 | 1 | 0 | 2 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeStepA` | new | 195 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposStepBAssembly` | new | 142 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposStepBCodomain` | new | 384 | 2 | 2 | 1 | 1 | 2 | 0 | 0 | 1 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposStepBDomain` | new | 208 | 3 | 2 | 1 | 1 | 2 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNNonposStepC` | new | 367 | 6 | 5 | 3 | 2 | 1 | 0 | 0 | 4 | 2 |
| `ClassFormations.CofinalLayerHomTNPosApply` | new | 249 | 4 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPosRelativeNTNatural` | new | 246 | 2 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNPosResidualASideMatch` | mod | 918 | 13 | 8 | 3 | 5 | 3 | 0 | 3 | 0 | 5 |
| `ClassFormations.CofinalLayerHomTNPosResidualCoeffTransportFactor` | new | 132 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNPosResidualNTNatural` | new | 389 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalNonposGenuineGammaRel` | new | 290 | 3 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 3 |
| `ClassFormations.CofinalPosLayerTransitionNaturality` | new | 130 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.CofinalResidualQuotConjugation` | main | 72 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionGenuineDecoupledBase` | mod | 499 | 12 | 4 | 4 | 0 | 0 | 0 | 0 | 3 | 1 |
| `ClassFormations.DeflationCupProjectionGenuineDecoupledRange` | mod | 1072 | 15 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineCup` | new | 191 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineNat` | new | 434 | 5 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.NakayamaTateNonposGenuineASideClause` | new | 117 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposLayerNatural` | new | 598 | 5 | 3 | 3 | 0 | 1 | 0 | 7 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposLayerResidualNTEquiv` | new | 404 | 3 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.NakayamaTateNonposLimitLeg` | new | 236 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposLimitLegConeLeg` | new | 139 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposResidualASideLeg` | new | 487 | 10 | 3 | 2 | 1 | 1 | 0 | 1 | 0 | 2 |
| `ClassFormations.NakayamaTateNonposResidualASideReconcile` | new | 245 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTateNonposResidualCollapse` | main | 234 | 3 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.NakayamaTateNonposResidualHgamma` | new | 291 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NakayamaTatePosColimitLeg` | new | 249 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.NakayamaTatePosLayerConeLeg` | new | 198 | 1 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.Reciprocity` | new | 1213 | 24 | 10 | 9 | 1 | 1 | 0 | 4 | 0 | 1 |
| `ClassFormations.ReciprocityNakayama` | new | 334 | 6 | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.ResidualInflationHgamma` | new | 728 | 11 | 6 | 4 | 2 | 0 | 0 | 1 | 0 | 9 |
| `ClassFormations.ResidualNTAsideTransport` | mod | 231 | 3 | 3 | 1 | 2 | 1 | 0 | 1 | 0 | 2 |
| `ClassFormations.ResidualReciprocityBridge` | main | 106 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualResClassInputs` | main | 187 | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualTateSurjInflationTransport` | new | 180 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.TateLESDeltaRung` | new | 388 | 9 | 6 | 5 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.TateLESFiveLemmaPackage` | new | 874 | 44 | 5 | 5 | 0 | 2 | 0 | 9 | 0 | 0 |
| `ClassFormations.TerminalSegmentCorrected` | new | 155 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.Abstract` | new | 450 | 6 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.CoordinateAgreementNonpos` | new | 165 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Duality.CoordinateAgreementPos` | new | 152 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.CoordinateAgreementPosLayerSurj` | new | 90 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.CoordinateAgreementPosRHSLayer` | new | 176 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Duality.EvalCupModuleCompatPosSwapped` | new | 183 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerPairingReconcileHomSlotNonpos` | new | 208 | 3 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Duality.FiniteLayerPairingReconcileNonpos` | new | 314 | 4 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Duality.FiniteLayerPairingReconcilePos` | new | 507 | 5 | 5 | 4 | 1 | 3 | 0 | 0 | 0 | 1 |
| `Duality.FiniteLayerPairingReconcileSlotsPos` | new | 164 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerPairingResidualCollapseNonpos` | new | 367 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `Duality.FreeBijectivityNonpos` | new | 158 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FreeBijectivityOne` | new | 259 | 6 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.FreeBijectivityOnePrimary` | new | 283 | 5 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FreeBijectivityPos` | new | 107 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityLadder` | new | 625 | 16 | 5 | 5 | 0 | 0 | 0 | 4 | 0 | 0 |
| `Duality.GeneralBijectivityNonpos` | new | 253 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityNonposPrimary` | new | 737 | 25 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityNonposPrimarySquares` | new | 266 | 11 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimary` | new | 303 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryLowerRow` | new | 311 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryRows` | new | 222 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosBoundary` | new | 246 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosDualSES` | new | 298 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimary` | new | 1157 | 21 | 6 | 6 | 0 | 0 | 0 | 9 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimaryDeltaF2` | new | 218 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimaryDeltaSquareLHS` | new | 237 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Duality.GeneralBijectivityPosPrimaryDeltaTransport` | new | 70 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimarySquares` | new | 131 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityRows` | new | 328 | 19 | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PSylowANegExactRow` | new | 395 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PSylowDualFunctionExactRows` | new | 240 | 5 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PosFunctorialitySquares` | new | 349 | 5 | 4 | 4 | 0 | 1 | 0 | 0 | 2 | 0 |
| `Duality.PrimaryComponentOneIso` | new | 297 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.SeamConnectingPrimary` | new | 197 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.SeamRangePrimary` | new | 404 | 9 | 9 | 7 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Duality.SeamZeroDeltaLadderRung` | new | 277 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.SeamZeroPSylowComapCtsMap` | new | 261 | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TargetDualIdentificationPos` | new | 415 | 6 | 5 | 5 | 0 | 0 | 0 | 3 | 0 | 0 |
| **total** | | **33208** | **529** | **262** | **213** | **49** | **48** | **0** | **71** | **13** | **70** |

Seam totals (`seam_report.py`, before the §4 tag): 262 strict failures (49.5 % of 529), declared 49, hidden 213; 13 `:= rfl` API
lemmas excluded; buckets (all failures): ours 10, upstream 75, convention 118, unknown 46; hidden only: ours **0**, upstream 71,
convention 111, unknown 20. Top `ours` definitions in failing rows: `layerQuotientInvariantsLinearEquiv` ×5, `layerQuotientInvariantsIso` ×5
(both api-lemma, declared rows), `IsFundamentalClass` ×2. Top non-convention upstream constants: `ProfiniteGrp.ofFiniteGrp` ×29,
`Representation.subrepresentation` ×8, `Rep.quotientToInvariantsFunctor` ×8, `PontryaginDual.instFunLikeCircle._aux_1` ×6,
`CategoryTheory.Iso.toLinearEquiv` ×6.

Window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`; static columns read after the §4 tag):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.CofinalLayerHomTNNonposCoeffTransportMor` | mod | 123 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposRecon` | mod | 266 | 6 | 3 | 3 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport` | mod | 344 | 7 | 6 | 6 | 0 | 0 | 0 | 5 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNPosResidualNTRecon` | mod | 443 | 7 | 3 | 3 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionGenuine` | mod | 193 | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.DeflationCupProjectionNegOne` | mod | 539 | 11 | 7 | 5 | 2 | 1 | 0 | 1 | 0 | 2 |
| `ClassFormations.DeflationCupProjectionNegSucc` | mod | 681 | 14 | 8 | 6 | 2 | 1 | 0 | 0 | 0 | 3 |
| `ClassFormations.DeflationSurjNegCochain` | mod | 293 | 5 | 5 | 3 | 2 | 0 | 0 | 1 | 0 | 2 |
| `ClassFormations.DeflationTermCompact` | mod | 1139 | 37 | 12 | 10 | 2 | 0 | 0 | 2 | 0 | 3 |
| `ClassFormations.DegreeZeroFlexibilityResidualLiftWellDefFibre` | mod | 485 | 13 | 3 | 2 | 1 | 0 | 0 | 3 | 0 | 1 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine` | mod | 146 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon` | mod | 286 | 7 | 5 | 5 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.GenuineCSlotCollapse` | mod | 355 | 5 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.LayerHomTNNatural` | mod | 185 | 5 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.PontryaginLimitColimit` | mod | 823 | 13 | 8 | 7 | 1 | 0 | 0 | 5 | 0 | 2 |
| `ClassFormations.RestrictedDeflationNeg` | mod | 1589 | 38 | 16 | 9 | 7 | 0 | 0 | 15 | 0 | 7 |
| `ClassFormations.TateLESStatement` | mod | 878 | 14 | 0 | 0 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ClassFormations.TateProfiniteTopologyLC` | mod | 355 | 10 | 3 | 3 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.WholeLayerHomologyCompact` | mod | 1812 | 50 | 26 | 26 | 0 | 0 | 0 | 5 | 0 | 0 |
| `Cup.ChangeOfGroup` | mod | 234 | 12 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Cup.Cohomology` | mod | 1281 | 44 | 22 | 22 | 0 | 2 | 0 | 3 | 0 | 1 |
| `Cup.Diagonal` | mod | 1566 | 55 | 32 | 32 | 0 | 2 | 0 | 1 | 0 | 0 |
| `Cup.DiagonalChainPlusMinusBoundary` | mod | 345 | 8 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Cup.DiagonalNegNeg` | mod | 697 | 21 | 11 | 11 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Cup.DiagonalSeamSubstrate` | mod | 343 | 9 | 7 | 7 | 0 | 0 | 0 | 0 | 1 | 0 |
| `Cup.TateConnectingCochain` | mod | 721 | 22 | 16 | 15 | 1 | 0 | 0 | 1 | 0 | 1 |
| `Cup.TateNegChainRepr` | mod | 299 | 8 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Duality.DeflationChainMapNeg` | mod | 220 | 3 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.FiniteLayerCupNegMap` | mod | 556 | 11 | 7 | 6 | 1 | 1 | 0 | 4 | 0 | 1 |
| `Duality.FiniteLayerDegOneCharCoord` | mod | 210 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 1 |
| `Duality.FiniteLayerDegOneInvMapBridge` | mod | 241 | 7 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 |
| `Duality.HomRepProfiniteTopologyLC` | mod | 199 | 6 | 3 | 3 | 0 | 2 | 0 | 1 | 0 | 0 |
| `Duality.SeamZeroPSylowComapRange` | new | 232 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TateLESDeltaRungOneSquare` | mod | 298 | 3 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Duality.TateNegHomologyIsoSc` | mod | 243 | 7 | 6 | 6 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Duality.TopologicalPairing` | mod | 1767 | 44 | 17 | 17 | 0 | 4 | 0 | 11 | 0 | 0 |
| `FiniteReciprocity.NakayamaPairingGroupIso` | mod | 265 | 7 | 7 | 7 | 0 | 0 | 0 | 1 | 0 | 0 |
| `FiniteReciprocity.Naturality` | mod | 1069 | 29 | 16 | 16 | 0 | 1 | 0 | 7 | 0 | 0 |
| `ForMathlib` | mod | 31 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ForMathlib.Topology.Algebra.ContinuousMonoidHom` | new | 26 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.CompleteResolutionComparison` | mod | 1420 | 27 | 12 | 12 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Foundations.CompleteResolutionSeam` | mod | 241 | 7 | 6 | 6 | 0 | 1 | 0 | 5 | 0 | 0 |
| `Foundations.CompleteResolutionSeamNorm` | mod | 171 | 7 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Foundations.ContinuousExtensionClass` | mod | 767 | 17 | 10 | 10 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Foundations.CorestrictionShapiroCochain` | mod | 221 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.CorestrictionTransfer` | mod | 433 | 15 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 1 |
| `Foundations.DoubleCoset` | mod | 581 | 14 | 7 | 7 | 0 | 0 | 0 | 3 | 0 | 0 |
| `Foundations.ExtensionClassification` | mod | 1740 | 78 | 26 | 26 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Foundations.FiniteRepZeroModelCochain` | mod | 169 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.FiniteRepZeroModelTate` | mod | 354 | 16 | 9 | 9 | 0 | 0 | 0 | 2 | 0 | 0 |
| `Foundations.HomologyGroupIso` | mod | 290 | 11 | 4 | 4 | 0 | 0 | 0 | 4 | 0 | 0 |
| `Foundations.HomologyIsoOpRestrictedStandardSeam` | mod | 127 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.ShapiroNaturalityCore` | mod | 314 | 9 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.ShapiroResidual` | mod | 277 | 3 | 3 | 1 | 2 | 0 | 0 | 0 | 1 | 2 |
| `Foundations.ShapiroRestrictedHomConnectData` | mod | 182 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.ShapiroStdBarReshape` | mod | 192 | 5 | 4 | 1 | 3 | 0 | 0 | 0 | 0 | 3 |
| `Foundations.ShapiroThetaStdPresentation` | mod | 555 | 15 | 13 | 11 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Foundations.ShapiroUnitBridge` | mod | 167 | 6 | 5 | 3 | 2 | 0 | 0 | 1 | 0 | 2 |
| `Foundations.TateConnectingReprNegGeneral` | mod | 736 | 26 | 7 | 7 | 0 | 1 | 0 | 2 | 0 | 0 |
| `Foundations.TateGroupIso` | mod | 937 | 31 | 18 | 15 | 3 | 0 | 0 | 8 | 3 | 3 |
| `ProfiniteCohomology.Abelianization` | mod | 598 | 28 | 10 | 10 | 0 | 0 | 0 | 8 | 0 | 0 |
| `ProfiniteCohomology.CoeffNormCoindBridge` | mod | 254 | 7 | 4 | 3 | 1 | 2 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.CoinvariantsIndCorLayer` | mod | 282 | 6 | 2 | 2 | 0 | 1 | 0 | 2 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResInflationIntertwine` | mod | 362 | 6 | 4 | 3 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.ContinuousInfResRecColimGeneric` | mod | 492 | 8 | 4 | 3 | 1 | 1 | 0 | 3 | 0 | 1 |
| `ProfiniteCohomology.ContinuousInfResRecSESGeneric` | mod | 623 | 12 | 2 | 1 | 1 | 1 | 0 | 8 | 0 | 2 |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConjIntrinsic` | mod | 894 | 21 | 9 | 9 | 0 | 0 | 0 | 7 | 1 | 0 |
| `ProfiniteCohomology.CorestrictionLimit` | mod | 786 | 19 | 12 | 12 | 0 | 0 | 0 | 5 | 0 | 0 |
| `ProfiniteCohomology.DeflationCompatiblePair` | mod | 414 | 9 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.FiniteGroupCohomology` | mod | 514 | 9 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.HMinusTwoAbelianization` | mod | 193 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.HomologyColimit` | mod | 386 | 11 | 7 | 7 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.HomologyDoubleCoset` | mod | 549 | 15 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.HomologyDualityChainIso` | mod | 918 | 18 | 6 | 6 | 0 | 0 | 0 | 6 | 0 | 0 |
| `ProfiniteCohomology.HomologyRestrictionDelta` | mod | 357 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPushMid` | mod | 250 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.HomologyRestrictionShapiroDesc` | mod | 2482 | 82 | 37 | 24 | 13 | 5 | 0 | 10 | 13 | 19 |
| `ProfiniteCohomology.LayerAgreementDelta` | mod | 578 | 16 | 9 | 7 | 2 | 2 | 0 | 2 | 0 | 2 |
| `ProfiniteCohomology.LayerTransportColimHomology` | mod | 672 | 18 | 10 | 10 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ProfiniteCohomology.MixedTargetCocone` | mod | 957 | 19 | 12 | 10 | 2 | 1 | 0 | 11 | 0 | 2 |
| `ProfiniteCohomology.PontryaginColimitLimit` | mod | 484 | 18 | 4 | 4 | 0 | 0 | 0 | 9 | 0 | 0 |
| `ProfiniteCohomology.SeamStabBridge` | mod | 241 | 3 | 3 | 1 | 2 | 0 | 0 | 1 | 0 | 2 |
| `ProfiniteCohomology.TateCohomologyZero` | mod | 246 | 7 | 4 | 2 | 2 | 0 | 0 | 1 | 0 | 2 |
| `ProfiniteCohomology.TateCorLayerBridgeCollapse` | mod | 493 | 8 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.TateDeltaDeflationNegOne` | mod | 177 | 6 | 4 | 4 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateLES` | mod | 2049 | 46 | 20 | 18 | 2 | 3 | 0 | 6 | 0 | 2 |
| `ProfiniteCohomology.TateNegOneNaturality` | mod | 205 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateNegOneShapiroCrux` | mod | 277 | 7 | 4 | 3 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.TatePositiveExact` | mod | 512 | 12 | 8 | 6 | 2 | 0 | 0 | 4 | 2 | 2 |
| `ProfiniteCohomology.TateSeamH1ChangeOfGroup` | mod | 212 | 6 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCup.CompatDeflLayerBotRelabel` | mod | 748 | 24 | 9 | 9 | 0 | 0 | 0 | 5 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2PosConn` | mod | 177 | 3 | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.CompatLayerDeltaBothSeamPosLC` | mod | 326 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.LayerCupToDiagonal` | mod | 195 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.LayerEvalPairingBridgeSwappedAlpha` | mod | 182 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.SeamCtsEngineInputT` | mod | 409 | 7 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.TateNegOnePresentation` | mod | 230 | 5 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Triviality.HomTensor` | mod | 744 | 25 | 7 | 7 | 0 | 1 | 0 | 0 | 0 | 0 |
| **total** | | **52120** | **1357** | **668** | **596** | **72** | **40** | **0** | **210** | **22** | **86** |

## 6. Long proofs

Each chunk answered the three questions in its notes. Declarations in the 85 new files whose proof body exceeds 40 lines
(`.lake/fin/spans.py`: from the statement-closing `:= by` to the next declaration): **60**; over 100: **15**, every one with a
three-questions comment (checked by hand); **none over 200**. The longest: `CofinalLayerHomTNPosResidualNTNatural.cofinalHomSidePosLayerResidualNTEquiv_naturality`
(185 lines incl. comments; ~30 lines re-enter the statement's double-quotient instances, ~110 are explicit double-fixed coefficient
terms the unifier cannot recover; the comment names a bundled "residual layer" structure as the construction fix, out of port scope),
`NakayamaTateNonposLayerResidualNTEquiv.cofinalNonposLayerResidualNTEquiv_naturality` (163), `Duality.GeneralBijectivityNonpos.thetaLeZeroCts_bijective`
(147, pure assembly of extracted ladder lemmas). Extraction did happen: `module_finite_fixedRep`/`module_free_fixedRep` (public in
`CofinalLayerHomTNPosResidualASideMatch`) cut four cofinal proofs by 25–70 lines (`-l65-1`, `-l66-1`, `-l67-1`), and `-l70-1` moved a
shared cofiltered-density argument into an Abelianization lemma. The cofinal residual family's recurring cost is the statement's
`letI`/`haveI` telescope re-entered in every proof (term-mode `letI` inlines its value, so the intro'd goal has no instance
binders to reuse — `port-classformations-l65-2`): the reviewer may want a follow-up that bundles it; no chunk filed one.

## 7. For the PR reviewer

1. The finalize's tag on `cofinalNonposCoeffTransportTate` (§4): a hidden `ours` seam behind a 1M-undecided row that a chunk had
   probed FAIL at 4M and handed on; evidence in the new verdict file.
2. The min-mode rule-3 failure on `CoordinateAgreementNonpos.codomainDualBridge_thetaLeZeroCts_apply_layer` (§3): the orchestrator's
   `superset-ours` mode passes it; no verdict written for `ratCircleToRealCircle` (precedent `port-duality-l71-1`).
3. The undecided rows (§4): `recLayer_compatible` (inherited) and two new-module rows, `finiteLayerDualityPairing₂_eq_cofinalHomSidePos` and the perf-declared `cofinalNonposRelativeNTFactor_naturality`, stay undecided after 45-minute probes (stored-term allow probes inconclusive); `port-slab-19-followup-1` item 3 runs the long ours-blocked probes. The gate treats all three as not charged, as it did on the chunks.
4. The window's `difficult` verdicts (§3): `reverseCoeff`, `finiteHeartADeflation` → `port-slab-19-followup-1` (non-blocking);
   `homFixedRepIsoOfSubgroup` unchanged.
5. Harvest (TechDebt §P19, Part II §8/§13/§16/§20 sharpening): 150 tasks marked `harvested: port-slab-19-finalize`; `git diff --stat TechDebt.md`: +59/−2.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-19-seams.json <the 96 modules>` — 2026-10-09 04:27–04:56 CEST
  (`script_errors 0`, `timed_out 0`, default `--upstream min`).
* `seamcheck.py … --jobs 12 --upstream superset-ours … --out .lake/pr-extra-seams.json <98 window extras>` (in parallel, from 04:27).
* After the tag: `seamcheck.py --cache none --jobs 6 --upstream superset-ours --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-19-recheck.json` over `NakayamaTateNonposLayerResidualNTEquiv`,
  `NakayamaTateNonposLayerNatural`, `CofinalLayerHomTNNonposResidualNTNatural`, `CofinalLayerHomTNNonposGenuineCoeffClause`,
  `CofinalLayerHomTNNonposCoeffClause`, `Duality.CoordinateAgreementNonpos`.
* `PORT_GATE_BASE={port/cft,ea7e83f80} python3 scripts/port_gate_check.py seams <json> <files>`; `… global-options`, `… sigdiff`.
* `python3 dashboard/tools/seam_report.py --mathlib .lake/fin/conv_shim.json --tree slab=.lake/slab-19-seams.json --repo slab=.`
  (`dashboard/convention.json` has no `summary` and `/tmp/seams/check_mathlib_broad.json` is gone; `conv_shim.json` wraps the
  convention list in the `summary`/`modules` shape `seam_report.py` reads).
* Probes: `PROBE_TAG=<t> BLOCK_UNITS=<n> python3 dashboard/tools/seam_blockours_probe.py <Module> <decl>` (nt at 4M; rec, flp at 6M;
  relnt at 20M) and `python3 dashboard/tools/seam_allow_probe.py <Module> <decl> <recorded Mathlib constants>[,ALLCFT] 4000000`.
* `lake build` → `.lake/worker-build.log`, `.lake/worker-build2.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`, `.lake/gate2.log`;
  tables `.lake/fin/table.py`, `.lake/fin/static.py`, `.lake/fin/spans.py`; ledger `.lake/fin/ledger.py`.
