# Slab 12 report — 37 modules (levels 27–29)

Task `port-slab-12-finalize` (worktree_000302, base `c1873aeeb`), 2026-10-03. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean file changed** (§4): of the slab's 9 uncaptured hidden rows that name
`CFT.*` constants (the gate skips uncaptured rows), **2 were hidden `ours` seams** in `Cup.FunctorialTate`; both fixed proof-only,
one verdict file added. The task's generated list holds 71 modules; 37 landed, the other 34 were re-levelled by the operator
(seven chunks — `port-classformations-l27-2`, `port-duality-l27-1`, `-l28-1`, `-l29-1`, `port-finitereciprocity-l27-1`, `-l28-1`,
`-l29-1` — ended empty; their notes record the moves).

**PR base.** `main` is still at `092770054` (PR #30); PR #31 (`port/slab-11`, the slab-11 head) is open. 27 of the 37 modules already
ride in PR #31 (landed early); **10 are new against `github/port/slab-11`**. Every check below was run against all three bases
(`port/cft`, `092770054`, `github/port/slab-11`) with identical results.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4660 jobs)` (before and after the §4 fix) |
| gate | `bash scripts/port-gate.sh` | `GATE PASS (no changed Lean files)` before the fix (520 task files valid, checker self-tests OK); after the fix `GATE PASS` (1 changed file: rule 1 OK, 0 warnings, statements preserved, `58 theorems in 1 module(s); hidden ours 0; declared ours 1`, 0 hb-timeout) |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]`; census: 0 licensed (baseline 1), 0 tracked, 0 bare, 0 axioms |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-12-seams.json <37 files>` | `272 theorems in 37 module(s); hidden ours 0; declared ours 3; mode attempt` → OK, **0 hb-timeout** (re-check at 40M armed, nothing to re-check) |
| rules 2–4, PR-window extras | same over `.lake/pr-extra-seams.json` (13 modules, §2) | `117 theorems in 13 module(s); hidden ours 0; declared ours 0` → OK, 0 hb-timeout |
| uncaptured rows | `dashboard/tools/seam_blockours_probe.py` (new; ours-blocked `.default` strict check, §4) | 9 hidden rows naming `CFT.*` constants (8 slab, 1 extra): 7 OK, **2 seams** → fixed, OK after |
| statements | `PORT_GATE_BASE=github/port/slab-11 python3 scripts/port_gate_check.py sigdiff port-source <21 added files>`; `sigdiff github/port/slab-11 <3 modified>` | `rule 5 OK` in 21 and 3 files; 1 reshaped module prints 4 statements for the reviewer (§2) |
| def-level markers (TechDebt §P3) | scan of every core `set_option … in` in the 50 measured files against `dashboard/annotations.json` | 38 markers; every transparency marker annotated (2 def-level, both `upstream`); 1 `maxRecDepth 4000` without annotation (`CompatDeflLayerBothProfinite.deflLayer_chainLeibniz_both_profinite`; the gate asks for none) |
| slab-level ledger check | every `construction` annotation's `needs` in the 50 files against `dashboard/definitions/` | OK — every definition has a non-hollow verdict; no fix task |

## 2. What is in the slab

* **37 modules landed**, 13.4 kloc, by 13 non-empty chunk tasks (`port-{classformations,cup,profinitecohomology,profinitecup}-l27..l29-*`).
  10 are new against PR #31: `ClassFormations.{FlexibilityResidualLimitComparison, NegOneUNBridgeRepresentative}`, `Cup.FunctorialTate`,
  `ProfiniteCohomology.{LayerTransportColimitSurjective, TateLayerDeltaSquare}`, `ProfiniteCup.{CompatCommonLayer, CompatCommonLayerNegOne,
  CompatDeflLayerBothProfinite, LayerCorProjection, LayerEvalPairingBridgeTorsionDelta}`; `ClassFormations.FlexibilityResidualNormImageFibreSystem`
  (in PR #31) was edited since.
* **The PR diff against `github/port/slab-11`**: 24 Lean files (21 A, 3 M, +9.8k): the 10 new slab modules, 11 later-slab modules that
  landed early (`ClassFormations.{FlexibilityResidualLimitLiftClass, NegOneNormPreimageASubStep2Delta, NegOneUNColumnDeltaValue,
  ResidualNormImageTowerLimit}`, `ProfiniteCohomology.{ClosedSubgroupColimit, LayerTransportColimitIso, MixedTargetColimitReflect,
  SeamLayerPrimaryExact, TateColimitExact, TateConnecting, TateSeamLayer}`) and 3 modified (`FlexibilityResidualNormImageFibreSystem`,
  `ClassFormations.LayerUniversalNorms`, `ProfiniteCohomology.TateProfiniteZeroInvLim`: tags). The 13 non-slab files were measured
  too (TechDebt §P9 rule (b)). 33 `@[implicit_reducible]` lines added; 36 verdict files added.
* **Retirement map: 5 rows added**, all by `port-cup-l28-1` for `FunctorialTate` (commit `ddfa53e34`): whole-application keys
  `restrictedShortComplex_shortExact hSA H` / `hSC H` / `Foundations.… hSC H` / `CFT.Foundations.… hS H` → `(Rep.shortExact_res
  H.subtype).2 …` and `Foundations.resFunctor_map_shortExact H.subtype` → `(Rep.shortExact_res H.subtype).2`, each citing TechDebt
  Part III §C15 (the bare rows cannot carry the reordered arguments). **Reshaped modules: 1 entry added** (`ClosedSubgroupColimit`,
  `port-profinitecohomology-l31-1`, extra): `(continuousCohomology k ↥H n).obj` (with `↥`) escapes the `k H n` map row; nothing dropped.
  sigdiff prints its 4 reshaped statements (`uSideLayerColimitIso`, `uSideLayerCocone_pt`, `uSideLayerCocone_ι_app{,_apply}_eq_forget_continuousInf`).
* **Ledger.** 59 verdict files name a slab-12 chunk: **46 `tagged`, 12 `api-lemma`, 1 `difficult`**, 0 deferred; the finalize adds
  1 `api-lemma` (`Foundations.conjCoeffIso`, §4). The window's later-slab chunks add 17 `tagged` (`port-profinitecohomology-l30-1` 15,
  `-l31-1` 2). Ledger-wide: 1645 verdicts (1305 tagged, 303 api-lemma, 17 restructured, 20 difficult, 0 deferred).
* **Gate/tool commits in the window** (`git log 4008e1588..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): `port-slab-11-finalize-1`
  (`7ac529431`, `e92640e40`, `41b4c602b`: seamcheck keeps `HB-TIMEOUT` row names and re-checks them at `--hb-recheck-units`, the gate at
  40M) and this finalize's `dashboard/tools/seam_blockours_probe.py`.

## 3. Declared `ours` rows and their verdicts (rule 3)

The gate's `declared ours 3` (captured):

| module | row | definitions → verdict |
|---|---|---|
| `Cup.FunctorialTate` | `conjAgreesAt_R_delta_left` | `Foundations.tateShiftDownStepIso` → api-lemma (the residual is the statement's own `res A ⊗ res B` pairing, `port-cup-l28-1`) |
| `ProfiniteCohomology.LayerTransportTermHomologyIdentify` | `layerTransport_core_cochain_identity` | `contCochainComplexPost` → api-lemma; `Foundations.cochainsIsoOfCompatiblePair` → restructured |
| `ProfiniteCup.LayerEvalPairingBridgeTorsionDelta` | `profiniteLayerCup_evalPairing_bridge_torsion_delta` | `ClassFormations.unSurjColumnResidualLayerRepIso` → restructured (`port-classformations-l12-3`) |

The 13 declared **uncaptured** rows naming `ours` constants (`FunctorialTate` ×6, `LayerCupToDiagonal` ×2, `LayerEvalPairingBridge`,
`…SwappedAlpha`, `…Torsion` ×2, `LayerTransportTermHomologyIdentify.uSys_hom_app`) all carry `construction` annotations whose
definitions hold verdicts (the ledger check, §1). **`difficult` definitions** cited by the slab's annotations (reasons verbatim in
`dashboard/definitions/<name>.json`):
* `Cup.shiftDownPairingRight` (`port-cup-l28-1`, new) — a `kernel.lift` universal-property construction, interface the ladder lemmas
  `shiftDown_ladder_right_f/g`; its twin `shiftDownPairingLeft` was tagged, measured and untagged in `port-cup-l22-1-1-1`. The rows that
  name it also need `Cup.tateCup`.
* `Cup.tateCup` (`port-cup-l22-1-1-1`) — `(exists_unique_isTateCup).exists.choose`; tagging would expose `Exists.choose`.
* `Cup.shiftUpPairingRight` (`port-cup-l22-1-1`), `Foundations.resInv` (`port-cup-l22-1`), `Foundations.CompleteResolution.homologyIsoOp`
  (`port-foundations-p15-seamtags`) — reviewed in earlier slabs.

## 4. Uncaptured rows; the fix

**Uncaptured (23 rows in the slab, 3 in the extras).** 14 declared in the slab (13 naming `ours` constants, §3), 9 hidden in the slab; in the extras 1 declared and 2 hidden. The hidden ones
that name `CFT.*` constants — 7 in `FunctorialTate`, `LayerCorProjection.tateCupCorProj_morphism`, and the extra
`TateConnecting.tateProfiniteNormGen_layerDeflationTateZero_eq` — were first probed with the two-run stored-term probe
(`/tmp/hbprobe7d.py`, 4M units): both runs FAILED with identical error text on 8 of 9 (undecided, TechDebt §20). The new
`seam_blockours_probe.py` re-runs seamcheck's `strict` on the stored term at `.default` with every `CFT.*` constant that does not
unfold at `.implicit` refused (6–105 s per row at 1M units):

| module | row | ours-blocked `.default` |
|---|---|---|
| `Cup.FunctorialTate` | `tateCup_conj`, `conjAgreesAt_L_delta_left`, `corProj_L_delta_left`, `corProj_R_delta_left`, `tateCup_cor_proj_step_left_mp` | OK (5 rows) |
| `ProfiniteCup.LayerCorProjection` | `tateCupCorProj_morphism` | OK |
| `ProfiniteCohomology.TateConnecting` (extra) | `tateProfiniteNormGen_layerDeflationTateZero_eq` | OK (the chunk's `seam_allow_probe` had found the residual upstream, `QuotientAddGroup.coe_mk'`) |
| `Cup.FunctorialTate` | `tateZeroPi_tateCup_zero_zero` (private) | **FAIL**: ARG `Eq.trans (ModuleCat.comp_apply ((H0Iso A).hom ⊗ (H0Iso B).hom) (ofHom (lift invariantsBilin) ≫ (H0Iso C).inv) …)` ≠ `… invariantsCup A B C phi …` — the body of `invariantsCup` |
| `Cup.FunctorialTate` | `tateCup_conj_general` | **FAIL**: ARG `key : φ.hom (((A ⊗ B).ρ σ) (a ⊗ₜ b)) = …` — `cupCoeff`/`conjCoeffIso` unfolded |

The two hidden uncaptured rows without `ours` constants (`RestrictionNaturality.tateProfiniteι_comp_tateProfiniteRes`, probed clean in
slab 11; `TateProfiniteZeroInvLim.tateProfiniteTransition_zero_eq_coeffMapGen`, extra, `needs_ours []`) were not re-probed.

**The fixes** (proof-only, `Cup.FunctorialTate`; its one dependent `LayerCorProjection` rebuilt):
* `tateZeroPi_tateCup_zero_zero` (commit `2b9f88602`): `simp only […, invariantsCup, Iso.inv_hom_id_apply] at key` → `simp only
  [ModuleCat.comp_apply, tensorHom_tmul] at key; rw [invariantsCup_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at key` — the
  value lemma `invariantsCup`'s verdict names (api-lemma, `port-cup-l12-1`). Ours-blocked check **OK** after.
* `tateCup_conj_general` (commit `3d53bf3ef`): the pairing hypothesis `hφ` is stated on `res (A ⊗ B)` vs `res A ⊗ res B`, so a
  `rw [Rep.hom_comp]` fails (ill-typed at `.implicit`, pasted in the verdict); its sides are now computed piecewise
  (`cupCoeff_hom_tmul`, `IntertwiningMap.toLinearMap_apply`, a new private rfl lemma `conjCoeffIso_hom_hom_apply`) and closed by
  `(congrArg _ hL).trans (key.trans hR.symm)` (TechDebt §8, `port-profinitecup-l29-1`'s idiom); the closing `simp only
  [tateConjGeneral_eq_compatiblePair, …]` (an rfl lemma applied by simp) became a `rw` chain. Ours-blocked check **OK** after (59 s).
  Verdict `dashboard/definitions/CFT.Foundations.conjCoeffIso.json` (api-lemma). A three-question length comment was added (~50 lines).
seamcheck still reports both rows uncaptured (its `.default` recording unfolds the constants while searching), so the gate cannot
see the difference: tool task **`port-slab-12-finalize-1`** (non-blocking) puts the ours-blocked check into seamcheck and the gate.
Re-measure after the fix (`.lake/ft-seams.json`, sliced): FunctorialTate 58 theorems (the new rfl lemma), 35 fail, 24 hidden, 11
declared, 13 uncaptured; LayerCorProjection unchanged; `hidden ours 0; declared ours 1`.

## 5. Per-module measurements (`.lake/slab-12-seams.json`, before the §4 fix)

`where`: `pr31` = present at `github/port/slab-11` (PR #31), `new` = new in this PR, `main` = on `main`. `erw` and `set_option … in`
count occurrences outside comments; every kept `erw` carries a comment with the `rw` failure (chunk notes).

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityResidualLimitComparison` | new | 271 | 5 | 4 | 4 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.FlexibilityResidualNormImageFactor` | pr31 | 104 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.FlexibilityResidualNormImageFibreSystem` | pr31 | 180 | 4 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.FlexibilityUNCarrierBridge` | pr31 | 785 | 11 | 8 | 8 | 0 | 0 | 0 | 6 | 0 | 0 |
| `ClassFormations.NegOneUNBridgeRepresentative` | new | 108 | 1 | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.ResidualNormImageHomologyCompact` | pr31 | 985 | 38 | 12 | 12 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.ResidualUNInclusionLayerCompact` | pr31 | 220 | 6 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.UNCarrierHomologyCompact` | pr31 | 776 | 26 | 12 | 12 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.UNCoeffLayerContinuity` | pr31 | 79 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNFlexibilityLimitTopology` | pr31 | 221 | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSurjectivityColumnBoundaryContinuity` | pr31 | 143 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Cup.FunctorialTate` | new | 3090 | 57 | 35 | 24 | 11 | 13 | 0 | 4 | 3 | 11 |
| `ProfiniteCohomology.DeflationH0Seam` | pr31 | 204 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 1 | 0 |
| `ProfiniteCohomology.LayerTransportColimitHomologyIdentify` | pr31 | 305 | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportColimitInjective` | pr31 | 238 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportColimitSurjective` | new | 90 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportTermHomologyIdentify` | pr31 | 346 | 6 | 5 | 3 | 2 | 1 | 0 | 2 | 2 | 2 |
| `ProfiniteCohomology.TateDeltaDeflationZeroOne` | pr31 | 154 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCohomology.TateLayerDeltaSquare` | new | 350 | 5 | 3 | 2 | 1 | 1 | 0 | 1 | 0 | 1 |
| `ProfiniteCup.CompatCommonLayer` | new | 135 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatCommonLayerNegOne` | new | 134 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeflLayerBotRelabel` | pr31 | 737 | 22 | 9 | 8 | 1 | 0 | 0 | 5 | 0 | 2 |
| `ProfiniteCup.CompatDeflLayerBothProfinite` | new | 586 | 19 | 11 | 9 | 2 | 0 | 0 | 1 | 0 | 3 |
| `ProfiniteCup.CompatNegDiscRepr` | pr31 | 162 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatNegDiscReprBridge` | pr31 | 222 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatPosDiscBothHeart` | pr31 | 256 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CorestrictionNaturality` | pr31 | 162 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.LayerCorProjection` | new | 804 | 15 | 11 | 10 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.LayerCupToDiagonal` | pr31 | 155 | 2 | 2 | 0 | 2 | 2 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.LayerEvalPairingBridge` | pr31 | 236 | 2 | 2 | 0 | 2 | 1 | 0 | 0 | 2 | 2 |
| `ProfiniteCup.LayerEvalPairingBridgeSwappedAlpha` | pr31 | 145 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 2 | 1 |
| `ProfiniteCup.LayerEvalPairingBridgeSwappedAlphaSeam` | pr31 | 146 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.LayerEvalPairingBridgeTorsion` | pr31 | 409 | 4 | 4 | 2 | 2 | 2 | 0 | 1 | 2 | 2 |
| `ProfiniteCup.LayerEvalPairingBridgeTorsionDelta` | new | 159 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.RestrictionNaturality` | pr31 | 92 | 1 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.TatePosLayerCoproj` | pr31 | 124 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 2 | 1 |
| `ProfiniteCup.UNLayerFunctorialBridge` | pr31 | 126 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **13439** | **272** | **146** | **117** | **29** | **23** | **0** | **33** | **14** | **33** |

Seam totals (`seam_report.py`): 146 strict failures (53.7 % of 272), declared 29, hidden 117; buckets (hidden only): ours **0**,
upstream 23, convention 82, unknown 9; all failures: ours 3, upstream 29, convention 88, unknown 23; 3 `:= rfl` API lemmas excluded.
Top non-convention upstream constants: `Rep.quotientToInvariantsFunctor` ×10, `Rep.subtype` ×4, `tateCohomologyFunctor` ×4,
`MonoidHom.ofInjective` ×4, `Iso.toLinearEquiv` ×3.

PR-window extras (`.lake/pr-extra-seams.json`):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityResidualLimitLiftClass` | new | 159 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.LayerUniversalNorms` | main | 298 | 8 | 3 | 3 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ClassFormations.NegOneNormPreimageASubStep2Delta` | new | 103 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NegOneUNColumnDeltaValue` | new | 121 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualNormImageTowerLimit` | new | 208 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ClosedSubgroupColimit` | new | 220 | 8 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportColimitIso` | new | 95 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.MixedTargetColimitReflect` | new | 176 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.SeamLayerPrimaryExact` | new | 144 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateColimitExact` | new | 350 | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateConnecting` | new | 2342 | 47 | 27 | 22 | 5 | 1 | 0 | 10 | 2 | 6 |
| `ProfiniteCohomology.TateProfiniteZeroInvLim` | main | 1102 | 27 | 10 | 9 | 1 | 2 | 0 | 14 | 0 | 1 |
| `ProfiniteCohomology.TateSeamLayer` | new | 116 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **5434** | **117** | **44** | **38** | **6** | **3** | **0** | **29** | **2** | **7** |


## 6. Long proofs

Each chunk answered the three questions in its notes; no proof > 200 lines landed. `port-cup-l28-1` extracted eight ShortComplex-spelled
ladder lemmas from 15 inline restatements in `FunctorialTate` and wrote the comment on its 17 proofs > 40 lines (5 > 100, justified; the
IsTateCup-transport extraction is filed as `port-cup-l28-1-1`); `port-profinitecup-l28-1` collapsed two 200-line `congrArg` calcs to
3-line `rw` chains after tagging their composites; `port-classformations-l30-1` (later slab) replaced a 120-line Kőnig argument.

## 7. For the PR reviewer

1. The finalize's Lean change (§4): two proofs in `Cup/FunctorialTate.lean`, one private rfl lemma, one verdict file; the probe tool
   `dashboard/tools/seam_blockours_probe.py`; tool task `port-slab-12-finalize-1`.
2. The 5 whole-application retirement-map rows (§2, TechDebt §C15) and the `ClosedSubgroupColimit` reshaped entry with its 4 statements.
3. The `difficult` verdict `Cup.shiftDownPairingRight` (§3).
4. The gate passes uncaptured hidden rows unjudged; 2 of 9 that named `ours` constants were seams here (§4). Until
   `port-slab-12-finalize-1` lands, each chunk or finalize must run `seam_blockours_probe.py` on such rows.
5. Harvest (TechDebt §P12): 17 tasks marked `harvested: port-slab-12-finalize` — the 9 slab-12 chunks with lessons, the window's 6 later-slab
   chunks (`port-classformations-l30-1`, `-l30-2`, `-l30-3`, `-l31-1`, `port-profinitecohomology-l30-1`, `-l31-1`), `port-slab-11-finalize-1`
   and `port-slab-11-finalize` (its 4 lessons were checked by the operator before PR #31). Net growth of `TechDebt.md` within budget (§8).

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 10 --timeout 3600 --hb-recheck-units 40000000 --out
  .lake/slab-12-seams.json <the 37 landed modules>` — 2026-10-03 04:13–04:35 CEST (`script_errors 0`, `timed_out 0`,
  `unmeasured_modules []`, `hb_timeout 0`; the tail was `Cup.FunctorialTate` alone, unsliced, 1 238 s of minimisation).
* `seamcheck.py … --jobs 6 --out .lake/pr-extra-seams.json <13 PR-window modules>` (in parallel, 04:13–04:18).
* `PORT_GATE_BASE={port/cft,092770054,github/port/slab-11} python3 scripts/port_gate_check.py seams <json> <files>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-12-seams.json --repo slab=.`
* Probes: `PROBE_ROOT=$PWD python3 .lake/probe7d.py <Module> 4000000 <rows…>` (= `/tmp/hbprobe7d.py`); `BLOCK_UNITS=1000000 python3
  dashboard/tools/seam_blockours_probe.py <Module> <rows…>` (rows in `.lake/seamcheck/blockours-*.rows`; the session's runs used the
  equivalent `.lake/probe7g.py`, rows `.lake/seamcheck/hbprobe7f-*.rows`).
* Re-measure after the fix: `seamcheck.py --cache none --jobs 6 --slice-threshold 12 --slice-size 12 --hb-recheck-units 40000000 --out
  .lake/ft-seams.json CFT.Cup.FunctorialTate CFT.ProfiniteCup.LayerCorProjection` (~11 min).
* Marker scan `.lake/markers.py`; module stats `.lake/modstats.py`.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`.
