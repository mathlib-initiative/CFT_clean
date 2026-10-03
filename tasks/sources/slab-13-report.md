# Slab 13 report — 33 modules (levels 30–32)

Task `port-slab-13-finalize` (worktree_000312, base `5ef279081`), 2026-10-03. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean file changed** (§4): a hidden `ours` seam behind an uncaptured
heartbeat-`DEFAULT-FAIL` row the gate does not judge (`TateLES.tateProfiniteLES_exact₁`), fixed proof-only. The finalize also adds two
`upstream` annotations (`TateLES`, §3), the follow-up `port-slab-13-followup-1` (§3), the tool task `port-slab-13-finalize-1` (§4),
the harvest (§7) and this report.
The task's generated list holds 61 modules; **33 are present** (the title's "32" predates one early landing); the other 28 were
re-levelled by the operator to levels 45–55 (three chunks — `port-duality-l30-1`, `-l31-1`, `-l32-1` — ended empty; the
moves are recorded in the chunks' notes).

**PR base.** `main` is at `493183ecb` (PR #32, slab 12, merged). 17 of the 33 modules are already on `main` (landed early, measured
as slab 12's PR-window extras); **13 are new** and 3 were modified since. The PR diff (`git diff 493183ecb HEAD -- CFT/`) is 25 Lean
files (17 A, 8 M, +7.3k/−81): the 16 new/modified slab modules plus 9 other files (§2). Every check below was run against
`port/cft`, `493183ecb` (= `git merge-base main HEAD`) and `github/port/slab-12` with identical results.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4685 jobs)` |
| gate | `bash scripts/port-gate.sh` | before the fix `GATE PASS (no changed Lean files)` (task files valid, checker self-tests OK); after it (`.lake/gate3.log`, 16:29–17:03) `GATE PASS` — build green, `seams: 46 theorems in 1 module(s); hidden ours 0; declared ours 0; uncaptured ours-blocked HB-TIMEOUT 1` (`tateProfiniteLES_exact₂`, decided OK at 6M in §4; its proof is untouched by the fix) |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-13-seams.json <33 files>` | `280 theorems in 33 module(s); hidden ours 0; declared ours 0; mode attempt; hb-recheck FAIL 1; uncaptured ours-blocked OK 2, HB-TIMEOUT 2` → rules 2-4 OK; the 2 undecided rows, and 2 rows the check skips, are judged in §4 (1 seam, fixed) |
| rules 2–4, PR-window extras | same over `.lake/pr-extra-seams.json` (9 files, §2) | `94 theorems in 9 module(s); hidden ours 0; declared ours 0; uncaptured ours-blocked OK 1` → OK |
| statements | `PORT_GATE_BASE=493183ecb python3 scripts/port_gate_check.py sigdiff port-source <16 added files>`; `sigdiff 493183ecb <9 modified>` | `rule 5 OK` in 17 and 8 files (the gate counts `CFT.lean`-less paths per file); 3 reshaped modules print 4 statements for the reviewer (§2) |
| slab-level ledger check | every `construction` annotation's `needs` in the 42 measured files against `dashboard/definitions/` | OK — 4 annotations, 7 definitions, every one with a non-hollow verdict; one `difficult` verdict names an untried cure → follow-up (§3) |

## 2. What is in the slab

* **33 modules landed**, 13.5 kloc, by 13 non-empty chunk tasks (`port-{classformations,profinitecohomology,profinitecup}-l30..l32-*`).
  13 are new against `main`: `ClassFormations.{ResidualNormImageChainsTermLimit, ResidualNormImageCyclesLimit, TateLESAMiddleLimitCompact,
  TateLESExactA''Limit, TateProfiniteSeamZeroDelta, TateProfiniteZeroPadicBridge, UNSurjectivityColumnBoundaryConeContinuity,
  UNSurjectivityColumnLayerIsoContinuity}`, `ProfiniteCohomology.{ContinuousInfResUSideColimit, ContinuousInflationRestriction,
  InvLimPrimaryStabEquiv, ResSylowClosed, TateLES}`; `ClassFormations.ResidualNormImageTowerLimit`, `ProfiniteCohomology.{TateColimitExact,
  TateConnecting}` (on `main`) were edited since (tags, `port-classformations-l31-2` and the Tate-LES wrapper commit `5889ffbdf`).
  `TateLESExactA''Limit` was re-levelled to level 45 and landed early by `port-classformations-l34-3` (slab 14).
* **PR-window extras** (9 files, measured too, TechDebt §P9 rule (b)): 4 added by the later-slab chunk `port-classformations-l33-2`
  (`ClassFormations.{ResidualNormImageCyclesToHomology, TateLESExactA'Limit, TateProfiniteSeamZeroDeltaBridgeCompat,
  TateProfiniteSeamZeroDeltaLayerIndep}`) and 5 modified (`ClassFormations.{TateLESLimitExactInput, UNFlexibilityLimitCoeffMap,
  UNFlexibleFamilyResidual}`, `ProfiniteCohomology.{TateProfiniteNormMult, UniversalNorms}`: tags and API lemmas, `port-classformations-l31-2`,
  `-l33-2`, `-l34-3`). 72 `@[implicit_reducible]` lines added in the window, none removed.
* **Retirement map: 0 rows added.** **Reshaped modules: 1 entry added** (`ProfiniteCohomology.ContinuousInfResUSideColimit`,
  `port-profinitecohomology-l32-1`: its one statement's codomain is the object-level `continuousCohomology n (discreteModel …)` of the landed
  `uSideLayerColimitIso`); nothing dropped. sigdiff prints 4 reshaped statements: `uSideLayerInfResColimIso` (that module),
  `mono_continuousInf_of_transition_mono` and `mono_continuousInflationMap` (`ContinuousInflationRestriction`, which also adds the new
  theorem `exists_iso_comp_inf_eq_inflationMap`), `exists_layer_res_zero_mixed` (`ResSylowClosed`).
* **Ledger.** 64 verdict files name a slab-13 chunk: **57 `tagged`, 7 `api-lemma`**, 0 difficult/deferred. The window's later-slab chunks
  add 8 tagged, 2 api-lemma, **1 `difficult`** (`port-classformations-l33-2`, `-l34-3`; §3). Ledger-wide: 1703 verdicts (1353 tagged,
  312 api-lemma, 17 restructured, 21 difficult, 0 deferred).
* **Gate/tool commits in the window** (`git log bec73c338..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): `port-slab-12-finalize-1`
  (`4542e1e5e`: seamcheck `--uncaptured-ours-check-units`, the ours-blocked `.default` check of uncaptured hidden rows inside seamcheck;
  the gate charges a `blockours` FAIL as hidden `ours` and lists HB-TIMEOUT/unjudged rows) and `035b5688d` (probe scratch names keep
  `PROBE_TAG`).

## 3. Declared rows and their verdicts (rule 3)

The gate's `declared ours 0`: no captured declared row names an `ours` constant. 19 declared rows in the slab, 3 in the extras:

* **Declared, uncaptured, naming `ours` constants** (the gate skips them; all annotated `construction`, every definition with a verdict):

  | module | where | row | definitions → verdict |
  |---|---|---|---|
  | `ProfiniteCup.CompatDeltaBothPosDiscStage2Pass` | main | `tateCupOfDiagonal_bridgeInv_homologyπ_tmul` | `Cup.cyclesCup` → api-lemma; `Cup.linearYonedaCupHomology` → api-lemma |
  | `ProfiniteCup.LayerEvalPairingAssembly` | main | `profiniteLayerCup_evalDelta_two_term_sum_eq_zero` | `ClassFormations.unSurjColumnResidualLayerIso` → api-lemma; `Cup.tateCup` → difficult |
  | `ProfiniteCup.LayerEvalPairingBridgeTorsionDeltaGeneric` | main | `tateCup_evalPairing_bridge_torsion_delta` | `ClassFormations.unSurjColumnResidualLayerRepIso` → restructured |
  | `ClassFormations.TateLESExactA'Limit` (extra) | new | `tateLESA'LimitExact` | `ClassFormations.unNormImageMap` → api-lemma; `ClassFormations.layerNormTransition` → **difficult (new)** |

  The first three were reviewed with PR #32. The new `difficult` verdict on `layerNormTransition` (`port-classformations-l33-2`) is not
  hollow — three tries with outcome and evidence (tagging the neighbour `unResidualFixed`, judging a tag on the definition, the
  `_coe` API lemma; the ours-blocked probe FAILED at 6M units, 1353 s) — but its own `reason` names the cure it did not try: state
  `unSurjColumnδFlex'_continuous` at the family spelling and repoint the theorem (TechDebt §F37's rule). Filed as the non-blocking
  **`port-slab-13-followup-1`** (precedent `port-slab-09-followup-1`); the module belongs to slab 14, so its finalize re-checks it.
* **Declared, captured, Mathlib-only `needs`** (16 slab rows, 2 extras): `TateConnecting` ×5, `CompatDeltaBothPosDiscStage2Pass` ×4,
  `CompatDeflLayerBothProfiniteNegOne`, `CompatPosLayerModelBridgeInf`, `TateProfiniteSeamZeroDeltaBridgeCompat`, `…LayerIndep` — all
  annotated `upstream`; `TateLES.{tateProfinitePadicLES_comp_zero₃, tateProfinitePadicLES_exact₃_seam}` (`.types false`, needs
  `Rep.quotientToInvariantsFunctor`, not in `convention.json`) had no annotation — **this finalize adds both** (`cause: upstream`);
  `TateProfiniteZeroPadicBridge` ×3 are declared by `maxHeartbeats` bumps only, needs `AddEquiv.toAddMonoidHom`/`LinearMap.toAddMonoidHom`
  (convention-grade, no annotation needed).
* **`difficult` definitions** cited by the measured files' annotations: `Cup.tateCup` (`port-cup-l22-1-1-1`, `Exists.choose`; reviewed in
  slab 12) and `ClassFormations.layerNormTransition` (above).

## 4. Uncaptured rows

**11 uncaptured rows in the slab, 6 in the extras.** Of the undeclared ones naming `ours` constants, seamcheck's in-run ours-blocked
check (1M units) judged 3 OK (`ContinuousInflationRestriction.mono_continuousInf_of_transition_mono` [needs `ContRepresentation.relInvariants`],
`TateConnecting.tateProfiniteNormGen_layerDeflationTateZero_eq` [`deflationTateZero`, `deflation`], extra
`UniversalNorms.padicChain_naturality` [`quotSpanPowEquivZMod`, `padicIntAddEquivAdicCompletion`, `padicIntEquivAdicCompletion`]) and left
**2 undecided** (`HB-TIMEOUT` after ~20 min each). The in-run check does **not** look at a heartbeat-`DEFAULT-FAIL` row whose recorded
trace names no `ours` constant — but that trace is a prefix, not a superset (TechDebt §20) — so the 2 such rows (`TateLES.
tateProfiniteLES_exact₁`, `_exact₃`) were probed too. All at 6M units, one process per row
(`PROBE_TAG=<tag> BLOCK_UNITS=6000000 setsid nohup python3 dashboard/tools/seam_blockours_probe.py <Module> <row>`):

| module | row | `needs_ours` (trace) | ours-blocked `.default` at 6M |
|---|---|---|---|
| `ProfiniteCohomology.TateLES` | `tateProfiniteLES_exact₂` | `tateProfiniteMap` | OK (1228 s) |
| `ProfiniteCohomology.TateLES` | `tateProfiniteLES_exact₃` | — (DEFAULT-FAIL) | OK (649 s) |
| `ProfiniteCohomology.TateLES` | `tateProfiniteLES_exact₁` | — (DEFAULT-FAIL) | **FAIL** (648 s): `ARG Eq.trans (Category.assoc …) … ≠ … { …, f := tateProfiniteδNeg …, … }.f = …` |
| `ClassFormations.TateLESAMiddleLimitCompact` | `unTateMiddleContα` | `unNormImageMap`, `layerNormTransition` | undecided: the 6M probe ran > 110 min and was stopped; the two-run probe at 4M (`.lake/fin/probe7d.py`, 461 s) hit the heartbeat limit at `whnf` in both runs → `port-slab-13-followup-1` step 5 |

**The fix** (commit `f367ec199`, proof-only, `TateLES` is a leaf module): the `comm₁₂` step of `tateProfiniteLES_exact₁` ran
`simp only [Iso.trans_hom, eqToIso.hom, tateProfiniteδNeg, …]`, and simp delta-unfolded the def (TechDebt §8, "simp's delta-unfold");
now `simp only [Iso.trans_hom, eqToIso.hom]; rw [tateProfiniteδNeg]; simp only [Category.assoc, …]` — the equation lemma, so no verdict
file is needed (`rw [tateProfiniteδNeg]` alone fails, "Failed to rewrite using equation theorems", until the `ShortComplex.mk … |>.f` projection is
reduced). Probed on a scratch olean (`lake env lean -o .lake/build/lib/lean/CFT/Scratch/TateLESFix.olean`, 7 s; TechDebt §20): **OK**
(662 s). The full error text needed a copy of the probe with `.take 4000` raised (`.lake/fin/bo_long.py`). Tool task
**`port-slab-13-finalize-1`** (non-blocking) puts DEFAULT-FAIL rows into the in-run check.

`unTateMiddleContα` is the row `port-classformations-l32-1` fixed in review round 1 (a terminal `exact` through `unSurjColumnResidualCoeff`,
repointed to its api-lemma; probe OK at 4M, 255–802 s). The other uncaptured rows need nothing here: 4 are declared and annotated (§3),
and 6 hidden ones (`TateProfiniteZeroPadicBridge` ×2, extras `TateProfiniteSeamZeroDeltaBridgeCompat` ×3,
`UniversalNorms.shrink_congr_rTensor`) are `default-ok` rows whose full trace names no `ours` constant. The hb-recheck FAIL
(`ResSylowClosed.exists_layer_res_zero_mixed`, 40M, `hb-superset`) is an ordinary FAIL row with `needs_ours []` — rule 2 judges it clean.

## 5. Per-module measurements (`.lake/slab-13-seams.json`)

`where`: `new` = new in this PR, `mod` = on `main` and edited since, `main` = unchanged on `main`. `erw` and `set_option … in` count
occurrences outside comments; every kept `erw` carries a comment with the `rw` failure (chunk notes).

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityResidualLimitLiftClass` | main | 159 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NegOneNormPreimageASubStep2Delta` | main | 103 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NegOneUNColumnDeltaValue` | main | 121 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualNormImageChainsTermLimit` | new | 286 | 3 | 1 | 1 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.ResidualNormImageCyclesLimit` | new | 345 | 9 | 4 | 4 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.ResidualNormImageTowerLimit` | mod | 215 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLESAMiddleLimitCompact` | new | 206 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactA''Limit` | new | 127 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateProfiniteSeamZeroDelta` | new | 133 | 2 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateProfiniteZeroPadicBridge` | new | 1520 | 49 | 18 | 15 | 3 | 2 | 0 | 14 | 1 | 5 |
| `ClassFormations.UNResidualLayerCompact` | main | 228 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSurjectivityColumnBoundaryConeContinuity` | new | 157 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSurjectivityColumnLayerIsoContinuity` | new | 201 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ClosedSubgroupColimit` | main | 220 | 8 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInflationRestriction` | new | 368 | 6 | 2 | 2 | 0 | 1 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResUSideColimit` | new | 85 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.InvLimPrimaryStabEquiv` | new | 460 | 13 | 7 | 7 | 0 | 0 | 0 | 2 | 0 | 1 |
| `ProfiniteCohomology.LayerTransportColimitIso` | main | 95 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.MixedTargetColimitReflect` | main | 176 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ResSylowClosed` | new | 162 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.SeamLayerPrimaryExact` | main | 144 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateColimitExact` | mod | 367 | 14 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ProfiniteCohomology.TateConnecting` | mod | 2368 | 47 | 27 | 22 | 5 | 1 | 0 | 15 | 2 | 6 |
| `ProfiniteCohomology.TateLES` | new | 2042 | 46 | 20 | 18 | 2 | 3 | 0 | 4 | 1 | 2 |
| `ProfiniteCohomology.TateSeamLayer` | main | 116 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeflLayerBothProfiniteNegOne` | main | 433 | 5 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage1` | main | 247 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage1NegOne` | main | 253 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2Pass` | main | 817 | 21 | 13 | 8 | 5 | 1 | 0 | 2 | 0 | 5 |
| `ProfiniteCup.CompatPosLayerDatumBridge` | main | 510 | 13 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatPosLayerModelBridgeInf` | main | 161 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.LayerEvalPairingAssembly` | main | 417 | 5 | 5 | 4 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.LayerEvalPairingBridgeTorsionDeltaGeneric` | main | 238 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| **total** | | **13480** | **280** | **122** | **103** | **19** | **11** | **0** | **54** | **4** | **23** |

Seam totals (`seam_report.py`): 122 strict failures (43.6 % of 280), declared 19, hidden 103; buckets (hidden only): ours **0**,
upstream 42, convention 53, unknown 7; all failures: ours 0, upstream 50, convention 61, unknown 10; 1 `:= rfl` API lemma excluded.
Top non-convention upstream constants: `Rep.quotientToInvariantsFunctor` ×26, `Set.Iic` ×6, `smulAddHom` ×3, `Quotient.map` ×3, the
`PadicInt`/`CauSeq` instance auxiliaries ×3 each (`TateProfiniteZeroPadicBridge`).

PR-window extras (`.lake/pr-extra-seams.json`):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.ResidualNormImageCyclesToHomology` | new | 154 | 3 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLESExactA'Limit` | new | 170 | 2 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ClassFormations.TateLESLimitExactInput` | mod | 369 | 8 | 3 | 3 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ClassFormations.TateProfiniteSeamZeroDeltaBridgeCompat` | new | 553 | 12 | 10 | 9 | 1 | 3 | 0 | 1 | 4 | 1 |
| `ClassFormations.TateProfiniteSeamZeroDeltaLayerIndep` | new | 146 | 3 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.UNFlexibilityLimitCoeffMap` | mod | 379 | 7 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.UNFlexibleFamilyResidual` | mod | 238 | 5 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ProfiniteCohomology.TateProfiniteNormMult` | mod | 541 | 13 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.UniversalNorms` | mod | 1542 | 41 | 24 | 24 | 0 | 2 | 0 | 8 | 3 | 0 |
| **total** | | **4092** | **94** | **53** | **50** | **3** | **6** | **0** | **18** | **7** | **3** |

Extras (`seam_report.py`): 53 failures (56.4 %), hidden 50: ours **0**, upstream 21, convention 24, unknown 5.

## 6. Long proofs

Each chunk answered the three questions in its notes; no proof > 200 lines landed. The longest: `LayerEvalPairingAssembly.
profiniteLayerCup_evalDelta_two_term_sum_eq_zero` (~175 lines, 375 at port-source; `port-profinitecup-l30-1` extracted the generic
`tateCup_groupδ_slot_fold`; the comment justifies the rest, on `main` since PR #32); `CompatDeltaBothPosDiscStage2Pass` stage 2a 116 → ~76
lines (`cyclesCup_two_term_eq_toCycles`, `port-profinitecup-l32-1`); `TateProfiniteSeamZeroDeltaBridgeCompat` evalAux −70 lines by reusing
the defining module's side-condition theorems (`port-classformations-l33-2`, extra). A crude declaration-span scan of the 42 files
(`.lake/fin/` script, statement + proof) finds 9 spans of 100–210 lines, all carrying the comment.

## 7. For the PR reviewer

1. The `difficult` verdict `ClassFormations.layerNormTransition` (§3) — its reason names an untried restructure; follow-up
   `port-slab-13-followup-1` (non-blocking).
2. The 4 reshaped statements (§2) against `CONTCOHOM_TOPREP.md` §2, and the new theorem `exists_iso_comp_inf_eq_inflationMap`.
3. The two `upstream` annotations this finalize added (`TateLES`, §3) and the uncaptured-row probes of §4.
4. `omit [TotallyDisconnectedSpace G] in` lines added by the chunks (zero-warning rule; `sigdiff` cannot see them; the chunk notes
   of `port-classformations-l32-1`, `-l32-2`, `port-profinitecohomology-l32-1` list them).
5. Harvest (TechDebt §P13): 12 tasks marked `harvested: port-slab-13-finalize` — the 7 slab-13 chunks with unharvested lessons
   (`port-classformations-l31-2`, `-l32-1`, `-l32-2`, `port-profinitecohomology-l32-1`, `port-profinitecup-l30-1`, `-l31-1`, `-l32-1`), the
   window's later-slab tasks `port-classformations-l33-2`, `-l34-3`, `port-cup-l28-1-1`, and `port-slab-12-finalize-1`, `port-slab-12-finalize`
   (its lessons were checked by the operator before PR #32). Net growth of `TechDebt.md` within budget (§8).

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-13-seams.json <the 33 present modules>` — 2026-10-03 14:31–15:03 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`; the tail was `TateLES` alone, 743 s of minimisation plus a
  1175 s ours-blocked check; `TateLESAMiddleLimitCompact`'s ours-blocked check took 1207 s).
* `seamcheck.py … --jobs 6 … --out .lake/pr-extra-seams.json <9 PR-window modules>` (in parallel, 14:31–14:39).
* `PORT_GATE_BASE={port/cft,493183ecb,github/port/slab-12} python3 scripts/port_gate_check.py seams <json> <files>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-13-seams.json --repo slab=.`
  (`dashboard/convention.json` is rejected as `--mathlib` input: no `summary` key).
* Probes: `PROBE_TAG=<tag> BLOCK_UNITS=6000000 setsid nohup python3 dashboard/tools/seam_blockours_probe.py <Module> <row> &`, one per row.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`; module stats `.lake/fin/modstats.py`,
  tables `.lake/fin/analyse.py`, ledger `.lake/fin/ledger.py`.
