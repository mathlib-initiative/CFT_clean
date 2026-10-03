# Slab 11 report — 31 modules (levels 24–26)

Task `port-slab-11-finalize` (worktree_000284, base `faa2b0873`), 2026-10-02. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **Two Lean files changed** (§4): the slab's 8 `hb-timeout` rows, which the gate
counts without judging, hid **two hidden `ours` seams**; both fixed (one proof-only, one by two tags), and one annotation added. The task title says 31 landed
modules; its generated seamcheck list holds 50 — the other 19 import a part aggregator or a re-levelled module and were moved by the
operator to levels 44–52 (`port-classformations-l44-3`, `-l45-3`, `-l46-3`, `-l48-3`, `-l49-3`, `-l50-2`, `-l51-2`,
`port-finitereciprocity-l47-1`, `port-tatenakayama-l44-1`, `-l45-1`, `-l50-1`): `ClassFormations.{FiniteNakayamaTateCupIso, InvMap,
ReciprocityInflationBridge, RelativeTateNakayama, ReciprocityLayerData, RelativeNakayamaTatePontryaginFaithful,
ResidualNakayamaTatePontryagin, FiniteLayerHomTN, FiniteNakayamaTatePontryaginApply, ReciprocityDomainBridge, ReciprocityInflGamma,
ReciprocityLayerProj}`, `FiniteReciprocity.Explicit`, `TateNakayama.{FiniteCoeffFiniteness, SplittingModuleGroupIso, TensorSes,
ModDFiniteness, SplitDeltaSqGroupIso, InvGroupIso}`. They are not in this slab.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4609 jobs)` (after the §4 fixes) |
| gate | `bash scripts/port-gate.sh` | `GATE PASS` before the fixes (no changed Lean files) and after them (2 changed files: rule 1 OK, 0 warnings, statements preserved, `28 theorems in 2 module(s); hidden ours 0; declared ours 0; hb-timeout 4` — the 4 remaining rows are the ones that pass the strict check at 40M, §4); 518 task files valid; checker self-tests OK |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]`; census: 0 licensed (baseline 1), 0 tracked, 0 bare, 0 axioms |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft python3 scripts/port_gate_check.py seams .lake/slab-11-seams.json` | `235 theorems in 31 module(s); hidden ours 0; declared ours 1; mode attempt; hb-timeout 8` → OK |
| rules 2–4, PR view | same with `PORT_GATE_BASE=092770054` (= `git merge-base main HEAD`, PR #30's merge) | same → OK |
| PR-window modules outside the slab | `seamcheck.py` over the 7 early-landed later-slab modules + the 8 earlier-slab modules the window edited (`.lake/pr-extra-seams.json`) + `port_gate_check.py seams`, both bases | `106 theorems in 15 module(s); hidden ours 0; declared ours 0` → OK, 0 hb-timeout |
| `hb-timeout` rows | strict `.implicit` re-check at 40M units (`hbnames.py` to list them, `strict40.py`/`probe7d.py` to judge; §4) | 8 rows: 6 pass the strict check at 40M (no seam), **2 seams** (`upstream-only-allowed: FAIL`, `all-s0-allowed: OK`) — fixed, strict check OK at 40M after |
| uncaptured rows | stored-term probe (`probe7d.py`, 40M units; TechDebt §20, §P9 criterion) | 6 in the slab + 2 in the extras; the 3 hidden ones probed: all `upstream-only-allowed: OK` (§4) |
| statements | `PORT_GATE_BASE=092770054 python3 scripts/port_gate_check.py sigdiff port-source <the 23 added files>` | `rule 5 OK: statements preserved in 23 file(s)`; 6 reshaped modules print 10 statements for the reviewer (§2) |
| def-level markers (TechDebt §P3) | scan of every core `set_option … in` in the 46 measured files against `dashboard/annotations.json` | 1 def-level `.types` marker without annotation, load-bearing, Mathlib cause → annotated `upstream` (§4) |
| slab-level ledger check | every declared `ours` row's annotation `needs` against `dashboard/definitions/` | OK — every definition has a verdict (§3); no fix task |

## 2. What is in the slab

* **31 modules landed**, 13.1 kloc, by 19 chunk tasks (`port-{classformations,cup,duality,finitereciprocity,profinitecohomology,profinitecup,
  tatenakayama}-l24..l26-*`) and one child (`port-profinitecohomology-l25-1-1`, `MixedTargetColimitIso`); `port-finitereciprocity-l25-1` and
  `port-tatenakayama-l24-1`, `-l25-1`, `-l26-1` ended empty after the re-level (their notes record the moves). **15 of the 31 are already on `main`** (they shipped early in PR #30); **16 are new in this PR**.
* **The PR diff** (`main` = `092770054`, PR #30 merged): **31 Lean files** (23 A, 8 M, +10.7k/−0.002k): the 16 new slab-11 modules,
  7 later-slab modules that landed early (`ClassFormations.{FlexibilityResidualNormImageFactor, FlexibilityResidualNormImageFibreSystem,
  FlexibilityUNCarrierBridge, UNCarrierHomologyCompact}`, `ProfiniteCup.{RestrictionNaturality, TatePosLayerCoproj,
  UNLayerFunctorialBridge}`), and 8 earlier-slab modules on `main` edited by tags and API lemmas
  (`ClassFormations.GeneralDegreeNormKernelDescent`, `ProfiniteCohomology.{CoeffColimitIso, LayerTransport, LayerTransportCokerCoeff,
  LayerTransportCont, RestrictionLimit, TateCorestrictionLimit, TateRestrictionLimitAssembly}`; 48 added lines in all). All 15 were
  measured here (§1, row 4) because the PR carries them (TechDebt §P9 rule (b)).
* **Retirement map: no row added** (`git diff 092770054 HEAD -- tasks/sources/retirement_map.json` empty). **Reshaped modules: 3
  entries added** (`ContinuousLayerTransportRes`, `CupProfinite`, `LayerTransportNaturality`: reshaped consumers missing from the
  original list, `port-profinitecohomology-l24-1`, `-l25-1`), none with a `dropped` declaration. sigdiff prints the reshaped statements
  for the reviewer: `ContinuousInfResMidColimit` 2 (`layerInfResLeftColimIso`, `layerInfResColimSquareLeft`), `CupProfinite` 2
  (`profiniteCup`, `profiniteCup_continuousInf`), `LayerTransportNaturality` 1 (`continuousLayerTransportMap_naturality`, now through
  `hSideCoeffIso`), `MixedTargetColimitIso` 4, `TatePosLayerCoproj` 1, `ContinuousLayerTransportRes` 0. **Gate/tool commits in the
  window**: none (`git log 19ed72b74..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md` empty).
* **Ledger.** 72 verdict files name a slab-11 chunk or its child: **54 `tagged`, 15 `api-lemma`, 1 `restructured`, 2 `difficult`**,
  0 `deferred`; the finalize adds 2 `tagged` (§4). Ledger-wide: 1579 verdicts (1253 tagged, 290 api-lemma, 17 restructured, 19
  difficult, 0 deferred). The PR diff adds 56 verdict files and 75 `@[implicit_reducible]` lines.

## 3. Declared `ours` rows and their verdicts (rule 3)

The gate's `declared ours 1` (captured):

| module | row | definitions → verdict |
|---|---|---|
| `ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayerFull` | `deflationHomology_transition_bridge_corLayer_hstar` | `corLayerBridgeCoeffIso` → **difficult** (`-l23-1`); `corLayerBridgeCoeffLinInv` → **difficult** (`-l24-1`); `corLayerCoeffIso`, `fixedRepCompatIso`, `fixedRepCompatLinearEquiv`, `infTransBridgeCoeff` → api-lemma |

The 4 declared **uncaptured** rows naming `ours` constants all carry `construction` annotations whose definitions hold verdicts:
`LayerTransportTermKernel.layerTransportTermShortComplex_exact_levelwise` (`finiteContCochainComplexIso`, `layerGroupEquiv`,
`homogInhomogCochainIso`, `finiteGroupCohomologyIso` → api-lemma), `TateCorestrictionNaturality.tateLayerCor_naturality_atoms_neg`
(`corLayerCoeffIso`, `deflation` → api-lemma), `…_atoms_negOne_elem` (`compatibleNormKerMap`, `corLayerCoeffIso` → api-lemma),
`ProfiniteCup.Basic.cupCoeff_infTransCoeffIso_tensorCoeff_id` (`tensorCoeff`, `Cup.cupCoeff` → api-lemma). The other 4 declared rows
are Mathlib-only: the three `HomRepProfiniteTopologyLC` rows (annotated `upstream`: `ShortComplex.leftHomologyData`,
`moduleCatHomologyIso`, `Iso.toLinearEquiv`) and `Basic.tateH0ToTateZero_comp_tateCohomologyZeroIso_hom` (no annotation; the gate does not
ask for one).

**`difficult` definitions** cited by the slab (reasons verbatim in `dashboard/definitions/<name>.json`):
* `ProfiniteCohomology.corLayerBridgeCoeffLinInv` (`port-profinitecohomology-l24-1`) — the `inv` component of `corLayerBridgeCoeffIso`;
  the seam is the identity-on-vectors closure of a fused coefficient composite inside a `groupHomology.map` chain, the shape already
  recorded for `corLayerBridgeCoeffIso`/`compatiblePairSubCoeffIso` (slab 10). Its cure is the same missing coefficient-level lemma for
  the whole composite (slab-10 report §7 item 3).
* `ClassFormations.normKerTowerFunctor` (`port-classformations-l24-1`) — a structure-instance functor whose `Sections ≃ negOneLimit A`
  datum (`normKerTowerSectionsEquiv`, a `def`) must read `(normKerTowerTypeFunctor hlc).obj U` as `normKer A U`; object-level theorems
  use the `normKerTowerFunctor_obj` rfl lemma, and the def keeps port-source's declared, annotated `.types` marker.
* `corLayerBridgeCoeffIso` (`-l23-1`) — reviewed in slab 10.

## 4. Uncaptured and `hb-timeout` rows; the annotation

**Uncaptured (8 rows in the 46 measured modules).** 3 hidden, 5 declared. The hidden rows, probed with the stored-term probe
(`PROBE_ROOT=$PWD python3 .lake/probe7d.py <Module> 40000000 <row>`):

| module | row | s0 `ours` | result |
|---|---|---|---|
| `ProfiniteCup.Basic` | `profiniteLayerCup_deflation_square_id` | `tensorCoeff`, `deflation`, `cupCoeff`, `tateCup` | `upstream-only-allowed: OK` — clean (the chunk `port-profinitecup-l26-1` had probed it the same way and dropped its marker) |
| `ProfiniteCohomology.MixedTargetColimitIso` | `mixedTargetGroupTransport_coeffCohMap_forget_fgcIso` | `continuousCohomologyCochainsTransport`, `finiteContCochainComplexIso`, `layerGroupEquiv`, `homogInhomogCochainIso`, `finiteGroupCohomologyIso` (+ `ContRepresentation.relInvariants`) | `upstream-only-allowed: OK` — clean |
| `ProfiniteCup.RestrictionNaturality` (extra) | `tateProfiniteι_comp_tateProfiniteRes` | none | `upstream-only-allowed: OK` — clean |

The declared uncaptured rows are listed in §3 (4 in the slab) plus `TateCorestrictionLimit.shapiroTateNeg_deflationTateNeg_square`
(extra, earlier-slab, `s0` with no `ours` constant).

**`hb-timeout` (8 rows, all in new `ProfiniteCohomology` modules).** The gate counts them without judging (TechDebt §P7 addendum (a)).
seamcheck does not record their names; `.lake/hbnames.py <Module>` re-runs only the strict check at the default budget and lists them
(18–19 s each, i.e. the 400 000-unit budget). Each was re-checked at 40M units with `probe7d.py`; a row whose strict `.implicit` check
passes at the higher budget needs no unfolding at all:

| module | row | 40M result |
|---|---|---|
| `ContinuousLayerTransportRes` | `layerTransportNatTrans_app_eq_forget_continuousLayerRes` | strict check **OK** (72 s) — no seam |
| `LayerTransportCochainId` | `layerTransportNatTrans_eq_conj` | strict check **OK** (40 s) — no seam |
| `LayerTransportNaturality` | `continuousLayerTransportMap_naturality` | strict check **OK** (48 s) — no seam |
| `LayerTransportNaturality` | `hSideCoeffIso_hom_comp_contLayerIso_hom` | strict check **OK** (24 s) — no seam |
| `MixedTargetColimitIso` | `mixedTargetComparison_forget_eq_layerTransport_app` | strict check **OK** (510 s) — no seam |
| `MixedTargetColimitIso` | `mixedTargetComparison_forget_eq_layerTransport` | **seam**: `upstream-only-allowed: FAIL` (ARG `Eq.mpr (id (congrArg … (forgetTopModuleCat k).mapIso (mixedTargetForgetUSideObjIso …)).inv …`), `all-s0-allowed: OK`; s0 `ours`: `mixedTargetForgetUSideIso`, `hSideWhiskerForgetIso`, `continuousCohomologyCochainsTransport`, `mixedTargetForgetUSideObjIso` |
| `MixedTargetColimitIso` | `mixedTargetForgetUSide_naturality` | strict check **OK** (27 s) — no seam |
| `TateCorestrictionNaturality` | `tateLayerCor_naturality_atoms_zero` | **seam**: `upstream-only-allowed: FAIL` (ARG `Eq.refl ↑↑((compatibleInvariantsMap (corLayerEquiv H U).symm (corLayerCoeffIso hUH)) …)`), `all-s0-allowed: OK`; s0 `ours`: `corInvariants`, `deflationTateZero`, `fixedRepCompatLinearEquiv`, `fixedRepCompatIso`, `corLayerCoeffIso`, `deflation` |

**The two fixes** (each committed the moment it was verified; both modules rebuilt):
* `TateCorestrictionNaturality.tateLayerCor_naturality_atoms_zero` (commit `838df9bfb`, proof-only): the proof ended in `rfl` on
  "both coercion chains are the identity on `x.1.1`", i.e. by unfolding `compatibleInvariantsMap`, `corLayerCoeffIso`,
  `infTransCoeffIso`, `fixedRepCompatIso`. Replaced by `conv_lhs => rw [compatibleInvariantsMap_coe, corLayerCoeffIso_hom_hom_coe,
  compatibleInvariantsMap_coe, infTransCoeffIso_hom_hom_apply_coe]` and `conv_rhs => rw [compatibleInvariantsMap_coe,
  fixedRepCompatIso_hom_apply_coe, corLayerCoeffIso_hom_hom_coe]` — the legs' existing `_coe` lemmas (their verdicts are `api-lemma`;
  no verdict file needed for a repointed consumer). Strict `.implicit` check now **OK** at 40M units with nothing allowed (39 s).
* `MixedTargetColimitIso.mixedTargetComparison_forget_eq_layerTransport` (commit `35952bf2b`): the proof `simp only`-unfolds
  `mixedTargetForgetUSideIso` (`NatIso.ofComponents` of `mapIso`s) and `hSideWhiskerForgetIso` (`Iso.refl _`), neither of which had a
  verdict. Both are transparent wrappers: tagged `@[implicit_reducible]`, verdict files `tagged` (task `port-slab-11-finalize`).
  Strict check now **OK** at 40M units (133 s). The module has no dependents.

Both modules came from chunks that closed with `hb-timeout` rows unjudged (`port-profinitecohomology-l25-1`, `-l25-1-1`), although
`-l24-1`'s lessons had already asked for the probe. Four of the six clean `hb-timeout` rows and both seams are plain heartbeat
artefacts at the default budget (18–19 s); the strict check at 40M is the cheap first test (24–510 s per row).

**Def-level marker (TechDebt §P3's blind spot).** `ClassFormations.TransitionNormColumnLimitSystem.transitionColumnNegOneSystem` (a
slab-11 module, on `main` since PR #30) carries `set_option backward.isDefEq.respectTransparency.types false in` with no annotation.
A scratch compile without it fails the `map_id`/`map_comp` fields (`Subtype.ext (layerNormTransition_refl ↑y)`: application type
mismatch; `Submodule.mapQ_apply` unused), so it is load-bearing. Our wrappers `repNormKerRep`/`repAugInNormKer` are already tagged
(verdicts exist); what remains is Mathlib's `Rep.subrepresentation` carrier. Annotated
`CFT.ClassFormations.TransitionNormColumnLimitSystem::backward.isDefEq.respectTransparency.types=false::transitionColumnNegOneSystem`,
`cause: upstream`, `needs: [Rep.subrepresentation]`. The other def-level marker in the slab (`normKerTowerSectionsEquiv`) is annotated.
Three `maxHeartbeats 400000` markers in `TateCorestrictionNaturality` (`tateLayerCor_naturality_atoms_{negOne_elem,neg,zero}`) have no
annotation; the gate asks for none (two of the three theorems carry annotated transparency markers).

## 5. Per-module measurements (`.lake/slab-11-seams.json`)

`on main` = present at `092770054`. `erw` and `set_option … in` count occurrences outside comments. The 4 `erw` in `ProfiniteCup.Basic`
each carry a comment with the `rw` failure (`port-profinitecup-l26-1`). `thms` is seamcheck's `checked`; the gate's count (235) leaves out
definitional API lemmas.

| module | on `main`? | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityResidualTransitionFunctoriality` | main | 116 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NormSystemMittagLeffler` | main | 259 | 5 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 1 |
| `ClassFormations.ResidualHomologyCompact` | main | 252 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ResidualHomologyFibreSet` | main | 174 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TransitionNormColumnDelta` | main | 110 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TransitionNormColumnDeltaExact` | main | 385 | 11 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TransitionNormColumnDeltaMap` | main | 527 | 7 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TransitionNormColumnLimitSystem` | main | 359 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 |
| `Cup.TateNegCupClass` | main | 276 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerHomologyTransitionContinuous` | main | 84 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.HomRepProfiniteTopologyLC` | main | 207 | 6 | 3 | 0 | 3 | 0 | 0 | 1 | 0 | 3 |
| `Duality.ProfiniteAssembly` | main | 249 | 3 | 0 | 0 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResMidColimit` | new | 270 | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ContinuousLayerTransportRes` | new | 158 | 2 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `ProfiniteCohomology.CupProfinite` | new | 155 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayerFull` | new | 701 | 10 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 3 |
| `ProfiniteCohomology.LayerTransportCochainId` | new | 260 | 5 | 0 | 0 | 0 | 0 | 1 | 5 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportCokerCochainColim` | new | 436 | 9 | 7 | 7 | 0 | 0 | 0 | 4 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportColimHomologyU` | new | 245 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportHSideOrdinaryColim` | new | 131 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportNaturality` | new | 194 | 4 | 0 | 0 | 0 | 0 | 2 | 2 | 0 | 0 |
| `ProfiniteCohomology.LayerTransportTermKernel` | new | 750 | 17 | 8 | 7 | 1 | 1 | 0 | 9 | 0 | 1 |
| `ProfiniteCohomology.MixedTargetColimitIso` | new | 578 | 11 | 5 | 5 | 0 | 1 | 3 | 5 | 0 | 0 |
| `ProfiniteCohomology.TateCorestrictionLimitAssembly` | new | 192 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.TateCorestrictionNaturality` | new | 973 | 21 | 8 | 6 | 2 | 2 | 1 | 0 | 0 | 8 |
| `ProfiniteCohomology.TateRestrictionLimitPi` | new | 101 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.Basic` | new | 2858 | 55 | 29 | 27 | 2 | 2 | 0 | 5 | 4 | 3 |
| `ProfiniteCup.CompatLeibnizCore` | new | 452 | 8 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCup.DeflationFiberSum` | main | 1199 | 24 | 10 | 10 | 0 | 0 | 0 | 2 | 0 | 3 |
| `ProfiniteCup.DeflationTateNeg` | main | 369 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.DeflationTateNegOne` | main | 85 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **13105** | **243** | **94** | **85** | **9** | **6** | **8** | **41** | **4** | **23** |

Seam totals (`seam_report.py`): 94 strict failures (40.0 % of 235), declared 9, hidden 85; buckets (hidden only): ours **0**, upstream 17,
convention 65, unknown 2; all failures: ours 1, upstream 20, convention 65, unknown 6; 2 `:= rfl` API lemmas excluded. Top non-convention
upstream constants: `Inhabited.default` ×4, `ShortComplex.leftHomologyData` ×4, `Rep.quotientToInvariantsFunctor` ×4,
`Representation.subrepresentation` ×3.

PR-window extras (`.lake/pr-extra-seams.json`, 15 modules, 5.5 kloc): 106 rows, 59 strict failures, declared 10, hidden 49 (all
upstream-only), 2 uncaptured (§4), 0 hb-timeout; 32 `implicit_reducible`, 3 `erw` (2 in `TatePosLayerCoproj`, 1 in `TateCorestrictionLimit`,
each commented).

## 6. Long proofs

Each chunk answered the three questions in its notes; no proof > 200 lines landed. `port-profinitecohomology-l25-1` extracted the
`atoms_neg` degree descents of `TateCorestrictionNaturality` (224 → 95 lines, commit `c74a7c9f7`) and replaced an `rfl` ladder by
`corLayer{Source,Target}Diagram` `_map` lemmas; `port-profinitecup-l26-1` turned `exists_profiniteCupPairingPos`'s tail into an `rw` chain
that passes `.implicit` outright.

## 7. For the PR reviewer

1. The finalize's changes (§4): `TateCorestrictionNaturality.lean` (closing `rfl` → `_coe` rewrites), `MixedTargetColimitIso.lean`
   (two tags) with their two verdict files, and the one `upstream` annotation in `dashboard/annotations.json`.
2. The 10 reshaped statements sigdiff prints (§2), and the 3 `reshaped_modules.json` entries added by chunks.
3. The two `difficult` verdicts of §3; `corLayerBridgeCoeffLinInv` joins `corLayerBridgeCoeffIso`/`compatiblePairSubCoeffIso` on the
   same missing coefficient-level composite lemma — still the one follow-up worth filing across restriction and corestriction sides.
4. The 8 `hb-timeout` rows (§4): seamcheck records only their count; this finalize listed them with a strict-only re-run. The probe
   scripts (`hbprobe7c/d/e`, `hbnames`) still live in `/tmp` and `.lake/` (TechDebt §P7 addendum (a) asks for `dashboard/tools/`).
5. Of the 100 `status: complete` task files with a `Lessons:` block and no `harvested:` line, 10 were
   harvested (TechDebt §P11): the 9 completed in this window and `port-slab-10-finalize`, whose bullets the operator had checked before PR #30; the other 90 (slabs 1–9 chunks, the slab-2–9 finalizes, the `sorry-*` fills) predate the window and were
   covered by the 2026-10-02 lessons audit (§F38); they are left unmarked rather than credited to this finalize.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --out .lake/slab-11-seams.json <the 31 landed modules>` — started
  2026-10-02 21:17 CEST, finished 21:41 (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 8`; the tail was
  `Duality.HomRepProfiniteTopologyLC`, 21 min of minimisation on 3 declared rows, and `ProfiniteCup.Basic`, 17 min).
* `seamcheck.py … --out .lake/pr-extra-seams.json <15 PR-window modules>` (in parallel, 21:18–21:35).
* `PORT_GATE_BASE={port/cft,092770054} python3 scripts/port_gate_check.py seams <json>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-11-seams.json --repo slab=.`
  (`dashboard/convention.json` has no `summary` key and is rejected as `--mathlib`).
* Probes: `.lake/hbnames.py <Module>` (strict-only re-run naming the `HB-TIMEOUT` rows), `.lake/strict40.py <Module> 40000000 <rows…>`
  (strict-only check at 40M, filtered to the rows), `PROBE_ROOT=$PWD python3 .lake/probe7d.py
  <Module> 40000000 <rows…>` (= `/tmp/hbprobe7d.py`); logs `.lake/probe-*.log`, rows `.lake/seamcheck/hbprobe7d-*.rows`.
* Marker scan: `.lake/markers.py`; scratch compile `lake env lean .lake/scratch/TNCLS.lean`.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`.
