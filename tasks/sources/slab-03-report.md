# Slab 3 — PR report (`port/cft`, 49 modules) — complete

Written by task `port-slab-03-finalize`, session 1, 2026-09-30 (worktree `worktree_000137`, HEAD `ff2dfd5e6`).
Scope: the 17 chunk tasks `port-*-l03-*` / `port-*-l04-*` of slab 3 and their two children
(`port-profinitecohomology-l04-1-{1,2}`), verified **as a unit** against `PORT_STANDARD.md` §3.
**Status: mergeable.** Against both the worker base (`port/cft`) and the PR base (`git merge-base main HEAD` =
`57b9180c8`) the slab reads `319 theorems in 49 module(s); hidden ours 0; declared ours 1`; the declared row
is annotated and its two definitions carry complete (`difficult`) verdicts; every uncaptured row with `ours`
constants in its raw trace is resolved (§4). No Lean was changed by this task; one annotation was added (§4.2).

## 1. Verdict and checks

The PR base is `57b9180c8` (`main` = `f2dd4e4d2`, the merge of PR #21). The PR is the whole branch: **203 Lean
files** (141 new, 62 pre-existing files edited) at `ff2dfd5e6`. Of this slab's 49 modules, 44 are new in the
PR, 1 (`Triviality.FreeResolution`) went out in PR #21 and is edited again, and 4 went out in PR #21 unchanged
(`Foundations.ResBarComparisonTranspose`, `Foundations.ResBarComparisonLift`,
`Foundations.CoindHomDualityLeafAssembly`, `Triviality.TorTorsion`).

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (4213 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`; 494 task files valid; the 5 checker self-tests OK) |
| sorry census | `python3 scripts/sorry_check.py --check` | 0 licensed sorries (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py global-options <203 files>` | OK — none added (9 inherited lines in pre-existing files) |
| rule 5 (warnings) | `port_gate_check.py warnings` on a log rebuilt from the 203 files' lake `.trace` logs | **0** warnings (no trace holds a `warning`/`error` entry) |
| rule 5 (statements) | `sigdiff port-source <141 new>` + `sigdiff 57b9180c8 <62 pre-existing>` | OK — preserved; **19 reshaped** modules print 164 statements (§6 item 2) |
| rules 2-4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-03-seams.json <49 files>` | `319 theorems in 49 module(s); hidden ours 0; declared ours 1` → rules 2-4 OK |
| rules 2-4, PR view | `PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-03-seams.json <49 files>` | `319 theorems in 49 module(s); hidden ours 0; declared ours 1` → rules 2-4 OK |
| slab-level ledger check | every `ours` row, captured or not (`python3 tasks/sources/slab-02-analyse.py .lake/slab-03-seams.json`) | OK — §4 |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --timeout 3600 --out
.lake/slab-03-seams.json <the 49 landed modules>` — one uninterrupted run, 2026-09-30 23:15–23:22 UTC (7 min),
`timed_out 0`, `partial 0`, `script_errors 0`, `unmeasured []`, checker at `ff2dfd5e6`. A first run over the 55
names of the task description (23:07–23:14) gave identical rows for the 49 and six `script_errors` for the
re-levelled modules (§2), which `port_gate_check.py seams` rightly refuses as unmeasured.

## 2. What is in the slab, and what is not

* **49 modules landed** of the 55 named in this task. Six were re-levelled by the operator (each imports a
  part aggregator, so the generator's level was wrong): `FiniteReciprocity.Naturality`,
  `FiniteReciprocity.NaturalityGroupIso` → `port-finitereciprocity-l48-1`; `FiniteReciprocity.NakayamaMapNaturality`,
  `FiniteReciprocity.NaturalityGroupIsoZMod` → `port-finitereciprocity-l49-1`;
  `ClassFormations.FiniteNakayamaTatePontryagin` → `port-classformations-l47-3`/`-l49-3`;
  `ClassFormations.FiniteNakayamaTateReciprocity` → `port-classformations-l48-2`. The two FiniteReciprocity
  chunks of this slab are empty and complete.
* The PR carries **158 Lean files outside the slab** (97 new modules of other slabs that landed early — slab 2's
  18 new ones included — and 61 further edited pre-existing files). They pass rule 1 / rule 5 above; their seams
  belong to their own slabs' finalize tasks (each was gate-checked on landing). Not re-measured here.
* No open task in the slab's tree: all 17 chunks and both children are complete. The ledger holds **no
  `deferred` verdict** at all (checked over every file in `dashboard/definitions/`).

## 3. Slab totals (seams), `.lake/slab-03-seams.json`

* 49 modules, 12 476 lines, theorems checked **319**, strict-check failures **142** (44.5%; Mathlib's own noise
  floor 30.6%): declared 9, hidden 133; `hb_timeout` 0; `fail_default_fail` 8.
* `ours` rows (a `needs_ours` entry): captured hidden **0**, captured declared **1**
  (`TateNegOneCounitConj.cosetSumModHomZero_eq_homologyIsoOp_hom_conj`), uncaptured **4** (§4.1).
* **13 rows are `captured: false`**; 4 have `ours` constants in their raw trace. The gate skips them; §4.1 checks
  each by hand. The other 9 have no `ours` constant in the raw trace, which is a superset of the load-bearing
  set, so they cannot hide an `ours` seam.
* `checked = 0` in three modules (`FiniteLayerPontryaginBridge`, `AlgDualPontryagin`, `LayerAgreement`): each
  file declares one `def` and no theorem or instance (grepped), so the zero is real.
* 82 `implicit_reducible` occurrences in the 49 files. **111 verdict files** name a slab-3 task (96 `tagged`,
  11 `api-lemma`, 4 `restructured`; **no `difficult`, no `deferred`**). 29 of the 96 `tagged` verdicts are for
  definitions in 16 already-landed modules outside the slab (largest: `ProfiniteInverseLimit` 5,
  `HomologyDuality` 4; see §6 item 5). The 4 `restructured`: `fixedPreimage` (`port-classformations-l03-1`),
  `resLayerCohH2Iso`, `groupCohomologyIsoOfCompatiblePair`, `cochainsIsoOfCompatiblePair`
  (`port-classformations-l04-1`: an `rw` with the rfl-lemma replaced `simp only`, no tag needed).
* 7 `erw` in 3 modules: `Cup.TateComparison` 3 (new; two with the `rw` failure at the site, the third inside
  `linearYonedaBarStandardIso`'s differential field, whose annotation quotes the failure), and 4 in the two
  on-main Foundations modules (inherited).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows

| module | theorem | row | `needs_ours` | verdicts | annotation |
|---|---|---|---|---|---|
| `ProfiniteCohomology.TateNegOneCounitConj` | `cosetSumModHomZero_eq_homologyIsoOp_hom_conj` | declared (`.types`), captured | `CompleteResolution.homologyIsoOp`, `CompleteResolution.homotopyEquiv` | `difficult` both (`port-foundations-p15-seamtags`) | `construction` (`port-profinitecohomology-l03-3`) |

The other 8 declared rows have Mathlib-only load-bearing sets and are all annotated `upstream` (`Cup.TateComparison`
`inhomogeneousCochainsStandardIso_hom_f{,_zero}`, `FiniteGroupCohomology.finiteGroupCohomologyIso_groupHom_naturality`,
`TateDeltaNegOneSeam.tateδNegOne_seam`, `TateNormSnakeInputHom.{tateComplex_homologyπ_zero_eq,
tateNormSnake_comm₂₃_seam}`) or `construction` (the two inherited Foundations rows below). No captured hidden
`ours` row.

### 4.1 Uncaptured rows with `ours` in the raw trace (4) — all resolved

| module | theorem | `ours` in raw trace | PR status | resolution |
|---|---|---|---|---|
| `Cup.TateComparison` | `componentNegEquiv_transposeE` (hidden) | `Rep.ofMulActionDualIso` (`api-lemma`) | new | re-measured with `maxRecDepth 20000` (`.lake/seamprobe_rd.py`, the §20 recipe): load-bearing set Mathlib-only (`MonoidAlgebra.lsingle`, `Finsupp.lsingle`, `MonoidAlgebra.coeff*`, …), `needs_ours []` |
| `Cup.TateComparison` | `componentNegEquiv_transposeComm` (hidden, no `ours` in trace; probed alongside) | — | new | same probe: `[Equiv.trans, Linear.leftComp, LinearEquiv.trans]` |
| `Foundations.ResBarComparisonLift` | `resBarToBarComponent_zero_comp_ε` (declared) | `Rep.freeDualIso` (`api-lemma`) | on main, unchanged | annotated `construction`; inherited, not charged |
| `Foundations.ResBarComparisonTranspose` | `resBarToBarComponent_comm`, `kLinearDualFunctor_map_resBarToBarComponent` (hidden) | `Rep.freeDualIso` (`api-lemma`) | on main, unchanged | inherited (went out in PR #21), definition has a verdict; a raised-`maxRecDepth` probe did not finish within 600 s, so not re-minimised here |

### 4.2 A declared marker the checker cannot see (annotated by this task)

`TateNormSnakeInputHom.tateNormSnakeInputHom` is a `def` (the `SnakeInput.Hom` assembly) carrying
`set_option backward.isDefEq.respectTransparency false in`, carried over from port-source (which has the same
marker on it), but not in the port chunk's list of load-bearing markers it annotated. seamcheck measures Prop-typed constants only, so neither the gate nor
the ledger check sees it, and it had no annotation. Removal test (a copy without the marker,
`lake env lean .lake/scratch/TNSIH.lean`): the three `comm₂₃` components fail with `Type mismatch` at `exact
tateNormSnake_comm₂₃_seam T.Xᵢ`. Annotated `upstream` (same family as the annotated lemma
`tateNormSnake_comm₂₃_seam`, whose measured set is Mathlib-only) in `dashboard/annotations.json`. The other
def-level markers of the slab (`TateComparison.linearYonedaBarStandardIso`,
`FiniteGroupCohomology.finiteGroupCohomologyNatIso`) were already annotated.

## 5. Per-module measurements

`PR` = status against `57b9180c8`. `hid-ours`/`decl-ours` count captured rows with `needs_ours` (what the gate
judges); uncaptured rows are §4.1's. `tags` = `implicit_reducible` occurrences in the file; `erw` outside comments.

| module | PR | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `ours` | tags | `erw` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.FiniteLayerDeflation` | new | 820 | 30 | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 9 | 0 |
| `CFT.ClassFormations.FiniteLayerPontryaginBridge` | new | 59 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FiniteSyzygy` | new | 139 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.InvariantsCompact` | new | 210 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.ProfinitePSylowExact` | new | 111 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.ProfinitePSylowRetraction` | new | 636 | 23 | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 10 | 0 |
| `CFT.ClassFormations.RestrictionLayerCoeff` | new | 336 | 5 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.RestrictionLayerSubstrate` | new | 185 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.TateLESLimitExact` | new | 102 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TorsionCharacterPontryaginBridge` | new | 199 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UniversalNormLimits` | new | 1030 | 26 | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.WholeGroupLayers` | new | 268 | 8 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.Cup.DiagonalDifferentialNeg` | new | 147 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalMixedLHS` | new | 114 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateComparison` | new | 890 | 22 | 14 | 12 | 2 | 0 | 0 | 3 | 1 | 5 | 3 |
| `CFT.Duality.AlgDualPontryagin` | new | 63 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Foundations.CoindHomDualityLeafAssembly` | on main | 207 | 2 | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 0 | 3 |
| `CFT.Foundations.ResBarComparisonLift` | on main | 170 | 7 | 5 | 4 | 1 | 0 | 0 | 1 | 1 | 1 | 0 |
| `CFT.Foundations.ResBarComparisonTranspose` | on main | 221 | 6 | 4 | 4 | 0 | 0 | 0 | 3 | 2 | 3 | 1 |
| `CFT.ProfiniteCohomology.Colimit` | new | 146 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ColimitReflect` | new | 191 | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousCohomologyBiproductZero` | new | 106 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousCohomologyTransportFinite` | new | 114 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInducedAcyclic` | new | 670 | 21 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInducedLayerAcyclic` | new | 238 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInducedRestrictionModule` | new | 247 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResShiftLayerDeltaNat` | new | 203 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResShiftLayerFunctor` | new | 268 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInvariantsEv1` | new | 400 | 18 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ProfiniteCohomology.FiniteDiscreteComparison` | new | 143 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.FiniteGroupCohomology` | new | 515 | 9 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.HomologyDualityChains` | new | 226 | 3 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroBarBridge` | new | 120 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroDegOneAssembly` | new | 95 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroFADelta` | new | 99 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.IndIsoBaseDegree` | new | 163 | 4 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 4 | 0 |
| `CFT.ProfiniteCohomology.LayerAgreement` | new | 72 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.LayerCohIsoNaturality` | new | 134 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ShapiroHomologyDelta` | new | 115 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateCoindNegOneNaturality` | new | 149 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateDeltaNegOneSeam` | new | 83 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneCorestriction` | new | 217 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneCounitConj` | new | 122 | 1 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroConj` | new | 155 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNormSnakeInputHom` | new | 298 | 9 | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.FreeResolution` | edited | 446 | 17 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 9 | 0 |
| `CFT.Triviality.HomTensorTor` | new | 529 | 16 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 11 | 0 |
| `CFT.Triviality.Step1` | new | 132 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.TorTorsion` | on main | 173 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| **total (49 modules)** | | **12476** | **319** | **142** | **133** | **9** | **0** | **1** | **13** | **4** | **82** | **7** |

## 6. What the PR reviewer should look at

1. **§4.0/§4.2** — the one declared `ours` row (a `difficult` pair from slab 1's Foundations payload, cured by
   the existing `homologyIsoOp_{hom,inv}_eq_*` API where consumers use it) and the def-level marker this task
   annotated.
2. **Reshaped statements (Edison's TopRep ruling, option b).** Over the whole PR diff `sigdiff` prints **164
   statements for 19 modules**, the same set as slab 2's report. This slab's seven: `ContinuousInducedAcyclic` 22,
   `ContinuousInvariantsEv1` 22, `ContinuousCohomologyBiproductZero` 5 (+3 recorded drops),
   `FiniteGroupCohomology` 4, `ContinuousCohomologyTransportFinite` 2, `LayerAgreement` 1, `ColimitReflect` 0.
   Check each against `tasks/sources/CONTCOHOM_TOPREP.md` §2.
3. **Scoped linter suppressions**: four `set_option linter.unusedVariables false in` keep port-source binder
   names that the proofs no longer use (rule 5 forbids renaming them to `_h`): `ProfinitePSylowRetraction`
   `presentation_toMul_val` (`p`), `layerQuotHom` (`p`), `retLimitHom_mdvd` (`hm`); `UniversalNormLimits`
   `layerNormTransition` (`h`). Not file-level, so rule 1 passes; they are statement items for Edison, like
   slab 2's fake-used hypotheses.
4. **Declarations over 40 lines** (14 in the 49 files, counted by script, none over 100): each carries the
   three-questions comment except the `def tateNormSnakeInputHom` (55 lines, three `comm` fields of three
   ≤ 7-line per-component blocks; no single tactic block exceeds 20 lines). Longest: `TateComparison`
   `componentNegEquiv_transposeComm_zero` (88), `ContinuousInducedLayerAcyclic.contIndFixedIso` (89),
   `ContinuousInducedAcyclic.resContIndIso` (79). `port-classformations-l03-1` cut `tateZeroDenom_isClosed`
   71 → 34 and extracted `addOrderOf_ofMul_map_dvd_exponent` (four copies), `retLimitHom`/`inducedLimitHom`
   112 → 45.
5. **Tags in landed modules.** 29 `tagged` verdicts of slab-3 tasks are for definitions in 16 pre-existing
   files (`ProfiniteInverseLimit` 5: `quotientLimit`, `quotientDiagram`, `presentation`, `mulEquivQuotientLimit`,
   `asProfiniteGrp`; `HomologyDuality` 4; `AxiomsSubstrate`, `UniversalNorms`, `DiagonalPlusMinus`,
   `CompleteResolutionSeam`, `HMinusTwoNaturality`, `LayerPontryaginDual` 2 each; `LevelCompact`,
   `CompleteResolutionInstances`, `CompleteResolutionInstancesRestricted`, `CompleteStandardComplex`, `Deflation`
   (`truncHomD`), `FiniteLayerCocone`, `HomologyDualityTermIso`, `NegativeStandardComplex` (`negD`) 1 each). Each has
   a verdict file; the wrapper licence (Part II §8) is the reviewer's call. `port-classformations-l03-1`
   removal-tested six bundled-hom tags (`retLimitHom`, `inducedLimitHom`, `layerQuotHom`, `layerNormToTop`,
   `deflationPreimageHom`, `deflationLayerCoeffLinearEquiv`): each is load-bearing.

## 7. Outside the slab (informational)

The 158 non-slab Lean files of the PR diff pass rule 1 and rule 5 (§1). Their seams are their own slabs' finalize
work; slab 2's 18 new modules were measured in `tasks/sources/slab-02-report.md`.

## 8. Retirement-map entries added by slab-3 chunks

| removed | replacement | reference | task |
|---|---|---|---|
| `(continuousCohomology k G n).obj` | `continuousCohomology n` | §B, §C12; the `k H n` row exists, the map substitutes on spelling | `port-profinitecohomology-l03-1` (commit `516ba7a8d`) |
| `CFT.Foundations.tateδ` | `TateCohomology.δ` | §C4, commit `79319596f`; the bare row cannot match after a dot | `port-profinitecohomology-l04-2` (commit `18035ce94`) |

## 9. Per-chunk summary (detail in each task's `notes:`)

* `port-classformations-l03-1` (2 sessions): 29 tags + `fixedPreimage` restructured as a tagged structure literal
  (three BUMP A.1 markers gone); `_val` rfl-lemmas; §C18 ladders removed on review.
* `port-classformations-l03-2`: 4 tags, one `api-lemma`; `subgroupOf_mono` in a wrapper's body.
* `port-classformations-l04-1`: 10 tags, 3 `restructured` (`simp only [rfl-lemma]` → `rw`), 3 `api-lemma`.
* `port-cup-l03-1`: 11 tags, incl. `negD`, `truncHomD`, `truncHomTermLEquiv`, `completeStandardComplexConnectData`
  in landed modules; two declared `upstream` rows, 3 `erw` kept.
* `port-cup-l04-1`: dead bump-era markers deleted.
* `port-duality-l03-1`, `port-foundations-l03-1`, `port-foundations-l04-1`, `port-triviality-l03-1`,
  `port-triviality-l04-1`: 0 + 3 + 2 + 7 + 14 verdicts (the Foundations and TorTorsion modules went out in PR #21).
* `port-finitereciprocity-l03-1`, `-l04-1`: emptied by the re-level (§2).
* `port-profinitecohomology-l03-1`: FiniteDiscreteComparison map row; 4 `api-lemma`, 2 tags.
* `port-profinitecohomology-l03-2`: 10 tags; `midShortComplex`'s rfl ladders deleted.
* `port-profinitecohomology-l03-3`: three declared rows annotated; named private local instances.
* `port-profinitecohomology-l04-1` (+`-1-1` `ContinuousInvariantsEv1`, `-1-2` `ContinuousInducedAcyclic`, both
  reshaped onto `TopRep`): 5 tags, one `api-lemma`.
* `port-profinitecohomology-l04-2`: `CFT.Foundations.tateδ` map row; dead `maxHeartbeats` and `rfl` iso ladders
  after `restrictedTateComplexHomologyIso`'s tag.

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4213 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
bash .lake/pr-checks.sh      # rule 1 / warnings (from .trace logs) / sigdiff over the 203 PR files, base 57b9180c8
python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 12 --timeout 3600 \
        --out .lake/slab-03-seams.json $(cat .lake/slab03-cftmods.txt)      # the 49 landed modules, 7 min
F=$(cat .lake/slab-03-files.txt)
PORT_GATE_BASE=port/cft  python3 scripts/port_gate_check.py seams .lake/slab-03-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=57b9180c8 python3 scripts/port_gate_check.py seams .lake/slab-03-seams.json $F   # rules 2-4 OK
python3 tasks/sources/slab-02-analyse.py .lake/slab-03-seams.json   # every needs_ours row, its verdicts, annotations
python3 .lake/seamprobe_rd.py CFT.Cup.TateComparison componentNegEquiv_transposeE   # scripts/seamprobe.py + maxRecDepth 20000
```

`.lake/` is gitignored; this report is the durable record. `.lake/pr-checks.sh` rebuilds the warnings log from
`.lake/build/lib/lean/**/<Module>.trace` (`log` entries of level `warning`/`error`): the stored build logs of the 203
files, independent of which modules the last `lake build` actually recompiled.
