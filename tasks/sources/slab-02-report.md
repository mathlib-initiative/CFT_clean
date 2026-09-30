# Slab 2 — PR report (`port/cft`, 49 modules) — **BLOCKED on `port-slab-02-fix-{1,2,3}`**

Written by task `port-slab-02-finalize` on 2026-09-30 in worktree `worktree_000080` (HEAD `a0daa978c` + this
task's commits). Scope: the 13 chunk tasks `port-*-l02-*` of slab 2 and their 8 children, verified **as a unit**
against `PORT_STANDARD.md` §3. **Status: not yet mergeable** — the slab-level ledger check (§4) found three groups
of seams that the gate cannot see and whose definitions have no verdict. They are filed as
`port-slab-02-fix-1..3`; this report is final except for §3/§4 numbers, which the next session of this task
re-measures after those land.

## 1. Verdict and checks

The PR base is the merge base with `main`, `57b9180c8` (`main` = `f2dd4e4d2`, the merge of PR #21, whose Lean
tree equals `57b9180c8`'s). The PR diff has **57 Lean files**: 33 new (18 of this slab's modules + 15
level-3+ modules that landed early, §2) and 24 pre-existing files edited (mostly tags in landed modules).

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (3728 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** (no changed Lean files vs `port/cft`; 473 task files valid; checker self-tests OK) |
| sorry census | `python3 scripts/sorry_check.py --check` | 4 licensed sorries (baseline 6), 0 bare, 0 axioms |
| rule 1 (file-level options) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py global-options <57 files>` | OK — none added (3 inherited lines in pre-existing files) |
| rule 5 (warnings) | `port_gate_check.py warnings .lake/port-gate-build.log <57 files>` | **0** linter warnings |
| rule 5 (statements) | `sigdiff port-source <33 new>` + `sigdiff 57b9180c8 <24 pre-existing>` | OK — preserved; 6 **reshaped** modules print 76 statements for the reviewer (§6) |
| rules 2–4 (seams) | `PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-02-seams.json <49 files>` | `542 theorems in 49 module(s); hidden ours 0; declared ours 1; mode attempt` → rules 2-4 OK |
| **slab-level ledger check** (this task, §4) | uncaptured rows of `.lake/slab-02-seams.json` read by hand | **FAIL** — 10 uncaptured rows with `CFT.*` constants in their trace; 9 of them (3 modules) cite definitions with no verdict |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 3600 --out
.lake/slab-02-seams.json <the 49 modules>` — one uninterrupted run, 2026-09-30 14:34–15:01, `timed_out 0`,
`partial 0`, `unmeasured []`. Buckets: `python3 dashboard/tools/seam_report.py --mathlib
/tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-02-seams.json --repo slab=.` (`dashboard/convention.json`
is the constant list, not a seamcheck output, so it cannot be `--mathlib`; the 642-module run it names was used).

## 2. What is in the slab, and what is not

* **49 modules landed** of the 50 named in this task.
* `CFT/FiniteReciprocity/Reciprocity.lean` — **not** in slab 2: it imports part aggregators, real import level 47;
  re-levelled to `port-finitereciprocity-l47-1` (chunk `port-finitereciprocity-l02-1` is empty).
* 31 of the 49 modules already went out in PR #21 (they landed early, slab-1 report §2); 18 are new in this PR.
* The PR also carries **15 level-3+ modules that landed early**: `ClassFormations/{FiniteLayerDeflation,
  FiniteLayerPontryaginBridge, FiniteSyzygy, InvariantsCompact, ProfinitePSylowRetraction}`,
  `Cup/{DiagonalDifferentialNeg, DiagonalMixedLHS, DiagonalSeamSubstrate, TateComparison}`,
  `Duality/AlgDualPontryagin`, `ProfiniteCohomology/{ContinuousCohomologyTransport, DiscreteContinuousComparison}`,
  `Triviality/{HomTensorTor, HomVanish, Step1}`. Not slab-2 scope and not analysed below; they pass rule 1 / rule 5
  above. A seamcheck of them plus the 21 edited landed modules is in `.lake/slab-02-extra-seams.json` (§7).
* Open task in the slab's tree: `port-profinitecohomology-l02-4-1` (land the verified `gNegOne` tag; its seam is
  declared, annotated and backed by a `deferred` verdict naming that open task — rule 3 is satisfied).

## 3. Slab totals (seams), `.lake/slab-02-seams.json`

* 49 modules, 20 528 lines, theorems checked **542**, strict-check failures **226** (41.7%; Mathlib's own noise
  floor is 30.6%): declared 36, hidden 190; `hb_timeout` 0.
* Failures bucketed by `seam_report.py` (definitional API lemmas excluded; it files uncaptured rows under
  `unknown` or by their raw trace, so its `ours` count is not the §4 check): **ours 1** (declared: `PElementary.restrictHom_surjective` on
  `ihomShortComplex`, `api-lemma` verdict), upstream 91, convention 107, unknown 18; hidden only: **ours 0**,
  upstream 72, convention 103, unknown 10. Definitional API lemmas excluded: 9.
* **19 rows are `captured: false`** (leave-one-out minimisation failed; `needs` is the raw trace). The gate
  skips them entirely (`port_gate_check.py` `cmd_seams`: `if not f.get("captured"): continue`). Ten have `CFT.*`
  constants in the trace — §4.
* **Unmeasured theorems:** seamcheck's `internalName` filter skips every name containing `_eq_` and every
  `private` declaration: 36 + 39 of the slab's 557 theorems/lemmas (`PrimeToPTorsionVanish` reads `checked = 0`).
  Filed as `port-slab-02-finalize-1` (tool change, operator decision; not a dependency of this task).
* 124 `implicit_reducible` tags live in the 49 files; **206 verdict files** name a slab-2 task (189 `tagged`,
  16 `api-lemma`, 1 `deferred`; **no `difficult`**) — most of the tags are in landed Foundations/ProfiniteCohomology
  modules (§5).
* 50 `erw` in 6 modules; 36 of them without a site comment (§6 item 3).

## 4. The slab-level ledger check (rule 3) — what fails

Declared captured `ours` seams: 1, `CFT.Triviality.PElementary::restrictHom_surjective`
(needs `ihomShortComplex` `api-lemma`, `ihomPrecomp` `tagged`) — complete.

Every `captured: false` row whose trace names a `CFT.*` definition:

| module | theorem | declared? | `CFT.*` in trace | verdicts | owner |
|---|---|---|---|---|---|
| `HomologyRestrictionShapiroDesc` | `coinvChangeHom_dNext`, `coinvChangeHom_map_comp` | yes, **unannotated** | `coinvChangeHom` | **none** | `port-slab-02-fix-1` |
| `HomologyRestrictionShapiroDesc` | `stepCLhsComm` | yes, **unannotated** | `barFreeMapφ`, `barMapφ`, `stepCPsiRelabel` | **none** | `port-slab-02-fix-1` |
| `HomologyRestrictionShapiroDesc` | `DfUnderlying_mk`, `indBaseChangeUnderlying_{mk,indVmk}`, `barCoinvψUnderlying_mk` | hidden | the four `*Underlying` defs | **none** | `port-slab-02-fix-1` |
| `TateNegOneShapiroReadOff` | `readOffChainMap_negOne_eval` | yes, annotated | 11 defs; `f`, `fNeg`, `fNegDown`, `fNegMid`, `fNegMidMap`, `fNegNegOne`, `readOffChainMap` | **none** for those 7 | `port-slab-02-fix-2` |
| `Cup.DiagonalDifferential` | `termIso_d_seam` | hidden (only a `change`) | `completeSeamTensor`, `completeCoseam`, `completeSeam` | **none** | `port-slab-02-fix-3` |
| `TateNegOneShapiroCrux` | `negOneFwd_apply`, `negOneFwd_apply_eval` | yes, annotated | —, `gNegOne` | `deferred` → open `l02-4-1` | complete |

`termIso_d_seam` is slab 1's `freeTensorHomDuality_naturality` pattern again: it counted as declared while `change`
declared a seam, and became hidden when the classifier was corrected; its full load-bearing family was already
recorded in `port-cup-l01-1-1`'s notes. The three `completeSeam*` definitions are single-term composites (wrappers).

No verdict of the slab is hollow otherwise; the only `deferred` verdict (`gNegOne`) names an open task. The 6
`difficult` verdicts in the ledger all predate slab 2 (listed in the slab-1 report §7, plus
`CompleteResolution.{homotopyEquiv,homologyIsoOp}` from `port-foundations-p15-seamtags`).

## 5. Per-module measurements

`hid-ours`/`decl-ours` count captured rows only (what the gate judges); `uncaptured` rows are §4's.
`tags` = `implicit_reducible` attributes in the module's own file.

| module | lines | thms | fail | hidden | declared | hid-ours | decl-ours | uncaptured | uncapt. w/ `CFT.*` trace | tags | `erw` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.Axioms` | 203 | 14 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.CompactPSylowLift` | 299 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FinitePSylowProjector` | 612 | 14 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.InflationRestrictionDegTwo` | 258 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.ProfinitePSylowMap` | 60 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelativeInflationDelta` | 218 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.RelativeTNSyzygy` | 361 | 13 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UniversalNorms` | 189 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.Cup.DiagonalDifferential` | 227 | 3 | 2 | 1 | 1 | 0 | 0 | 1 | 1 | 1 | 0 |
| `CFT.Cup.DiagonalDifferentialPos` | 92 | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.Cup.DiagonalDifferentialSeam` | 152 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.DiagonalPlusMinus` | 219 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.Cup.Properties` | 346 | 8 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `CFT.Cup.TateExplicitHomog` | 692 | 11 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.Cup.TateNegOneExt` | 115 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.PrimeToPTorsionVanish` | 72 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.TorsionTensorPadic` | 324 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Foundations.CoindHomTensorIndDuality` | 332 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| `CFT.Foundations.DualHomChainsFreeDuality` | 178 | 6 | 4 | 3 | 1 | 0 | 0 | 1 | 0 | 0 | 2 |
| `CFT.Foundations.FreeDualTranspose` | 262 | 14 | 7 | 7 | 0 | 0 | 0 | 1 | 0 | 1 | 1 |
| `CFT.ProfiniteCohomology.ClosedSubgroupTransport` | 134 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ColimitBridge` | 1953 | 77 | 21 | 21 | 0 | 0 | 0 | 0 | 0 | 11 | 0 |
| `CFT.ProfiniteCohomology.CompactTateLimitExact` | 296 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousCohomologyTransportInf` | 141 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousDimensionShift` | 315 | 9 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResDimShiftSES` | 2617 | 98 | 43 | 39 | 4 | 0 | 0 | 1 | 0 | 47 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResErrorLayer` | 200 | 6 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.DeflationHomologyRelabel` | 269 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.DiscreteHomogeneousCochains` | 80 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.FiniteGroupCohomologyColimit` | 298 | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyCochainColimit` | 54 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyDuality` | 751 | 21 | 12 | 12 | 0 | 0 | 0 | 1 | 0 | 6 | 0 |
| `CFT.ProfiniteCohomology.HomologyDualityChainIso` | 898 | 11 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ProfiniteCohomology.HomologyDualityFunctor` | 240 | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.HomologyIndIsoBaseCoinvariants` | 192 | 2 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroDesc` | 2320 | 61 | 30 | 16 | 14 | 0 | 0 | 8 | 7 | 5 | 30 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroFBDelta` | 208 | 4 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 1 | 5 |
| `CFT.ProfiniteCohomology.LayerPontryaginDual` | 462 | 14 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.NormSnakeDeflation` | 283 | 5 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ProfiniteCohomology.NormSnakeInputHomNegOne` | 215 | 9 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.NormSnakeSeamMorphism` | 212 | 4 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 | 4 |
| `CFT.ProfiniteCohomology.TateCohomologyZeroRes` | 122 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneCounitShapiroInverse` | 284 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroCrux` | 284 | 6 | 5 | 2 | 3 | 0 | 0 | 3 | 1 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiroReadOff` | 542 | 9 | 9 | 5 | 4 | 0 | 0 | 1 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateNormSnakeMorphism` | 127 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.PElementary` | 1680 | 39 | 13 | 12 | 1 | 0 | 1 | 0 | 0 | 13 | 0 |
| `CFT.Triviality.SubmoduleFree` | 69 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.TwoOutOfThreeGeneral` | 71 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total (49 modules)** | 20528 | 542 | 226 | 190 | 36 | **0** | **1** | 19 | 10 | | |


## 6. What the PR reviewer should look at

1. **§4** — the three fix tasks. Until they land, the slab's `hidden ours 0` holds only for captured rows.
2. **Reshaped statements (Edison's TopRep ruling, option b).** `sigdiff` prints 76 statements for 6 modules:
   `ColimitBridge` 45, `ContinuousCohomologyTransport` 13 (+8 recorded drops), `DiscreteContinuousComparison` 12,
   `ClosedSubgroupTransport` 3, `DiscreteHomogeneousCochains` 2, `ContinuousCohomologyTransportInf` 1. Check each
   against `tasks/sources/CONTCOHOM_TOPREP.md` §2. `ClosedSubgroupTransport` was added to
   `reshaped_modules.json` by its chunk (not on the original list).
3. **`erw` without site evidence.** `HomologyRestrictionShapiroDesc` (30) and `HomologyRestrictionShapiroFBDelta`
   (5) keep `erw`s whose only "`rw` fails" evidence is commit `5329c9c2c` (`sweep_erw.py` run+apply demoted 15,
   per-call verified); folded into `port-slab-02-fix-1`. The other 15 (`CoindHomTensorIndDuality` 8,
   `NormSnakeSeamMorphism` 4, `DualHomChainsFreeDuality` 2, `FreeDualTranspose` 1) carry comments.
4. **Proofs over 100 lines**, each with the three-questions comment and a recorded extraction:
   `HomologyDualityChainIso.deflShifted_f_eq` (≈140) and `negD_partialProd_transpose` (≈120),
   `HomologyRestrictionShapiroDesc.indIso_homologyIsoNaturality` (≈110, also the one surviving
   `maxHeartbeats 250000`), `Cup.Properties.homogCup_leibniz` (≈102; its 139-line twin in `TateExplicitHomog`
   became 3 lines), `TateNegOneShapiroReadOff.readOffChainMap_negOne_eval` (≈96). None over 200. Every proof over
   40 lines in the 49 files carries the comment (checked by script; two flagged by line count are < 40 code lines).
5. **Statement items for Edison** (sigdiff cannot express them): `ContinuousInfResDimShiftSES`
   `layerInfResSESaX2Raw_maps_invariants` (`hVU` unused) and `layerInfResSESaLayerHom` (`h` unused), kept and
   fake-used; `omit [...] in` lines forced by the zero-warning rule (files now carry: `PElementary` 22,
   `ContinuousInfResDimShiftSES` 13, `FreeDualTranspose` 5, `RelativeTNSyzygy` 4; the chunk notes say which are new).
6. **Tags in landed modules.** 48 `implicit_reducible` lines are added to 23 of the 24 edited pre-existing files
   (largest: `TateChangeOfGroup` 6 incl. `restrictedRes`/`tateRes`, `ProfiniteInverseLimit` 5, `DiagonalBasis` 5,
   `NormSnake` 5); the 35 `InflationRestriction` tags of `port-classformations-l02-1-1` already went out in PR #21.
   Each has a verdict file; the wrapper licence (Part II §8) is the reviewer's call.
7. **Markers kept for elaboration only**: 6 `respectTransparency` in `ContinuousInfResDimShiftSES` (4 `upstream`,
   2 with the `rw` error quoted), `NormSnakeInputHomNegOne.normSnakeInputHomL₀` ("`simp` made no progress"),
   `NormSnakeSeamMorphism`'s two `.types` markers.

## 7. Outside the slab (informational)

`.lake/slab-02-extra-seams.json`: seamcheck over the 15 early level-3+ modules and the 21 edited landed modules
of the PR diff (same command, `--jobs 6`): gate rules 2-4 OK, all `ours` rows inherited; details in the addendum at the end of this file.

## 8. Retirement-map entries added by slab-2 chunks

| removed | replacement | reference | task |
|---|---|---|---|
| `CFT.Foundations.tateCohomology` | `tateCohomology` | §C4; the `Foundations.` row cannot match after a dot | `port-triviality-l02-1` (went out in PR #21) |
| `CFT.Foundations.les_δ` | `groupCohomology.δ` | §C4, commit `79319596f` | `port-profinitecohomology-l02-1` |
| `Foundations.tateCohomologyFunctor` | `tateCohomologyFunctor` | §C4, §7.9 | `port-profinitecohomology-l02-4` |

Plus `tateδ` → `TateCohomology.δ` (`port-classformations-l02-1`, listed in the slab-1 report §8).

## 9. Per-chunk summary (detail in each task's `notes:`)

* `port-classformations-l02-1` (+`-1-1..3`): `tateδ` repointed; 9 tags + 35 in `InflationRestriction.lean` and
  `shiftUpFunctor`; `layerResCoeff` tagged after the merged gate found it; five revisions for one tag (§F31).
* `port-classformations-l02-2`: `fixedRep` repointed; tags `layerNorm`, `universalNorms`, `syzygyCover`; six dead
  `convert … <;> first | rfl | …` tails became `exact`.
* `port-cup-l02-1`, `-l02-2`: tags `prismD`, `prismOFF`; two declared seams on `completeStandardComplex` (since
  tagged); two duplicate proofs removed by reuse (139 → 3, 52 → 6 lines).
* `port-duality-l02-1`: `torsionTensorPadicInv` `api-lemma` (`_bijective`); `TensorProduct.induction_on` →
  `inductionOn`.
* `port-foundations-l02-1`: `ihomPrecomp`/`dualHomChainsXEquiv` `api-lemma` (later tagged), `dualStandardComplex`
  tagged; 13 `erw` re-tested, 3 demoted.
* `port-profinitecohomology-l02-1` (+`-1-1` `ColimitBridge`, `-1-2`): 47 + 2 tags in `ContinuousInfResDimShiftSES`,
  hidden `ours` 35 → 0; ColimitBridge reshaped onto `TopRep` (45 statements), 9 `api-lemma` verdicts.
* `port-profinitecohomology-l02-2`: 12 tags, 3 API lemmas; `powTypeFunctorObjEquiv` idiom.
* `port-profinitecohomology-l02-3` (+`-3-1`): 16 tags; `deflCochain`/`truncHomTerm` tags landed, both
  `.types` markers gone; 25 of 26 `maxHeartbeats` dropped.
* `port-profinitecohomology-l02-4` (+`-4-1` open): 18 tags incl. `restrictedRes`/`tateRes` whose earlier
  deferral had no live owner (§F32); `gNegOne` deferred.
* `port-profinitecohomology-l02-5`: 20 tags in six landed Foundations modules; 0 declared seams left.
* `port-triviality-l02-1`: 13 tags incl. `TateTrivial`; `isIso_dist` restructured; one declared seam.

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (3728 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 3600 \
        --out .lake/slab-02-seams.json $(cat .lake/slab02-cftmods.txt)
python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json \
        --tree slab=.lake/slab-02-seams.json --repo slab=.
PORT_GATE_BASE=57b9180c8 python3 scripts/port_gate_check.py seams .lake/slab-02-seams.json <the 49 files>
python3 -c "import json; [print(m['module'], f['name'], f['declared'], [c for c in f['needs'] if c.startswith('CFT.')]) \
  for m in json.load(open('.lake/slab-02-seams.json'))['modules'] for f in m['fails'] if not f['captured']]"
```

## Addendum — §7 numbers (`.lake/slab-02-extra-seams.json`, finished 2026-09-30 15:19)

36 modules (15 early level-3+ modules + the 21 edited landed modules not in the slab list), 26 044 lines,
688 theorems checked, fail 322 (declared 46, hidden 276), `timed_out 0`, `partial 0`.
`PORT_GATE_BASE=57b9180c8 port_gate_check.py seams .lake/slab-02-extra-seams.json <36 files>` →
`688 theorems in 36 module(s); hidden ours 0; declared ours 16; mode attempt` → rules 2-4 OK: the 72 raw hidden
rows with `CFT.*` needs (`Deflation` 37, `InflationRestriction` 24, `TateChangeOfGroup` 8, three others 1 each) are all inherited —
baselined in `dashboard/seam-baseline.json` or byte-identical to the merge base — and the 16 declared ones have
complete verdicts. Uncaptured rows with `CFT.*` in the trace, all in pre-existing modules (inherited debt, not
charged): `CompleteResolutionSeam.completeSeamTensor_hom_tmul` (hidden; added to `port-slab-02-fix-3`, same family),
`InflationRestriction.resTgComplex_exact` (hidden), `TateChangeOfGroup.tateδ_comp_tateCor` (hidden),
`Deflation.{tateHomologySeamTarget_comp_restrictionLEIso, deflation_thirdIso_naturality_negOne,
deflation_thirdIso_naturality_profinite_negOne}` (declared). These belong to the dashboard's inherited-seam count,
not to this PR.

