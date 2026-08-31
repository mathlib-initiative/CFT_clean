# Change radar — what landed on `main`

History of `main` up to [`bebc323`](https://github.com/mathlib-initiative/CFT_clean/commit/bebc323) (2026-08-31) · one entry per landing (merged PR or direct push), newest first · feed: [`radar.atom`](radar.atom) · build benchmarks: [`BENCH.md`](BENCH.md) · regenerate with `python3 dashboard/tools/radar.py` (also run by `dashboard/generate.py`).

> Every number is recomputed from git on each run — nothing here is hand-written. Debt counts use the dashboard scanner; ⚠ marks a landing that *added* debt. The `diff` block is the per-module build benchmark against the parent landing (`dashboard/tools/bench.py`, TechDebt.md Part II §17), present when both were measured. Bold line = why the landing is significant; entries without one are doc/infra-only.

15 landings · 12 significant

## Clean ChangeOfGroup.lean (no set_option/erw/change), retire map_congr duplicates, add ForMathlib staging

[`bebc323`](https://github.com/mathlib-initiative/CFT_clean/commit/bebc3238de5286dcb02398afaa258a0aaf8f8b65) · 2026-08-31 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #13](https://github.com/mathlib-initiative/CFT_clean/pull/13) · CI [success in 24.2 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/33330202456)

**Mathlib bump bb682550 → 2ca39e62 (137 commits) · set_option -3 · erw -1 · 6 declarations removed · 12 Lean files · 1 ForMathlib file(s) staged · build -33.5% · 51 faster · milestone: ChangeOfGroup cleaned**

```diff
Here are the benchmark results for commit bebc323.
There were significant changes against commit 25b8393:

  Benchmark                                                     Metric       Change
  ===========================================================================================================
+ ~CFT.Foundations.ChangeOfGroup                                wall-clock    -90.4%  (178s → 17.0s)
+ ~CFT.Foundations.FiniteRepZeroModelTate                       wall-clock    -65.7%  (14.0s → 4.8s)
+ ~CFT.Foundations.ShapiroGlueHomology                          wall-clock    -58.9%  (7.3s → 3.0s)
+ ~CFT.Foundations.FiniteRepZeroModelCochain                    wall-clock    -58.6%  (8.7s → 3.6s)
+ ~CFT.Foundations.TateResCorBridge                             wall-clock    -50.0%  (48.0s → 24.0s)
+ ~CFT.Foundations.GroupCohomologyIsoComparison                 wall-clock    -45.7%  (8.1s → 4.4s)
+ ~CFT.Foundations.InflationRestrictionGroupChange              wall-clock    -44.9%  (158s → 87.0s)
+ ~CFT.Foundations.CompleteStandardHomConnectData               wall-clock    -43.6%  (11.0s → 6.2s)
+ ~CFT.Foundations.TateConnectingReprNegGeneral                 wall-clock    -43.1%  (16.0s → 9.1s)
+ ~CFT.Foundations.Transfer                                     wall-clock    -42.6%  (61.0s → 35.0s)
+ ~CFT.Foundations.TateCorGroupIso                              wall-clock    -40.4%  (52.0s → 31.0s)
+ ~CFT.Foundations.CorestrictionBar                             wall-clock    -38.6%  (8.8s → 5.4s)
+ ~CFT.Foundations.AcyclicResolution                            wall-clock    -37.4%  (198s → 124s)
+ ~CFT.Foundations.DimensionShift                               wall-clock    -37.0%  (108s → 68.0s)
+ ~CFT.Foundations.DualStandardComplexGroupIso                  wall-clock    -36.4%  (14.0s → 8.9s)
+ ~CFT.Foundations.Induced                                      wall-clock    -36.4%  (22.0s → 14.0s)
+ ~CFT.Foundations.InflationRestriction                         wall-clock    -36.2%  (177s → 113s)
+ ~CFT.Foundations.TateConnectingReprNeg                        wall-clock    -35.7%  (28.0s → 18.0s)
+ ~CFT.Foundations.ChangeCompat                                 wall-clock    -35.5%  (169s → 109s)
+ ~CFT.Foundations.TateConnectingReprNegGeneralClass            wall-clock    -35.0%  (20.0s → 13.0s)
+ ~CFT.Foundations.TateChangeOfGroup                            wall-clock    -34.9%  (126s → 82.0s)
+ ~CFT.Foundations.TateConnectingReprNegTwo                     wall-clock    -34.6%  (26.0s → 17.0s)
+ ~CFT.Foundations.CompleteResolutionTateBridgeGroupIsoRelabel  wall-clock    -34.4%  (61.0s → 40.0s)
+ ~CFT.Foundations.Shapiro                                      wall-clock    -33.9%  (168s → 111s)
+ ~CFT.Foundations.CompleteStandardHomIntertwiner               wall-clock    -33.3%  (81.0s → 54.0s)
+ ~CFT.ProfiniteCohomology.Inflation                            wall-clock    -33.3%  (24.0s → 16.0s)
+ ~CFT.Foundations.TateGroupHomologyDelta                       wall-clock    -32.5%  (40.0s → 27.0s)
+ ~CFT.Foundations.TotalComplexQuasiIso                         wall-clock    -32.4%  (37.0s → 25.0s)
+ ~CFT.Foundations.TotalComplexAssembly                         wall-clock    -32.3%  (65.0s → 44.0s)
+ ~CFT.ProfiniteCohomology.TateNegOneNaturality                 wall-clock    -32.3%  (13.0s → 8.8s)
+ ~CFT.ProfiniteCohomology.FiniteLayerCocone                    wall-clock    -32.1%  (56.0s → 38.0s)
+ ~CFT.Foundations.CompleteResolutionTateBridgeCoind            wall-clock    -31.8%  (22.0s → 15.0s)
+ ~CFT.Foundations.ExtensionClassification                      wall-clock    -31.7%  (41.0s → 28.0s)
+ ~CFT.Foundations.CorestrictionResolutionMap                   wall-clock    -31.6%  (19.0s → 13.0s)
+ ~CFT.Foundations.DoubleCoset                                  wall-clock    -30.9%  (11.0s → 7.6s)
+ ~CFT.Foundations.ShapiroUnitBridge                            wall-clock    -30.8%  (26.0s → 18.0s)
+ ~CFT.Foundations.ShapiroGlue                                  wall-clock    -30.0%  (130s → 91.0s)
+ ~CFT.Foundations.SubtypeBarComparison                         wall-clock    -30.0%  (20.0s → 14.0s)
+ ~CFT.Foundations.CompleteStandardComplexGroupIso              wall-clock    -30.0%  (14.0s → 9.8s)
+ ~CFT.Foundations.CompleteResolutionComparisonExplicit         wall-clock    -29.4%  (17.0s → 12.0s)
+ ~CFT.Foundations.StandardResolution                           wall-clock    -28.9%  (38.0s → 27.0s)
+ ~CFT.Foundations.ContinuousExtensionClass                     wall-clock    -28.6%  (14.0s → 10.0s)
+ ~CFT.ProfiniteCohomology.ContinuousCochain                    wall-clock    -28.5%  (13.0s → 9.3s)
+ ~CFT.Foundations.CompleteResolutionComparison                 wall-clock    -27.8%  (18.0s → 13.0s)
+ ~CFT.Foundations.CorestrictionTransferAssembly                wall-clock    -26.2%  (13.0s → 9.6s)
+ ~CFT.Foundations.Sylow                                        wall-clock    -25.8%  (12.0s → 8.9s)
+ ~CFT.Foundations.CompleteResolutionRestrictedLift             wall-clock    -25.7%  (35.0s → 26.0s)
+ ~CFT.Foundations.CompleteStandardHomCrossConnectData          wall-clock    -25.0%  (16.0s → 12.0s)
+ ~CFT.Foundations.HMinusTwoNaturality                          wall-clock    -25.0%  (20.0s → 15.0s)
+ ~CFT.Foundations.TateCorHomComplexRelabel                     wall-clock    -25.0%  (16.0s → 12.0s)
+ ~CFT.ProfiniteCohomology.TateCohomologyZeroNat                wall-clock    -25.0%  (16.0s → 12.0s)
+ ~CFT.ForMathlib                                               wall-clock   new     (1.1s)
+ ~CFT.ForMathlib.GroupTheory.QuotientGroup.Basic               wall-clock   new     (9.5s)
  build (156 modules)                                           wall-clock    -33.5%  (3510s → 2332s)
```

- files: 20 (12 Lean) · Lean lines +191/−287 · other +549/−48
- Mathlib: `bb6825500b` → [`2ca39e6298`](https://github.com/leanprover-community/mathlib4/compare/bb6825500b4b68890388bced25aa72f1b047b320...2ca39e62989124794bd8405bb2e60805f63d37bc), 137 upstream commits
- debt: set_option 495 → 492 (-3), file-level 0 → 0, erw 170 → 169 (-1), sorry 2 → 2 (±0), Σ maxHeartbeats 12,100,000 → 10,500,000
- removed: 3 set_option sites, 1 erw site
- declarations: +3 public · −6 public (in the 12 touched files: 682 → 679)
  - removed: `CFT.Foundations.groupHomology_map_hom_congr`, `CFT.Foundations.isIso_groupCohomology_map_of_mulEquiv`, `CFT.Foundations.map_hom_congr`, `CFT.ProfiniteCohomology.chainsMap_hom_congr`, `CFT.ProfiniteCohomology.cochainsMap_hom_congr`, `CFT.ProfiniteCohomology.mapHomology_hom_congr`
  - added: `CFT.Foundations.conjCoeff_hom_apply`, `QuotientGroup.quotientQuotientEquivQuotient_apply_mk`, `QuotientGroup.quotientQuotientEquivQuotient_symm_mk`
- ForMathlib staged: `CFT/ForMathlib/GroupTheory/QuotientGroup/Basic.lean`

## Bump Mathlib to bb682550 (v4.34.0-rc2)

[`25b8393`](https://github.com/mathlib-initiative/CFT_clean/commit/25b839371be686ede95f0862eabf5439d57752ab) · 2026-08-29 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #11](https://github.com/mathlib-initiative/CFT_clean/pull/11) · CI [success in 33.5 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/33260470477)

**toolchain v4.34.0-rc1 → v4.34.0-rc2 · Mathlib bump e0c7e5b5 → bb682550 (218 commits) · milestone: Mathlib bb682550 bump**
- files: 10 (0 Lean) · Lean lines +0/−0 · other +416/−27
- toolchain: `leanprover/lean4:v4.34.0-rc1` → `leanprover/lean4:v4.34.0-rc2`
- Mathlib: `e0c7e5b519` → [`bb6825500b`](https://github.com/leanprover-community/mathlib4/compare/e0c7e5b519a05f8305db7641609f82755eac0d79...bb6825500b4b68890388bced25aa72f1b047b320), 218 upstream commits
- debt: set_option 495 → 495 (±0), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 12,100,000 → 12,100,000

## Remove the 97 scoped set_options that are not load-bearing

[`c80ef0e`](https://github.com/mathlib-initiative/CFT_clean/commit/c80ef0e209b3c2228f486ee54b6270c1267c8708) · 2026-08-25 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #10](https://github.com/mathlib-initiative/CFT_clean/pull/10) · CI [success in 25.1 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32861710682)

**set_option -97 · 28 Lean files · milestone: non-load-bearing flags swept**
- files: 37 (28 Lean) · Lean lines +31/−97 · other +582/−1079
- debt: set_option 592 → 495 (-97), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 12,100,000
- removed: 97 set_option sites

## Track how the debt has moved, with counts derived from git *(quiet)*

[`a72154b`](https://github.com/mathlib-initiative/CFT_clean/commit/a72154bad7b681466c3a66f8604becc7c0d0721d) · 2026-08-19 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #9](https://github.com/mathlib-initiative/CFT_clean/pull/9) · CI [success in 3 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32232232094)
- files: 6 (0 Lean) · Lean lines +0/−0 · other +261/−75
- debt: set_option 592 → 592 (±0), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000

## chore: example for claude to remove set_option

[`4cfbfb8`](https://github.com/mathlib-initiative/CFT_clean/commit/4cfbfb8a9a47f12b019fd01e8a7c8e05db047924) · 2026-08-19 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #8](https://github.com/mathlib-initiative/CFT_clean/pull/8) · CI [success in 12.6 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32230009005)

**set_option -6 · 5 declarations removed · milestone: resolution lemmas extracted**
- files: 8 (5 Lean) · Lean lines +172/−204 · other +102/−12
- debt: set_option 598 → 592 (-6), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000
- removed: 6 set_option sites
- declarations: +7 public · −5 public (in the 5 touched files: 172 → 174)
  - removed: `ChainComplex.ConnectData.chainComplex_X_negSucc'`, `ChainComplex.ConnectData.chainComplex_X_ofNat'`, `ChainComplex.ConnectData.chainComplex_d_negSucc'`, `ChainComplex.ConnectData.chainComplex_d_ofNat'`, `ChainComplex.ConnectData.chainComplex_d_seam'`
  - added: `ChainComplex.hom_inv_f_zero`, `ChainComplex.id_eq_of_homotopyHomInvId_succ`, `CochainComplex.hom_inv_f_zero`, `CochainComplex.id_eq_of_homotopyHomInvId_succ`, `HomotopyEquiv.hom_f_comp_inv_f_eq_zero`, `HomotopyEquiv.hom_f_eq_zero`, `HomotopyEquiv.inv_f_comp_hom_f`

## Delete every literal Mathlib duplication; use the upstream names

[`bc5fb56`](https://github.com/mathlib-initiative/CFT_clean/commit/bc5fb56e9e49d746ec0e8d5d7c32970729feb144) · 2026-08-18 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #7](https://github.com/mathlib-initiative/CFT_clean/pull/7) · CI [success in 28.4 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32140946789)

**26 declarations removed · 43 Lean files · milestone: Mathlib aliases retired**
- files: 49 (43 Lean) · Lean lines +1498/−1534 · other +200/−124
- debt: set_option 598 → 598 (±0), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000
- declarations: +0 public, +1 instances · −26 public, −1 instances (in the 43 touched files: 1935 → 1909)
  - removed: `CFT.Foundations.H0Iso`, `CFT.Foundations.H1Iso`, `CFT.Foundations.H1IsoOfIsTrivial`, `CFT.Foundations.H2Iso`, `CFT.Foundations.ModelGroup`, `CFT.Foundations.PNilpotent.card_modEq_card_fixedPoints`, `CFT.Foundations.infResH1`, `CFT.Foundations.infResH1_exact`, `CFT.Foundations.infResH1_mono`, `CFT.Foundations.infTransEquiv`, `CFT.Foundations.les_exact_at_X₁`, `CFT.Foundations.les_exact_at_X₂`, `CFT.Foundations.les_exact_at_X₃`, `CFT.Foundations.les_δ`, `CFT.Foundations.les_δ_naturality`, `CFT.Foundations.modelCarrierEquiv`, `CFT.Foundations.modelMulEquiv`, `CFT.Foundations.tateCohomology`, `CFT.Foundations.tateCohomologyFunctor`, `CFT.Foundations.tate_exact₁`, `CFT.Foundations.tate_exact₃`, `CFT.Foundations.tateδ`, `CFT.Foundations.tateδ_naturality`, `CFT.ProfiniteCohomology.fixedRep`, `CFT.ProfiniteCohomology.homology`, … 1 more

## Separate the tracker from the playbook; generate the alias queue

[`9e14a70`](https://github.com/mathlib-initiative/CFT_clean/commit/9e14a70a42bf603f3b6a5390173033c607c43b77) · 2026-08-18 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #6](https://github.com/mathlib-initiative/CFT_clean/pull/6) · CI [success in 3.4 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32105155788)

**milestone: all options scoped**
- files: 7 (0 Lean) · Lean lines +0/−0 · other +724/−249
- debt: set_option 598 → 598 (±0), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000

## Delete the cochainComplex/cohomology aliases, use Mathlib directly

[`f3fdbd1`](https://github.com/mathlib-initiative/CFT_clean/commit/f3fdbd1d87b1edad4ad4a834429c60c1b51aa817) · 2026-08-17 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #5](https://github.com/mathlib-initiative/CFT_clean/pull/5) · CI [success in 25 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32033238338)

**3 declarations removed · 14 Lean files**
- files: 17 (14 Lean) · Lean lines +157/−192 · other +78/−8
- debt: set_option 598 → 598 (±0), file-level 0 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000
- declarations: −3 public (in the 14 touched files: 879 → 876)
  - removed: `CFT.Foundations.cochainComplex`, `CFT.Foundations.cohomology`, `CFT.Foundations.cohomology_def`

## feat: create tech debt dashboard

[`d69e8e5`](https://github.com/mathlib-initiative/CFT_clean/commit/d69e8e57427b248e8716e67d0571bcf82e22f705) · 2026-08-17 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #4](https://github.com/mathlib-initiative/CFT_clean/pull/4) · CI [success in 30.4 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/32008379753)

**378 flags narrowed to declarations · 86 Lean files**
- files: 95 (86 Lean) · Lean lines +438/−241 · other +8540/−447
- debt: set_option 315 → 598 (+283), file-level 94 → 0, erw 170 → 170 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 15,300,000 → 15,300,000
- removed: 95 set_option sites
- narrowed: 378 file-level flags became `set_option … in` sites

## chore: bump to v4.34.rc1

[`2a4af39`](https://github.com/mathlib-initiative/CFT_clean/commit/2a4af39010eae4106dcad5f4fe3d178175126d9b) · 2026-08-17 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #3](https://github.com/mathlib-initiative/CFT_clean/pull/3) · CI [success in 27.4 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/31995601610)

**toolchain v4.31.0 → v4.34.0-rc1 · Mathlib bump fabf563a → e0c7e5b5 (1406 commits) · ⚠ 93 set_option added (84 file-level) · erw -9 · 33 declarations removed · 114 Lean files · milestone: bump green**
- files: 118 (114 Lean) · Lean lines +2233/−2354 · other +419/−13
- toolchain: `leanprover/lean4:v4.31.0` → `leanprover/lean4:v4.34.0-rc1`
- Mathlib: `fabf563a7c` → [`e0c7e5b519`](https://github.com/leanprover-community/mathlib4/compare/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f...e0c7e5b519a05f8305db7641609f82755eac0d79), 1406 upstream commits
- debt: set_option 231 → 315 (+84), file-level 10 → 94, erw 179 → 170 (-9), sorry 2 → 2 (±0), Σ maxHeartbeats 8,900,000 → 15,300,000
- ⚠ set_option sites added (93):
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/AcyclicResolution.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/ChainComplexConnectHomotopy.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/ChainComplexConnectHomotopy.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/ChangeCompat.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/ChangeCompat.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/ChangeCompat.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/ChangeCompat.lean) `map_subgroupCongr_eqToHom` `maxHeartbeats 1600000`
  - [Foundations/ChangeOfGroup.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/ChangeOfGroup.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/ChangeOfGroup.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/ChangeOfGroup.lean) `conj_mul` `maxHeartbeats 1600000`
  - [Foundations/CompleteResolutionComparison.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionComparison.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/CompleteResolutionComparisonExplicit.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionComparisonExplicit.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/CompleteResolutionRestrictedLift.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionRestrictedLift.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/CompleteResolutionSeam.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionSeam.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/CompleteResolutionSeamNorm.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionSeamNorm.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - [Foundations/CompleteResolutionTateBridge.lean](https://github.com/mathlib-initiative/CFT_clean/blob/2a4af39010eae4106dcad5f4fe3d178175126d9b/CFT/Foundations/CompleteResolutionTateBridge.lean) `backward.isDefEq.respectTransparency false` *(file-level)*
  - … and 81 more
- removed: 9 set_option sites, 9 erw sites
- declarations: +9 public, +3 instances · −33 public (in the 114 touched files: 3096 → 3075)
  - removed: `CFT.ProfiniteCohomology.Ipull`, `CFT.ProfiniteCohomology.Ipull_comp`, `CFT.ProfiniteCohomology.Ipull_id`, `CFT.ProfiniteCohomology.Ipull_naturality`, `CFT.ProfiniteCohomology.action_eqToHom_hom`, `CFT.ProfiniteCohomology.cgpc_comp_congr`, `CFT.ProfiniteCohomology.cgpc_congr`, `CFT.ProfiniteCohomology.coeffInfl_refl_eqToHom`, `CFT.ProfiniteCohomology.complex_d`, `CFT.ProfiniteCohomology.const_pull`, `CFT.ProfiniteCohomology.continuousGroupPullbackCochains`, `CFT.ProfiniteCohomology.continuousGroupPullbackCochains_comp`, `CFT.ProfiniteCohomology.continuousGroupPullbackCochains_id`, `CFT.ProfiniteCohomology.continuousGroupPullbackCochains_naturality`, `CFT.ProfiniteCohomology.continuousGroupPullbackCochains_refl_eqToHom`, `CFT.ProfiniteCohomology.d_succ_app`, `CFT.ProfiniteCohomology.fCM`, `CFT.ProfiniteCohomology.invRes`, `CFT.ProfiniteCohomology.invRes_comp`, `CFT.ProfiniteCohomology.invRes_id`, `CFT.ProfiniteCohomology.invRes_naturality`, `CFT.ProfiniteCohomology.invariantsComplexPullback`, `CFT.ProfiniteCohomology.invariantsComplexPullback_comp`, `CFT.ProfiniteCohomology.invariantsComplexPullback_id`, `CFT.ProfiniteCohomology.invariantsComplexPullback_naturality`, … 8 more
  - added: `CFT.Foundations.fNegMidMap`, `CFT.Foundations.fNegMidMap_coeff`, `CFT.Foundations.subCoe_smul`, `CFT.ProfiniteCohomology.coeffInfl_refl_heq`, `CFT.ProfiniteCohomology.heq_of_res_eq`, `CFT.ProfiniteCohomology.map_congr`, `CFT.ProfiniteCohomology.quotHom`, `CFT.ProfiniteCohomology.quotQuotHom`, `CFT.ProfiniteCohomology.quotQuotMap_refl`

## Clear all linter warnings in Foundations (1159 → 2)

[`bc6ec4e`](https://github.com/mathlib-initiative/CFT_clean/commit/bc6ec4e020fef608746f75f475df6bd21c2eb6f4) · 2026-08-16 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #2](https://github.com/mathlib-initiative/CFT_clean/pull/2) · CI [success in 29.5 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/31951205846)

**⚠ 1 set_option added · 84 Lean files · milestone: pre-bump baseline**
- files: 84 (84 Lean) · Lean lines +1186/−782 · other +0/−0
- debt: set_option 230 → 231 (+1), file-level 10 → 10, erw 179 → 179 (±0), sorry 2 → 2 (±0), Σ maxHeartbeats 8,900,000 → 8,900,000
- ⚠ set_option sites added (1):
  - [Foundations/CorestrictionTransfer.lean](https://github.com/mathlib-initiative/CFT_clean/blob/bc6ec4e020fef608746f75f475df6bd21c2eb6f4/CFT/Foundations/CorestrictionTransfer.lean) `include` `linter.unusedSectionVars false`

## Port CFT.Foundations baseline verbatim from source 4306230c0

[`4743cf6`](https://github.com/mathlib-initiative/CFT_clean/commit/4743cf6826a3d76b632271242b46ac739dd22037) · 2026-08-16 · [Whysoserioushah](https://github.com/Whysoserioushah) · [PR #1](https://github.com/mathlib-initiative/CFT_clean/pull/1) · CI [success in 33 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/31939852454)

**sorry +2 · ⚠ 230 set_option added (10 file-level) · ⚠ 179 erw added · 156 Lean files**
- files: 157 (156 Lean) · Lean lines +88641/−10 · other +47/−23
- debt: set_option 0 → 230 (+230), file-level 0 → 10, erw 0 → 179 (+179), sorry 0 → 2 (+2), Σ maxHeartbeats 0 → 8,900,000
- ⚠ set_option sites added (230):
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `augZZ_les_δ_zero_residual_signed` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cochainsRow` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cochainsToTotal` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cokerIso_naturality_f` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cokerIso_naturality_g` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cokerSnakeInput` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cokernelπ_comp_h1CokerIso_inv` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `fixedPointsHomologyOneIso_naturality` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `fixedPointsToTotal` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `forwardInteriorSnakeIdentity` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `homologyπ_comp_cokerIsoAux_hom` `backward.isDefEq.respectTransparency false`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `interiorSeamδ_comp_interiorH1CokerIso_eq_seamZigZag` `backward.isDefEq.respectTransparency false`
  - … and 218 more
- ⚠ erw sites added (179):
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cochainsRow` `erw [← NatTrans.comp_app, ← Functor.map_comp, R.aug_comp, Functor.map_zero]`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `cochainsToTotal` `erw [← NatTrans.comp_app, ← Functor.map_comp, R.aug_comp, Functor.map_zero]`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `fixedPointsHomologyZeroIso_naturality` `erw [S.R₃.homologyπ_fixedPointsHomologyZeroIso_hom_aug,`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `homologyπ_augHomologyZeroIso_hom_aug` `erw [haug]`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `homologyπ_fixedPointsHomologyZeroIso_hom_aug` `erw [PreservesKernel.iso_inv_ι]`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `δ_naturality_succ_succ_interiorH1Coker` `erw [Category.assoc, S.π_seamCorestriction_comp_δ_coker m]`
  - [Foundations/AcyclicResolution.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/AcyclicResolution.lean) `δ_naturality_succ_succ_interiorH1Coker` `erw [reassoc_of% hles]`
  - [Foundations/ChangeOfGroup.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/ChangeOfGroup.lean) `conj_mul` `erw [hom_eqToHom_res_apply, hom_eqToHom_incl_apply]`
  - [Foundations/CompleteResolutionComparisonExplicit.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/CompleteResolutionComparisonExplicit.lean) `coaugmentation_comp_fNegNegOne` `erw [coaug_dualXIso_one G, coaug_dualXIso_one ↥H]`
  - [Foundations/CompleteResolutionComparisonExplicit.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/CompleteResolutionComparisonExplicit.lean) `fPos` `erw [Rep.standardComplex.d_apply, Rep.standardComplex.d_apply]`
  - [Foundations/CompleteResolutionComparisonExplicit.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/CompleteResolutionComparisonExplicit.lean) `fPos` `erw [Rep.standardComplex.d_of, Rep.standardComplex.d_of, map_sum]`
  - [Foundations/CompleteResolutionComparisonExplicit.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/CompleteResolutionComparisonExplicit.lean) `fPos` `erw [fPosComponent_hom_single]`
  - … and 167 more
- ⚠ sorry sites added (2):
  - [Foundations/CompleteStandardHomIntertwiner.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/CompleteStandardHomIntertwiner.lean) `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual` 
  - [Foundations/ExtensionClassification.lean](https://github.com/mathlib-initiative/CFT_clean/blob/4743cf6826a3d76b632271242b46ac739dd22037/CFT/Foundations/ExtensionClassification.lean) `nonempty_continuousNormalizedSection_of_finite_kernel` 
- declarations: +3045 public, +132 instances, +128 private (in the 156 touched files: 0 → 3305)
  - added: `CFT.Foundations.AcyclicResolution`, `CFT.Foundations.AcyclicResolution.augCorestriction`, `CFT.Foundations.AcyclicResolution.augH1CokerIso`, `CFT.Foundations.AcyclicResolution.augHomologyZeroIso`, `CFT.Foundations.AcyclicResolution.augKernelIso`, `CFT.Foundations.AcyclicResolution.augSeamShortComplex`, `CFT.Foundations.AcyclicResolution.augSeamShortComplex_shortExact`, `CFT.Foundations.AcyclicResolution.augSeamδIso`, `CFT.Foundations.AcyclicResolution.barAug`, `CFT.Foundations.AcyclicResolution.barAug_apply`, `CFT.Foundations.AcyclicResolution.cochainsRow`, `CFT.Foundations.AcyclicResolution.cochainsToTotal`, `CFT.Foundations.AcyclicResolution.cochainsToTotal_quasiIso`, `CFT.Foundations.AcyclicResolution.cokernelπ_comp_h1CokerIso_inv`, `CFT.Foundations.AcyclicResolution.cokernelπ_comp_interiorH1CokerIso_inv`, `CFT.Foundations.AcyclicResolution.comparisonBicomplex`, `CFT.Foundations.AcyclicResolution.comparisonHomologyIso`, `CFT.Foundations.AcyclicResolution.comparisonTotal`, `CFT.Foundations.AcyclicResolution.dimShiftIso`, `CFT.Foundations.AcyclicResolution.dimShiftIso_hom`, `CFT.Foundations.AcyclicResolution.dimShiftIso_zero_hom`, `CFT.Foundations.AcyclicResolution.fixedPoints`, `CFT.Foundations.AcyclicResolution.fixedPointsAugCol`, `CFT.Foundations.AcyclicResolution.fixedPointsAugCol_f_zero`, `CFT.Foundations.AcyclicResolution.fixedPointsAugCol_quasiIsoAt_zero`, … 3020 more

## Bump actions/checkout v4 -> v7 *(quiet)*

[`5d3922d`](https://github.com/mathlib-initiative/CFT_clean/commit/5d3922d90df9c27c99286e6058477d6c918873f2) · 2026-08-16 · Whysoserioushah · CI [success in 3.5 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/31938035215)
- files: 1 (0 Lean) · Lean lines +0/−0 · other +1/−1
- debt: set_option 0 → 0 (±0), file-level 0 → 0, erw 0 → 0 (±0), sorry 0 → 0 (±0), Σ maxHeartbeats 0 → 0

## Add CI: lean-action build + toolchain consistency check *(quiet)*

[`93721bb`](https://github.com/mathlib-initiative/CFT_clean/commit/93721bba4142acf443eca0024df75e4f83a2cc6c) · 2026-08-16 · Whysoserioushah · CI [success in 3.7 min](https://github.com/mathlib-initiative/CFT_clean/actions/runs/31937806373)
- files: 1 (0 Lean) · Lean lines +0/−0 · other +56/−0
- debt: set_option 0 → 0 (±0), file-level 0 → 0, erw 0 → 0 (±0), sorry 0 → 0 (±0), Σ maxHeartbeats 0 → 0

## Scaffold package pinned at v4.31.0 (no source yet)

[`c0d8805`](https://github.com/mathlib-initiative/CFT_clean/commit/c0d88050cfa816f9a7f96ce5b0460771e1e2a48b) · 2026-08-16 · Whysoserioushah

**toolchain ∅ → v4.31.0 · Mathlib bump ∅ → fabf563a**
- files: 6 (1 Lean) · Lean lines +10/−0 · other +192/−0
- toolchain: `∅` → `leanprover/lean4:v4.31.0`
- Mathlib: `∅` → [`fabf563a7c`](https://github.com/leanprover-community/mathlib4/commit/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f)
- debt: set_option 0 → 0 (±0), file-level 0 → 0, erw 0 → 0 (±0), sorry 0 → 0 (±0), Σ maxHeartbeats 0 → 0
