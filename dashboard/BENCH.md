# Build benchmarks — every landing on `main`

Generated **2026-08-31** · per-module wall-clock from the CI `Build` job's Lake log (`✔ Built CFT.Foo (38s)`), collected into `dashboard/bench/<sha>.json` by `python3 dashboard/tools/bench.py backfill` (run by `generate.py`) · the same comparison is posted on every pull request by the `Change radar` job.

> Wall-clock on a shared 4-vCPU runner is noisy; a module counts as changed only above the noise floor (TechDebt.md Part II §17). Σ wall = sum over the modules that run compiled; *partial* = a cached CI build that recompiled only part of the tree (before the benchmark job disabled the cache), so its Σ is not comparable — the per-module comparison is, and `vs parent` is computed over the modules both runs compiled. elapsed = first to last module on the runner.

| landing | date | modules compiled | Σ wall | elapsed | vs parent | significant |
|---|---|---:|---:|---:|---:|---:|
| [`bebc323`](https://github.com/mathlib-initiative/CFT_clean/commit/bebc3238de5286dcb02398afaa258a0aaf8f8b65) Merge pull request #13 from mathlib-initiative/cleanup/chang | 2026-08-31 | 158 | 39.1 min | 20 min | -33.5% | 51 |
| [`25b8393`](https://github.com/mathlib-initiative/CFT_clean/commit/25b839371be686ede95f0862eabf5439d57752ab) Merge pull request #11 from mathlib-initiative/edison/update | 2026-08-29 | 156 | 58.5 min | 30 min | — | — |
| [`c80ef0e`](https://github.com/mathlib-initiative/CFT_clean/commit/c80ef0e209b3c2228f486ee54b6270c1267c8708) Merge pull request #10 from mathlib-initiative/cleanup/set-o | 2026-08-25 | 107 of 156 *(partial)* | 31.0 min | 15 min | — | — |
| [`4cfbfb8`](https://github.com/mathlib-initiative/CFT_clean/commit/4cfbfb8a9a47f12b019fd01e8a7c8e05db047924) Merge pull request #8 from mathlib-initiative/cleanup/remove | 2026-08-19 | 75 of 156 *(partial)* | 18.4 min | 9 min | — | — |
| [`bc5fb56`](https://github.com/mathlib-initiative/CFT_clean/commit/bc5fb56e9e49d746ec0e8d5d7c32970729feb144) Merge pull request #7 from mathlib-initiative/cleanup/remove | 2026-08-18 | 106 of 155 *(partial)* | 48.8 min | 25 min | — | — |
| [`f3fdbd1`](https://github.com/mathlib-initiative/CFT_clean/commit/f3fdbd1d87b1edad4ad4a834429c60c1b51aa817) Merge pull request #5 from mathlib-initiative/cleanup/remove | 2026-08-17 | 100 of 156 *(partial)* | 37.4 min | 19 min | — | — |
| [`d69e8e5`](https://github.com/mathlib-initiative/CFT_clean/commit/d69e8e57427b248e8716e67d0571bcf82e22f705) Merge pull request #4 from mathlib-initiative/edison/create_ | 2026-08-17 | 140 of 156 *(partial)* | 52.7 min | 27 min | — | — |
| [`2a4af39`](https://github.com/mathlib-initiative/CFT_clean/commit/2a4af39010eae4106dcad5f4fe3d178175126d9b) Merge pull request #3 from mathlib-initiative/bump/lean-tool | 2026-08-17 | 156 | 40.1 min | 20 min | — | — |
| [`bc6ec4e`](https://github.com/mathlib-initiative/CFT_clean/commit/bc6ec4e020fef608746f75f475df6bd21c2eb6f4) Merge pull request #2 from mathlib-initiative/cleanup/founda | 2026-08-16 | 130 of 156 *(partial)* | 51.5 min | 27 min | — | — |
| [`4743cf6`](https://github.com/mathlib-initiative/CFT_clean/commit/4743cf6826a3d76b632271242b46ac739dd22037) Merge pull request #1 from mathlib-initiative/port/foundatio | 2026-08-16 | 156 | 59.2 min | 30 min | — | — |
| [`93721bb`](https://github.com/mathlib-initiative/CFT_clean/commit/93721bba4142acf443eca0024df75e4f83a2cc6c) Add CI: lean-action build + toolchain consistency check | 2026-08-16 | 1 | 0.0 min | — | — | — |

## Slowest modules at `bebc323`

| module | wall |
|---|---:|
| `CFT.ProfiniteCohomology.Deflation` | 156s |
| `CFT.Foundations.CorestrictionResolution` | 138s |
| `CFT.Foundations.AcyclicResolution` | 124s |
| `CFT.Foundations.InflationRestriction` | 113s |
| `CFT.Foundations.Shapiro` | 111s |
| `CFT.Foundations.ChangeCompat` | 109s |
| `CFT.Foundations.ShapiroGlue` | 91.0s |
| `CFT.Foundations.InflationRestrictionGroupChange` | 87.0s |
| `CFT.Foundations.TateChangeOfGroup` | 82.0s |
| `CFT.Foundations.DimensionShift` | 68.0s |
| `CFT.Foundations.CompleteStandardHomIntertwiner` | 54.0s |
| `CFT.Foundations.TotalComplexAssembly` | 44.0s |
| `CFT.Foundations.CompleteResolutionTateBridgeGroupIsoRelabel` | 40.0s |
| `CFT.ProfiniteCohomology.FiniteLayerCocone` | 38.0s |
| `CFT.Foundations.Transfer` | 35.0s |

## Merge pull request #13 from mathlib-initiative/cleanup/changeofgroup-dedup-forma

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

*wall-clock per module from Lake's build log, measured on `ci`; significant = |Δ| ≥ 25% and ≥ 3s, or peak RSS ≥ 10% and ≥ 0.3 GB (noise floors: TechDebt.md Part II §17) · [25b8393 run](https://github.com/mathlib-initiative/CFT_clean/actions/runs/33260470477) · [bebc323 run](https://github.com/mathlib-initiative/CFT_clean/actions/runs/33330202456)*
