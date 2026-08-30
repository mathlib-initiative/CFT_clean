# Build benchmarks — every landing on `main`

Generated **2026-08-30** · per-module wall-clock from the CI `Build` job's Lake log (`✔ Built CFT.Foo (38s)`), collected into `dashboard/bench/<sha>.json` by `python3 dashboard/tools/bench.py backfill` (run by `generate.py`) · the same comparison is posted on every pull request by the `Change radar` job.

> Wall-clock on a shared 4-vCPU runner is noisy; a module counts as changed only above the noise floor (TechDebt.md Part II §17). Σ wall = sum over the modules that run compiled; *partial* = a cached CI build that recompiled only part of the tree (before the benchmark job disabled the cache), so its Σ is not comparable — the per-module comparison is, and `vs parent` is computed over the modules both runs compiled. elapsed = first to last module on the runner.

| landing | date | modules compiled | Σ wall | elapsed | vs parent | significant |
|---|---|---:|---:|---:|---:|---:|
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

## Slowest modules at `25b8393`

| module | wall |
|---|---:|
| `CFT.Foundations.AcyclicResolution` | 198s |
| `CFT.Foundations.CorestrictionResolution` | 183s |
| `CFT.Foundations.ChangeOfGroup` | 178s |
| `CFT.Foundations.InflationRestriction` | 177s |
| `CFT.Foundations.ChangeCompat` | 169s |
| `CFT.Foundations.Shapiro` | 168s |
| `CFT.ProfiniteCohomology.Deflation` | 162s |
| `CFT.Foundations.InflationRestrictionGroupChange` | 158s |
| `CFT.Foundations.ShapiroGlue` | 130s |
| `CFT.Foundations.TateChangeOfGroup` | 126s |
| `CFT.Foundations.DimensionShift` | 108s |
| `CFT.Foundations.CompleteStandardHomIntertwiner` | 81.0s |
| `CFT.Foundations.TotalComplexAssembly` | 65.0s |
| `CFT.Foundations.CompleteResolutionTateBridgeGroupIsoRelabel` | 61.0s |
| `CFT.Foundations.Transfer` | 61.0s |
