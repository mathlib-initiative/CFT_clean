# Technical debt — live summary

Generated **2026-08-17** at `d69e8e5` · interactive dashboard: `dashboard/index.html` in your checkout (self-contained — just open it in a browser) · doctrine & playbook: [`TechDebt.md`](../TechDebt.md)

> This file is regenerated together with the dashboard (`python3 dashboard/generate.py`); GitHub renders it for everyone with read access.

## Totals

| class | open | files |
|---|---:|---:|
| respectTransparency | 508 | 87 |
| erw | 170 | 47 |
| linter | 42 | 11 |
| maxHeartbeats | 22 | 11 |
| maxRecDepth | 9 | 7 |
| synth maxHeartbeats | 7 | 5 |
| defeqAttrib | 6 | 1 |
| maxSynthPending | 2 | 1 |
| sorry | 2 | 2 |
| **total** | **768** | **95** |

Severity: 2 critical · 529 medium · 237 low

## Deliberate sorries

- [CompleteStandardHomIntertwiner.lean:977](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L977) `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual` — One of the repo's two deliberate sorries (the --wfail blockers). The missing content is the pure degree-1 Hom ↔ tensor-coinvariants generator duality (task p15-
- [ExtensionClassification.lean:1655](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ExtensionClassification.lean#L1655) `nonempty_continuousNormalizedSection_of_finite_kernel` — One of the repo's two deliberate sorries: case (2) of the extension-classification remark needs that a continuous surjection of profinite groups with finite ker

## Quick wins — 37 items worth a plain removal test

| site | option | declaration |
|---|---|---|
| [ChangeOfGroup.lean:243](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ChangeOfGroup.lean#L243) | `maxHeartbeats 800000` | `infTransCoeffIso` |
| [ChangeOfGroup.lean:432](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ChangeOfGroup.lean#L432) | `maxHeartbeats 800000` | `infCoinvCoeffIso` |
| [ChangeOfGroup.lean:596](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ChangeOfGroup.lean#L596) | `maxHeartbeats 800000` | `resInfCoeffIso` |
| [ChangeOfGroup.lean:792](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ChangeOfGroup.lean#L792) | `maxHeartbeats 1600000` | `conj_mul` |
| [Induced.lean:584](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L584) | `unusedFintypeInType false` | `isZero_groupHomology_ind` |
| [Induced.lean:628](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L628) | `unusedFintypeInType false` | `isZero_groupHomology_quotientToInvariants_res_ind` |
| [Induced.lean:656](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L656) | `unusedFintypeInType false` | `isZero_tateCohomology_ind_neg` |
| [Induced.lean:677](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L677) | `unusedFintypeInType false` | `isZero_tateCohomology_ind_pos` |
| [Induced.lean:844](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L844) | `unusedFintypeInType false` | `isZero_tateCohomology_ind_zero` |
| [Induced.lean:863](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L863) | `unusedFintypeInType false` | `isZero_tateCohomology_ind_negOne` |
| [Induced.lean:881](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L881) | `unusedFintypeInType false` | `isZero_tateCohomology_ind` |
| [Induced.lean:954](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L954) | `unusedFintypeInType false` | `indTensorFirstIso` |

…and 25 more (⚡ filter in the dashboard).

## Fix order — set_option debt, bottom-up by dependency level

Level 0 imports no debt-carrying file; fix those first (blast = transitive importers).

| L | module | open | blast | after |
|---:|---|---:|---:|---|
| 0 | `Foundations.StandardResolution` | 3 | 85 | — |
| 0 | `Foundations.Tate` | 45 | 83 | — |
| 0 | `Foundations.ChangeOfGroup` | 5 | 73 | — |
| 0 | `Foundations.ChainComplexConnectHomotopy` | 1 | 58 | — |
| 0 | `Foundations.LongExactSequence` | 1 | 58 | — |
| 0 | `Foundations.IhomShortExact` | 4 | 55 | — |
| 0 | `Foundations.CompleteResolutionComparison` | 5 | 54 | — |
| 0 | `Foundations.DiagonalHomEquivComp` | 2 | 49 | — |
| 0 | `Foundations.ExtResolutionComparison` | 3 | 42 | — |
| 0 | `ProfiniteCohomology.TateCohomologyZero` | 1 | 39 | — |
| 0 | `Foundations.StandardComplexGroupIso` | 2 | 14 | — |
| 0 | `Foundations.GroupHomologyIsoComparison` | 1 | 9 | — |
| 0 | `Foundations.HomologyGroupIso` | 2 | 4 | — |
| 0 | `Foundations.TotalComplexAssembly` | 13 | 4 | — |
| 0 | `Foundations.ShapiroGlueHomology` | 3 | 3 | — |
| 0 | `ProfiniteCohomology.HomologyColimit` | 3 | 3 | — |
| 0 | `Foundations.ShapiroIndIsoFold` | 1 | 2 | — |
| 0 | `Foundations.InvariantsIhom` | 1 | 1 | — |
| 1 | `Foundations.CompleteResolutionSeam` | 3 | 69 | StandardResolution |
| 1 | `Foundations.Induced` | 9 | 63 | Tate |
| 1 | `Foundations.DualStandardComplexDifferential` | 2 | 54 | StandardResolution, IhomShortExact |
| 1 | `Foundations.TateGroupIso` | 9 | 41 | Tate |
| 1 | `Foundations.CorestrictionBar` | 2 | 34 | ChangeOfGroup |
| 1 | `Foundations.CorestrictionTransfer` | 1 | 34 | ChangeOfGroup |
| 1 | `Foundations.DoubleCoset` | 2 | 32 | ChangeOfGroup |

…and 64 more modules (see the dashboard).

## erw defeq bridges — 170 sites in 47 files

Each `erw` marks statements that differ up to defeq; removal recipe in [`TechDebt.md`](../TechDebt.md) § erw. Densest files:

| module | erw sites |
|---|---:|
| `Foundations.Tate` | 14 |
| `Foundations.Transfer` | 12 |
| `Foundations.DimensionShift` | 10 |
| `Foundations.Shapiro` | 9 |
| `Foundations.TotalComplexQuasiIso` | 8 |
| `Foundations.AcyclicResolution` | 7 |
| `Foundations.InflationRestriction` | 6 |
| `Foundations.ShapiroGlue` | 6 |
| `Foundations.TateGroupIso` | 6 |
| `Foundations.CompleteResolutionTateBridgeGroupIsoRelabel` | 5 |
