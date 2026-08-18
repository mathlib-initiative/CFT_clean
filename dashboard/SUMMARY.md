# Technical debt — live summary

Generated **2026-08-18** at `f3fdbd1` · interactive dashboard: `dashboard/index.html` in your checkout (self-contained — just open it in a browser) · playbook, ledger & log: [`TechDebt.md`](../TechDebt.md)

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

Each `erw` marks statements that differ up to defeq; removal recipe in [`TechDebt.md`](../TechDebt.md) §10. Densest files:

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

## Alias retirement queue

Declarations that only rename a Mathlib declaration — no added hypotheses, no bundled
data, nothing proved. Cheapest first. **Counts are recomputed on every run** from the
tree (comments excluded); the judgement of what *is* a pure alias is curated in
`dashboard/roadmap.json`. Method: [`TechDebt.md`](../TechDebt.md) §7 (retiring a thin alias).

| alias | wraps | uses elsewhere | in own file | files | note |
|---|---|---:|---:|---:|---|
| `H1Iso` <br><sub>LowDegree.lean</sub> | `groupCohomology.H1Iso` | 0 | 1 | 0 |  |
| `H2Iso` <br><sub>LowDegree.lean</sub> | `groupCohomology.H2Iso` | 0 | 1 | 0 |  |
| `les_exact_at_X₃` <br><sub>LongExactSequence.lean</sub> | `groupCohomology.mapShortComplex₃_exact` | 0 | 1 | 0 |  |
| `card_modEq_card_fixedPoints` <br><sub>PNilpotent.lean</sub> | `IsPGroup.card_modEq_card_fixedPoints` | 0 | 2 | 0 | its own docstring calls it "a thin re-export" |
| `infResH1_exact` <br><sub>InflationRestriction.lean</sub> | `groupCohomology.H1InfRes_exact` | 0 | 3 | 0 |  |
| `infResH1_mono` <br><sub>InflationRestriction.lean</sub> | `inferInstance` | 0 | 5 | 0 |  |
| `infResH1` <br><sub>InflationRestriction.lean</sub> | `groupCohomology.H1InfRes` | 0 | 6 | 0 | users are file-local |
| `tateCohomology_def` <br><sub>Tate.lean</sub> | `Mathlib's own definitional unfolding` | 1 | 1 | 1 | exact twin of the deleted `cohomology_def` |
| `homologyZeroIso` <br><sub>Homology.lean</sub> | `groupHomology.H0Iso` | 2 | 1 | 1 |  |
| `homology` <br><sub>Homology.lean</sub> | `groupHomology` | 2 | 3 | 1 | direct analogue of the retired `cohomology` |
| `H0Iso` <br><sub>LowDegree.lean</sub> | `groupCohomology.H0Iso` | 4 | 1 | 1 | whole module is a candidate for deletion |
| `modelMulEquiv` <br><sub>FiniteRepZeroModel.lean</sub> | `Shrink.mulEquiv` | 6 | 5 | 2 |  |
| `tate_exact₁` <br><sub>Tate.lean</sub> | `TateCohomology.exact₁` | 8 | 1 | 5 |  |
| `tate_exact₃` <br><sub>Tate.lean</sub> | `TateCohomology.exact₃` | 8 | 1 | 5 |  |
| `ModelGroup` <br><sub>FiniteRepZeroModel.lean</sub> | `Shrink.{0}` | 9 | 8 | 2 |  |
| `modelCarrierEquiv` <br><sub>FiniteRepZeroModel.lean</sub> | `Shrink.linearEquiv` | 17 | 4 | 2 |  |
| `tateCohomologyFunctor` <br><sub>Tate.lean</sub> | `_root_.tateCohomologyFunctor` | 59 | 8 | 11 | as above |
| `infTransEquiv` <br><sub>ChangeOfGroup.lean</sub> | `QuotientGroup.quotientQuotientEquivQuotient` | 89 | 11 | 1 |  |
| `tateδ` <br><sub>Tate.lean</sub> | `TateCohomology.δ` | 91 | 4 | 13 | pure, but expensive to repoint |
| `tateCohomology` <br><sub>Tate.lean</sub> | `_root_.tateCohomology` | 94 | 11 | 16 | name is *identical* to Mathlib's — the alias only shadows it |
| `les_δ` <br><sub>LongExactSequence.lean</sub> | `groupCohomology.δ` | 235 | 3 | 8 | pure, but the most expensive to repoint |
| `fixedRep` <br><sub>FiniteLayers.lean</sub> | `Rep.quotientToInvariants` | 422 | 14 | 4 | pure; differs only as prefix vs dot-notation |

**7 have no users outside their own file** — `H1Iso`, `H2Iso`, `les_exact_at_X₃`, `card_modEq_card_fixedPoints`, `infResH1_exact`, `infResH1_mono`, `infResH1`.

### Look-alikes — do NOT delete these

| declaration | why it stays |
|---|---|
| `res / cor` <br><sub>ChangeOfGroup.lean</sub> | partial applications that fix project-specific arguments (`groupCohomology.map H.subtype (𝟙 _) n`): the choice of homomorphism **is** the definition, so the name carries meaning |
| `tate_exact₂` <br><sub>Tate.lean</sub> | real content, not a re-export |
| `Dual` <br><sub>PNilpotent.lean</sub> | a type alias that is not safely deletable |
| `finite_groupCohomology` <br><sub>CochainComplex.lean</sub> | genuine content Mathlib does not provide (finiteness of Hⁱ(G,M) for finite G and finite M) |

## Exempt — tracked but deliberately kept

| what | where | why |
|---|---|---|
| four scoped `maxHeartbeats 400000` | three in `Shapiro.lean`, one in `Deflation.lean` | they carry in-source `-- measured >200000, <400000` comments: measured costs, not guesses. The scanner cannot tell these from arbitrary budgets — do not test-remove without re-measuring. |
| `lakefile.toml` `[leanOptions]` | `maxSynthPendingDepth = 3`, the linter set, `pp.unicode.fun` | project configuration, not debt |

## Open items

| size | item |
|---|---|
| S | **CochainComplex.lean is misnamed** — It now holds only `finite_groupCohomology` and no cochain complex. Renaming costs churn in 8 importers. Those importers also no longer need it — only `InflationRestriction` uses the lemma; the rest rely on it as an implicit route to Mathlib's `GroupCohomology.Basic`, which would be better made explicit. |
| S | **No CI ratchet** — Cleanup wins that are not enforced erode. A step that fails when debt regrows — no file-level `set_option`, warnings ≤ 2, counts ≤ a checked-in baseline — is cheap to build from `generate.py --json`. |
| L | **Two deliberate sorries** — `ExtensionClassification`'s needs continuous sections of profinite surjections with finite kernel (Serre, *Galois Cohomology* I.1.2 Prop. 1) — real, citable mathematics and the long pole to zero sorries. Check whether recent Mathlib has gained anything adjacent before starting. |
