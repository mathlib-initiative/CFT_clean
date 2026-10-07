# Alias retirement map: names present in `cft`'s Foundations closure that `CFT_clean` no longer defines

Generated 2026-09-29 from `git grep` over `port-source` (= cft main 79bc17893) vs `CFT_clean` main, replacements mined from `TechDebt.md` (Part I §7, Part III §C3/§C4/§C13). A `?` means: find the replacement yourself — `TechDebt.md` §C3/§C4 tables, then `git log -S'<name>' --oneline` in this repo shows the commit that retired it and its message names the Mathlib replacement. **Statements must be preserved modulo these renames** (`scripts/port_sigdiff.py` applies this map before diffing).

| removed name | downstream files | sites | replacement | TechDebt context |
|---|---:|---:|---|---|
| `tateCohomologyFunctor` | 58 | 343 | ? |  |
| `fixedRep` (ProfiniteCohomology) | 3 | 18 | `Rep.quotientToInvariants` | §C4 table (commit 79319596f, 433 sites); thin `abbrev` over Mathlib deleted when `ProfiniteCohomology/FiniteLayers.lean` was cleaned |
| `infTransEquiv` | 35 | 435 | `QuotientGroup.quotientQuotientEquivQuotient` | `QuotientGroup.quotientQuotientEquivQuotient` |
| `map_hom_congr` | 32 | 84 | `groupCohomology.map_congr` | §C8 (binder-order trap: `{φ ψ}` implicit, before `hfg`) |
| `tateCohomology` | 30 | 120 | ? |  |
| `map_hom_congr` | 32 | 84 | ? |  |
| `tateCohomology` | 30 | 120 | `tateCohomology` (Mathlib's, same bare name) | §C4 alias table: the CFT alias was deleted, which repointed every *bare* use; only qualified `CFT.Foundations.tateCohomology` sites need rewriting (port-triviality-l01-1) |
| `map_hom_congr` | 32 | 84 | ? |  |
| `tateCohomology` | 30 | 120 | Mathlib's root `tateCohomology` (bare uses re-resolve after the deletion; the qualified spelling is mapped by the `Foundations.tateCohomology` row below) | §C4 table (shadowed Mathlib names) |
| `groupHomology_map_hom_congr` | 15 | 31 | ? |  |
| `cohomology` | 11 | 156 | ? |  |
| `resFunctor_map_shortExact` | 10 | 32 | ? |  |
| `restrictedShortComplex_shortExact` | 7 | 104 | ? |  |
| `H0Iso` | 5 | 18 | `groupCohomology.*` | `groupCohomology.*` |
| `freeBasis` | 4 | 74 | ? |  |
| `H1IsoOfIsTrivial` | 4 | 9 | `groupCohomology.*` | `groupCohomology.*` |
| `shortExact_map_resFunctor` | 4 | 16 | ? |  |
| `freeDualIso` | 3 | 17 | ? |  |
| `freeDualTranspose` | 3 | 17 | ? |  |
| `freeTensorHomDualityEquiv` | 3 | 23 | ? |  |
| `freeTensorHomDualityIso` | 3 | 10 | ? |  |
| `kLinearDualFunctor_map_freeDualTranspose` | 3 | 6 | ? |  |
| `modelCarrierEquiv` | 3 | 23 | `Shrink.{0}, Shrink.mulEquiv, Shrink.linearEquiv` | `Shrink.{0}`, `Shrink.mulEquiv`, `Shrink.linearEquiv` |
| `ModelGroup` | 3 | 17 | `Shrink.{0}, Shrink.mulEquiv, Shrink.linearEquiv` | `Shrink.{0}`, `Shrink.mulEquiv`, `Shrink.linearEquiv` |
| `modelMulEquiv` | 3 | 11 | `Shrink.{0}, Shrink.mulEquiv, Shrink.linearEquiv` | `Shrink.{0}`, `Shrink.mulEquiv`, `Shrink.linearEquiv` |
| `resBarDualComparison` | 3 | 9 | ? |  |
| `resBarToBar` | 3 | 6 | ? |  |
| `resBarToBarComponent` | 3 | 10 | ? |  |
| `resBarToBar_f` | 3 | 3 | ? |  |
| `toDual_freeBasis_single` | 3 | 8 | ? |  |
| `barCmpLiftNeg` | 2 | 8 | ? |  |
| `coindHomDuality_eq_tensorIndTransport` | 2 | 2 | ? |  |
| `coindHomDualityLeaf` | 2 | 2 | ? |  |
| `coinvariantsTensor_map_mk_tmul` | 2 | 4 | ? |  |
| `coinvariantsTensorResProjectiveResolutionIso_inv_f` | 2 | 3 | ? |  |
| `dualHomChainsXIso_hom_eq_freeTensorHomDuality` | 2 | 3 | ? |  |
| `freeBasis_apply` | 2 | 9 | ? |  |
| `freeDualIso_hom_hom_apply` | 2 | 2 | ? |  |
| `freeDualIso_inv_hom_apply` | 2 | 3 | ? |  |
| `freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual` | 2 | 6 | ? |  |
| `freeTensorHomDuality_naturality` | 2 | 2 | ? |  |
| `homologyMap_map_resolutionToBar_eq` | 2 | 2 | ? |  |
| `kLinearDualFunctor_map_op_comp` | 2 | 6 | ? |  |
| `kLinearDualFunctor_map_op_injective_of_iso` | 2 | 2 | ? |  |
| `kLinearDualFunctor_map_resBarToBarComponent` | 2 | 4 | ? |  |
| `tensorIndTransport` | 2 | 4 | ? |  |
| `barCmpLiftNeg_comm` | 1 | 2 | ? |  |
| `barCmpLiftNegOp` | 1 | 2 | ? |  |
| `card_modEq_card_fixedPoints` | 1 | 2 | ? |  |
| `chainComplex_d_negSucc'` | 1 | 3 | ? |  |
| `chainComplex_d_ofNat'` | 1 | 3 | ? |  |
| `chainComplex_d_seam'` | 1 | 3 | ? |  |
| `chainComplex_X_negSucc'` | 1 | 3 | ? |  |
| `chainComplex_X_ofNat'` | 1 | 3 | ? |  |
| `cochainComplex` | 1 | 2 | ? |  |
| `cohomology_def` | 1 | 1 | `cohomology A n = (cochainComplex A).homology n := rfl` | `cohomology A n = (cochainComplex A).homology n := rfl` |
| `coinvariantsTensorFreeLEquiv_freeTensorHomDualityEquiv_symm` | 1 | 2 | ? |  |
| `coinvariantsTensorFreeLEquiv_mk_tmul_single` | 1 | 2 | ? |  |
| `coinvariantsTensorFreeLEquiv_symm_single` | 1 | 2 | ? |  |
| `coinvariantsTensorMapEval` | 1 | 2 | ? |  |
| `completeCoseam_eq_curry'` | 1 | 3 | ? |  |
| `crossConnectCochainMap_f_negSucc` | 1 | 2 | ? |  |
| `curry'_comp_pre_app` | 1 | 4 | ? |  |
| `d_add` | 1 | 2 | ? |  |
| `dd_complex` | 1 | 8 | ? |  |
| `diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual` | 1 | 2 | ? |  |
| `d_sub` | 1 | 2 | ? |  |
| `dualHomChainsXEquiv_apply_eq` | 1 | 2 | ? |  |
| `eq_iff_ratios_eq` | 1 | 2 | ? |  |
| `exists_cochain_lift` | 1 | 3 | ? |  |
| `exists_cochain_preimage_of_exact` | 1 | 7 | ? |  |
| `finite_of_fg_of_nsmul_eq_zero` | 1 | 2 | ? |  |
| `finite_tateComplex_X` | 1 | 2 | ? |  |
| `freeDualHomEquiv` | 1 | 1 | ? |  |
| `freeDualIso_hom_comp_dual_isoStandardComplex_inv_f` | 1 | 2 | ? |  |
| `freeDualTranspose_comp` | 1 | 1 | ? |  |
| `freeDualTranspose_hom_apply` | 1 | 2 | ? |  |
| `freeDualTranspose_id` | 1 | 1 | ? |  |
| `freeDualTranspose_kLinearDualFunctor_map` | 1 | 4 | ? |  |
| `freeLiftLEquiv_symm_single_apply` | 1 | 3 | ? |  |
| `freeTensorHomDualityIso_hom_apply` | 1 | 1 | ? |  |
| `H1Iso` | 1 | 1 | `groupCohomology.*` | `groupCohomology.*` |
| `H2Iso` | 1 | 1 | `groupCohomology.*` | `groupCohomology.*` |
| `homologyMap_mapHomologicalComplex_eq_of_lifts` | 1 | 2 | ? |  |
| `ihomCurryIso_hom_apply` | 1 | 2 | `ihomCurryIso, ihomIndIso, curry_hom_apply` | ℤ-only element lemmas for Mathlib's `ihomCurryIso`, used only in `ihomIndIso`'s proofs. `curry_hom_a |
| `ihomCurryIso_precomp_apply` | 1 | 2 | `ihomCurryIso, ihomIndIso, curry_hom_apply` | ℤ-only element lemmas for Mathlib's `ihomCurryIso`, used only in `ihomIndIso`'s proofs. `curry_hom_a |
| `ihomIndIso` | 1 | 12 | `ihomIndLeftIso B V` | `ihomIndLeftIso B V` (Induced, unchanged) |
| `ihomIndIso_eq_ihomIndLeftIso` | 1 | 2 | `shiftDownBaseIhomIso_kernelι_compat` | the restated `shiftDownBaseIhomIso_kernelι_compat` |
| `ihomIndIso_hom_eq` | 1 | 2 | `ihomIndIso` | Unfolding lemma of the deleted `ihomIndIso` composite. |
| `ihomIndIso_normHom_compat` | 1 | 2 | `ihomIndLeftIso_normHom_compat B V` | `ihomIndLeftIso_normHom_compat B V` |
| `ihomIndIso_shiftUpHom_compat` | 1 | 2 | `ihomIndLeftIso_shiftUpHom_compat B V` | `ihomIndLeftIso_shiftUpHom_compat B V` |
| `ihomTensorIso` | 1 | 5 | `(internalHom.flip.obj Z).mapIso (β_ X Y).symm.op ≪≫ MonoidalClosed.ihomCurryIso Y X Z, ihomIndIso` | `(internalHom.flip.obj Z).mapIso (β_ X Y).symm.op ≪≫ MonoidalClosed.ihomCurryIso Y X Z`, a composite |
| `infResH1` | 1 | 6 | `groupCohomology.H1InfRes` | §C4 table (`infResH1{,_exact,_mono}` → `groupCohomology.H1InfRes*`) |
| `infResH1_exact` | 1 | 3 | ? |  |
| `infResH1_mono` | 1 | 5 | ? |  |
| `instTorsionFreeAugmentationIdealV` | 1 | 1 | `Module.IsTorsionFree k (augmentationIdeal k G).V, Free, inferInstance, [CommRing k] [IsDomain k], toIntModule, letI := (augmentationIdeal ℤ G).hV2` | Mathlib derives `Module.IsTorsionFree k (augmentationIdeal k G).V` over any domain from the new `Fre |
| `isIso_groupCohomology_map_of_mulEquiv` | 1 | 1 | ? |  |
| `isoStandardComplex_inv_f` | 1 | 2 | ? |  |
| `kLinearDualFunctor_map_eq_pre_app` | 1 | 4 | ? |  |
| `kLinearDualFunctor_map_op_injective` | 1 | 4 | ? |  |
| `kLinearDualMapLinear` | 1 | 2 | ? |  |
| `mk_coe_mul_rep` | 1 | 2 | ? |  |
| `preservesFiniteColimits_resFunctor` | 1 | 1 | `Rep.instPreservesColimitsResFunctor` | Mathlib `Rep.instPreservesColimitsResFunctor` |
| `preservesFiniteLimits_resFunctor` | 1 | 1 | `Rep.instPreservesLimitsResFunctor, PreservesLimits.preservesFiniteLimits` | Mathlib `Rep.instPreservesLimitsResFunctor` (finite limits via `PreservesLimits.preservesFiniteLimit |
| `quotient_liftOn_eq_out` | 1 | 2 | ? |  |
| `resBarDualComparison_comm` | 1 | 2 | ? |  |
| `resBarToBarComponent_comm` | 1 | 2 | ? |  |
| `res_curry'` | 1 | 2 | ? |  |
| `resFreeIso_inv_single` | 1 | 2 | ? |  |
| `res_kLinearDualFunctor_map` | 1 | 1 | ? |  |
| `res_kLinearDualFunctor_obj` | 1 | 1 | ? |  |
| `tensorIndChain_mk_tmul_single` | 1 | 2 | ? |  |
| `tensorZDualAugmentationIdeal_iso` | 1 | 1 | `tensorDualAugmentationIdealIso` | `tensorDualAugmentationIdealIso` |
| `tensorZDualNormQuotient_iso` | 1 | 1 | `tensorDualNormQuotientIso` | `tensorDualNormQuotientIso` |
| `toDual_comp_freeLiftLEquiv_symm_single` | 1 | 2 | ? |  |
| `toDual_comp_resFreeIso_inv` | 1 | 2 | ? |  |
| `toDual_freeDualTranspose_hom_apply` | 1 | 3 | ? |  |
| `toDual_symm_apply` | 1 | 4 | ? |  |
| `toDual_toDualEquiv_symm_apply` | 1 | 3 | ? |  |
| `ZDual` | 1 | 8 | `pre` | A second name for one spelling of the dual (Part I §1.16). Statements spell the object out, or go th |
| `zdualAugmentationHom_eq_normElementHom` | 1 | 2 | `dual_augmentationHom_eq_normElementHom, pre_augmentationHom_comp_dualLeftRegularIso_hom` | `dual_augmentationHom_eq_normElementHom` (+ square form `pre_augmentationHom_comp_dualLeftRegularIso |
| `zdualAugmentationIdeal_iso` | 1 | 1 | `dualAugmentationIdealIso, pre_kernelι_comp_dualAugmentationIdealIso_hom` | `dualAugmentationIdealIso` (+ `pre_kernelι_comp_dualAugmentationIdealIso_hom`) |
| `zdualAugmentation_shortExact` | 1 | 2 | `kLinearDual_augmentation_shortExact, V = k, pre_augmentation_shortExact, V` | `kLinearDual_augmentation_shortExact` (`V = k`) / `pre_augmentation_shortExact` (any `V`) |
| `zdualAugmentation_shortExact_generic` | 1 | 2 | `kLinearDual_augmentation_shortExact` | `kLinearDual_augmentation_shortExact` |
| `zdualLeftRegular_iso` | 1 | 33 | `dualLeftRegularIso` | `dualLeftRegularIso` |
| `zdualLeftRegular_iso_hom_apply` | 1 | 5 | `dualLeftRegularIso_hom_apply_coeff` | `dualLeftRegularIso_hom_apply_coeff` |
| `zdualLeftRegular_iso_hom_augmentation` | 1 | 2 | `dualLeftRegularIso_hom_augmentation` | `dualLeftRegularIso_hom_augmentation` |
| `zdualLeftRegular_iso_inv_hom_apply` | 1 | 2 | `dualLeftRegularIso_inv_hom_apply, leftRegularDualEquiv_apply` | `dualLeftRegularIso_inv_hom_apply` + `leftRegularDualEquiv_apply` |
| `zdualNormElementHom_eq_augmentationHom` | 1 | 2 | `dual_normElementHom_eq_augmentationHom, pre_normElementHom_comp_dualUnitIso_hom` | `dual_normElementHom_eq_augmentationHom` (+ `pre_normElementHom_comp_dualUnitIso_hom`) |
| `zdualNormQuotient_iso` | 1 | 1 | `dualNormQuotientIso, dualNormQuotientIso_hom_comp_kernelι` | `dualNormQuotientIso` (+ `dualNormQuotientIso_hom_comp_kernelι`) |
| `zdualNorm_shortExact` | 1 | 2 | `kLinearDual_norm_shortExact, pre_norm_shortExact` | `kLinearDual_norm_shortExact` / `pre_norm_shortExact` |
| `zdualNorm_shortExact_aux` | 1 | 2 | `kLinearDual_norm_shortExact` | `kLinearDual_norm_shortExact` |
| `zdual_shortExact_of_forgetSplitting` | 1 | 3 | `kLinearDual_shortExact_of_forgetSplitting` | `kLinearDual_shortExact_of_forgetSplitting` |
| `zdualTensorIhom_iso` | 1 | 3 | `ihomTrivialTensorFiniteFree_iso` | `ihomTrivialTensorFiniteFree_iso` |
| `zdualTensorIhom_iso_hom_hom_toLinearMap` | 1 | 2 | `ihomTrivialTensorFiniteFree_iso_hom_hom_toLinearMap` | `ihomTrivialTensorFiniteFree_iso_hom_hom_toLinearMap` |
| `zdualUnit_iso` | 1 | 15 | `dualUnitIso, dualUnitIso_hom_hom_apply` | `dualUnitIso` (+ `dualUnitIso_hom_hom_apply`) |

## Additions by port tasks

| removed name | downstream files | sites | replacement | TechDebt context |
|---|---:|---:|---|---|
| `(continuousCohomology k H n).obj` | 1 | 2 | `continuousCohomology n` | cft's own functor `_root_.continuousCohomology R G n : Action (TopModuleCat R) G ⥤ TopModuleCat R` is retired here in favour of Mathlib's value-level `abbrev continuousCohomology (n) (A : TopRep k G)` (moved upstream by #41144 — Part I §B "a missing import file may be a move"; §C12 on Mathlib keeping it an `abbrev`). This repo's ported `CFT/ProfiniteCohomology/{Inflation,FiniteLayerCocone}.lean` already use the Mathlib spelling (port-triviality-l01-1) |
| `(continuousCohomology k G n).obj` | 1 | 1 | `continuousCohomology n` | the `k H n` row above, spelled with `G` (the map substitutes on spelling): same retired cft functor, Mathlib's value-level `continuousCohomology` (#41144; Part I §B, §C12). Site `FiniteDiscreteComparison.isZero_continuousCohomology_discreteModel_iff` (added 2026-10-02, task port-profinitecohomology-l03-1) |
| `fixedRep` | 1 | 45 | `Rep.quotientToInvariants` | thin abbrev deleted by main commit 79319596f; TechDebt Part I §B "Deleting instead of porting" (added 2026-09-30, task port-profinitecohomology-l01-2) |
| `CFT.Foundations.cohomology` | 1 | 4 | `groupCohomology` | alias deleted by main commit fefdf4ea5; qualified spelling, the unqualified `cohomology` row's substitution does not fire after a dot (added 2026-09-30, task port-profinitecohomology-l01-2) |
## Additions made during the port (each with its TechDebt reference)

Added by task `port-classformations-l01-2` (2026-09-29), all three needed because `scripts/port_gate_check.py sigdiff`
substitutes on the *spelling* that appears in `port-source`:

| removed name (spelling in `port-source`) | replacement | reference |
|---|---|---|
| `Foundations.infResH1` | `groupCohomology.H1InfRes` | §C4 table + §7.9: partially qualified references (`Foundations.X`) resolve through the `CFT.` prefix, so the qualified spelling needs its own key. Site: `CFT/ClassFormations/RelativeInflation.lean` (`inflation_one`) |
| `Foundations.tateCohomology` | `tateCohomology` (Mathlib root) | §C4 table + finding 2: the CFT name *shadowed* the identical Mathlib name, so deletion repointed every bare use and left only qualified sites. Sites: `tateInflation`, `tateInflationHom` |
| `AddMonoid.IsTorsion` | `IsAddTorsion` | **Not** a CFT retirement: Mathlib's own deprecated alias (`Mathlib/GroupTheory/Torsion.lean:60`, `@[deprecated (since := "2026-07-01")] alias AddMonoid.IsTorsion := IsAddTorsion`). Keeping the old spelling emits a deprecation warning, which the gate's rule 5 forbids; same constant. TechDebt.md §12, row "deprecated names". Site: `ProfinitePSylow.exact_primaryComponentMap` |

### `fixedRep` and the homonym in `RelativeInflation.lean`

`CFT.ProfiniteCohomology.fixedRep` (retired in favour of `Rep.quotientToInvariants`, §C4) *is* in the map
(row added by the ProfiniteCohomology slab). The three `ClassFormations` modules that consumed the retired
alias — `ReciprocityLayerTransport`, `RelativeTNCoeffId`, `RelativeTNCoinduced` — therefore spell every
`fixedRep X U` of `port-source` as `Rep.quotientToInvariants X U` (the same term; the map's replacement).

`CFT/ClassFormations/RelativeInflation.lean` is different: it *declares its own* `fixedRep`, with the
arguments in the other order (`abbrev fixedRep N M := M.quotientToInvariants N`), so inside that module
every occurrence resolves to its own live declaration and the name-keyed substitution would both rename a
declaration of the module being ported (a statement change) and produce the ill-typed
`Rep.quotientToInvariants N M`. `scripts/port_gate_check.py sigdiff` handles this in general: a map entry
is **not** applied to a module when *both* the `port-source` text and the ported file declare the retired
name (`declares()`, with the reasoning in the comment there). Requiring the declaration on both sides keeps
the exemption narrow — the module that really gave the name up (here `CFT/ProfiniteCohomology/FiniteLayers.lean`)
still has the entry applied to its references, and across the 190 modules already in this repository
`RelativeInflation.lean`/`fixedRep` is the only pair that qualifies. Skipping is also the conservative
direction: `port-source`'s own spelling stays the expectation, so no signature a map entry would have
accepted becomes acceptable.

## Removed names with no downstream code reference

`baked`, `curry'_`, `free_`, `les_exact_at_X`, `resBarToBar_comp_`, `resBarToBarComponent_zero_comp_`, `resolutionToBar_comp_`

## Retired *modules* (the whole file is aliases; applying the map above leaves nothing to port)

| module in `port-source` | status in `CFT_clean` | what importers must do |
|---|---|---|
| `CFT/Foundations/LowDegree.lean` | **retired** — its only four declarations (`H0Iso`, `H1Iso`, `H1IsoOfIsTrivial`, `H2Iso`) are thin aliases of `groupCohomology.*` and are rows of the map above; deleted by the "delete every literal Mathlib duplication" sweep (`TechDebt.md` §C4, commit `79319596f`) | replace `import CFT.Foundations.LowDegree` by `import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree` (plus `import CFT.Foundations.CochainComplex` if the file used it transitively) and use the `groupCohomology.*` names, as the already-landed `CFT/Foundations/ExtensionClassification.lean` does |

Recorded 2026-09-29 by task `port-foundations-l01-1` (its module list contained `LowDegree.lean`;
the port of that module is a no-op under the map). Remaining `port-source` importers to fix when
they are ported: `CFT/Foundations/HMinusTwo.lean`, `CFT/Foundations.lean` (aggregator).
## Additions made during the port (each with its justification)

| removed name | downstream files | sites | replacement | why |
|---|---:|---:|---|---|
| `tateδ` | 1 | 24 | `TateCohomology.δ` | TechDebt.md Part III §C4 alias table (line ~2112: `tateδ` → `TateCohomology.δ`, 109 code + 102 doc sites). The thin `noncomputable abbrev tateδ {S} (hS : S.ShortExact) (n : ℤ) := TateCohomology.δ hS n` of `port-source`'s `CFT/Foundations/Tate.lean` was deleted here by the 2026-08-18 "Delete every literal Mathlib duplication; use the upstream names" sweep (commit `79319596f`; `git log -S'abbrev tateδ' --oneline`), which is why `CFT_clean`'s own `CFT/Foundations/TateGroupCohomologyDelta.lean` states `tateδ_comp_isoGroupCohomology` over `TateCohomology.δ`. Same term, no statement change. Added by task `port-classformations-l02-1` for `CFT/ClassFormations/RelativeInflationDelta.lean`. |
| `CFT.Foundations.tateδ` | 1 | 2 | `TateCohomology.δ` | same retirement as the `tateδ` row (TechDebt.md Part III §C4, commit `79319596f`); qualified spelling, the unqualified row's substitution does not fire after a dot (added 2026-10-01, task port-profinitecohomology-l04-2, `TateDeltaNegOneSeam.lean`) |
| `Foundations.tateδ` | 1 | 4 | `TateCohomology.δ` | same retirement as the `tateδ` row (TechDebt.md Part III §C4, commit `79319596f`); partially-qualified spelling inside `namespace CFT` (added 2026-10-01, task port-tatenakayama-l21-1, `CFT/TateNakayama/Duality.lean`: `tateδ_deg_congr`, `dualityShiftPlainIso_inv`, `isIso_tateδ_homSES`, `isIso_tateδ_qSES`) |
| `restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` | 1 | 1 | `restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` (now in `CFT/ClassFormations/RestrictedDeflationTransition.lean`) | homonym collision made inside the port (same situation as the `deflCoeffNeg_hom_coe` row): task port-classformations-l10-1-1 extracted the identical lemma into the earlier `RestrictedDeflationTransition` under port-source's name; the statements differ only in the relabel's proof argument (`h` vs `toSubgroup_le h`, TechDebt.md Part III §C4 row `infTransEquiv`; same term by proof irrelevance). Identity entry: the source declaration is absent from `RestrictedDeflationTateZeroLE.lean`. Added by task port-classformations-l16-4 |
| `CFT.ProfiniteCohomology.fixedRep` | 1 | 2 | `Rep.quotientToInvariants` | same retirement as the `fixedRep` row (TechDebt.md Part III §C4, commit `79319596f`); qualified spelling, the unqualified row's substitution does not fire after a dot (added 2026-10-02, task port-profinitecup-l16-1, `LayerDualColumn.lean`) |
| `ProfiniteCohomology.fixedRep` | 1 | 3 | `Rep.quotientToInvariants` | same retirement as the `fixedRep` row (TechDebt.md Part III §C4, commit `79319596f`); partially qualified spelling inside `namespace CFT`, neither the bare nor the fully qualified row fires after a dot (added 2026-10-02, task port-triviality-l42-1, `Triviality/Sylow.lean`) |
| `AddMonoid.IsTorsion` | 1 | 2 | `IsAddTorsion` | Not a CFT retirement: at the pinned Mathlib `8de4fb72`, `Mathlib/GroupTheory/Torsion.lean:60` reads `@[deprecated (since := "2026-07-01")] alias AddMonoid.IsTorsion := IsAddTorsion`, so the two names are the same predicate and no statement changes. Repointing is forced by `TechDebt.md` Part I §12 / `PORT_STANDARD.md` §3 rule 5 (zero linter warnings in changed files): every use emits a deprecation warning. `CFT_clean` already uses `IsAddTorsion` (`CFT/Foundations/PNilpotent.lean:189`). Added by task `port-duality-l01-1` for `CFT/Duality/PrimaryComponentExtension.lean`. |
| `Foundations.infTransEquiv` | 1 | 2 | `QuotientGroup.quotientQuotientEquivQuotient` | qualified spelling of the `infTransEquiv` row (TechDebt.md Part III §C4; Part I §7 item 9): sigdiff's substitution does not fire after a dot. Same term. Added by task port-duality-l08-1 (`DeflationCoeffCochainNegOne`) |
| `deflCoeffNeg_hom_coe` | 1 | 1 | `deflCoeffNeg_hom_coe` (now in `CFT/Duality/DeflationChainMapNeg.lean`) | homonym collision made inside the port: task port-duality-l07-1 (commit `a4f24e9d1`) extracted port-source's lemma of `DeflationCoeffCochainNegOne` into the earlier `DeflationChainMapNeg` under the same name, generalised to `Subgroup` + `[Finite (G ⧸ V)]`; port-source's statement is its instance `V := ↑V` (checked by an `example` with the exact port-source signature). The identity entry only records that the source declaration is absent from `DeflationCoeffCochainNegOne.lean`. Added by task port-duality-l08-1 |
| `Foundations.shiftDownIter_ihom_iso A 1` | 1 | 1 | `Foundations.shiftDownIter_ihom_iso A (Foundations.QZMod (G := G)) 1` | not a retirement: TechDebt.md Part III §C16 ('Kept name, changed signature', new explicit coefficient `V`; port-time edit list for `Cup/TateDualShiftBridge.lean`) generalised `shiftDownIter_ihom_iso` from `QZMod` to any `V`; port-source's definition is the `V := QZMod` instance. Whole-application key (an argument is inserted). Statement site: `dualShiftBridgeIsoUp_hom_τ₁` (task port-cup-l16-1) |
| `π_coboundary_eq_zero` | 2 | 3 | `groupCohomology.π_cocyclesMk_d` | a move, not a deletion: commit `7c8a0b8fa` moved port-source's `CFT.Foundations.π_coboundary_eq_zero` (LongExactSequence.lean) to `CFT/ForMathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean` as `groupCohomology.π_cocyclesMk_d`, same hypotheses, conclusion and proof (the commit's diff replaces the call `π_coboundary_eq_zero p hdd` by `π_cocyclesMk_d p hd0`). Proof-term consumer only: `cupH_delta_both` in `CFT/Cup/Cohomology.lean` (task port-cup-l20-1) |
| `tateCohomologyFunctor (k := ℤ)` | 1 | 1 | `tateCohomologyFunctor (R := ℤ)` | TechDebt.md Part III §C4: the deleted CFT alias of Mathlib's `tateCohomologyFunctor` named its ring binder `k`, Mathlib's is `R`; same constant and arguments, only the named-argument spelling changes. Whole-application key (the map substitutes on spelling). Site: instance `tateCohomologyFunctor_preservesZero` (task port-cyclic-l20-1) |
| `Foundations.tateδ` | 1 | 4 | `TateCohomology.δ` | TechDebt.md Part III §C4 (`tateδ` → `TateCohomology.δ`, commit `79319596f`); half-qualified spelling the bare and `CFT.`-qualified rows cannot match after a dot. Statement sites in `CFT/ClassFormations/IhomDimShiftDeflationDelta.lean` (task port-classformations-l12-1) |
| `tateZeroTransition_mk` | 1 | 1 | `tateZeroTransition_mk` (CFT/ClassFormations/UniversalNormLimits.lean, `A` implicit) | Duplicate, not a deletion: commit a34f09646 (PORT_STANDARD.md §3 rule 3 API lemma) already landed the same equation under the same name; port-source's later homonym in TateLESQuotZeroLimitIso differs only in `B` explicit and has no consumer (task port-classformations-l17-1) |
| `CFT.Foundations.infTransEquiv` | 1 | 2 | `QuotientGroup.quotientQuotientEquivQuotient` | fully qualified spelling of the `infTransEquiv` row (TechDebt.md Part III §C4, commit `79319596f`): sigdiff's substitution does not fire after a dot. Same term and argument order. Statement sites `wholeInfTransTateTerm_negSucc_single`, `wholeInfTransTateIso_hom_mkQ` in `CFT/ClassFormations/WholeLayerHomologyCompact.lean` (task port-classformations-l18-1) |
| `unSnakeTargetInvLimIso_inv_π` | 1 | 2 | `unSnakeTargetInvLimIso_inv_π_apply` (element form, CFT/ClassFormations/TateLESBoundaryZeroSnakeExactCoeffSquare.lean) | homonym collision made inside the port (same situation as the `deflCoeffNeg_hom_coe` row): commit ee617ea9c (PORT_STANDARD.md §3 rule 3 API lemma) landed the morphism-level `@[reassoc]` cone-leg law under port-source's name in the earlier `TateLESBoundaryZeroSnake`; port-source's element-form homonym keeps its statement verbatim under the `_apply` name. Its one consumer (`unSnakeTargetReconcile_cof_inv_π`, same module) is repointed. Added by task port-classformations-l46-1 |
| `restrictedShortComplex_shortExact hS H` / `… hS ⊤` / `… (splittingSes1_shortExact (G := G)) H` (one- and two-line spellings) / `… (splittingSes2_shortExact C c) H` | 1 | 7 | `(Rep.shortExact_res H.subtype).2 hS` (resp. `(⊤ : Subgroup G).subtype`, the `splittingSes1/2_shortExact` argument) | TechDebt.md Part III §C15 table (commit c79a71c2e), whole-application keys per argument spelling as in the `hSA H` rows of port-cup-l28-1; same proposition (proof argument of `TateCohomology.δ`). Added by task port-tatenakayama-l43-1 for CFT/TateNakayama/Theorem.lean |
| `restrictedShortComplex_shortExact` ⏎ `(splittingSes1_shortExact (G := G₁/G₂)) ⊤` / `… (splittingSes2_shortExact C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)) ⊤` / `… (splittingSes2_shortExact C₂ c₂) ⊤` (two-line spellings) | 1 | 4 | `(Rep.shortExact_res (⊤ : Subgroup Gᵢ).subtype).2 (…)` | TechDebt.md Part III §C15 table (commit c79a71c2e), whole-application keys per argument spelling as in the port-tatenakayama-l43-1 rows; same proposition (proof argument of `TateCohomology.δ`). Added by task port-tatenakayama-l44-1 for CFT/TateNakayama/SplittingModuleGroupIso.lean |
| `Foundations.tateCohomology A (n : ℤ)` / `… A (q : ℤ)` | 1 | 5 | `@tateCohomology k G _ _ (Fintype.ofFinite G) A (n : ℤ)` (resp. `q`) | TechDebt.md Part III §C4 (finding 2): the retired abbrev baked in `Fintype.ofFinite G`; the two transport lemmas of `ClassFormations/DeflationCupProjectionGenuineDecoupledBase.lean` bind explicit `(_i _j : Fintype G)` (local instances), so the bare Mathlib name would elaborate at `_j`. Same term; whole-application key, before the bare `Foundations.tateCohomology` row (task port-classformations-l60-1) |

*Rows filled in / added by `port-classformations-l01-1` (2026-09-29): `map_hom_congr`, `fixedRep`.
The machine-readable source is `tasks/sources/retirement_map.json`.*
