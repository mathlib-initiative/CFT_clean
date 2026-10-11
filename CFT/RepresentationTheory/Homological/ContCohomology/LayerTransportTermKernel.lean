/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CoeffColimitIso

public import CFT.RepresentationTheory.Homological.ContCohomology.FilteredColimitExact

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCokerCoeff

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturality

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Part 7: coefficient short exact sequence of `U`-systems and `colim_U coker_U = 0`

Part (a) of the decomposition of `triviality-2-3-2-2-4-2-1-1-1`
(`layerTransport_termKernel_dies`).

The coefficient comparison `coeffComparisonModuleNatTrans A H`
(`CFT/ProfiniteCohomology/CoeffColimitIso.lean`) is the term-wise **mono** of
`(OpenNormalSubgroup G)ᵒᵖ`-indexed module systems

    `fixedModuleSystem A ↪ restrictionIndexFunctor H ⋙ fixedModuleSystem (res A)`,

i.e. `A^U ↪ (res A)^{H∩U}`.  This module packages its **term-wise cokernel
system** `coker_U := (res A)^{H∩U} / A^U` and the induced short exact sequence

    `0 → A^U → (res A)^{H∩U} → coker_U → 0`

in the abelian functor category `(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`, and
proves the key vanishing

    `colim_U coker_U = 0`.

## Why `colim coker = 0`

By `coeffColimMap_isIso` (`CoeffColimitIso.lean`, task
`triviality-2-3-2-2-4-2-2-1`, `prop:colim-finite`) the coefficient comparison
becomes an **isomorphism** after the filtered colimit over `U`; concretely the
functorial colimit map `colim.map (coeffComparisonModuleNatTrans A H)` is an iso
(`colimMap_coeffComparison_isIso`, proved by comparison with `coeffColimMap`).
The colimit of the cokernel projection is then an epimorphism (colimits preserve
epis) which is annihilated by the (epi, hence surjective) colimit comparison, so
it is the zero morphism onto a zero object.

## Main definitions / results

* `ContinuousCohomology.coeffCokerSystem A H` — the term-wise cokernel system.
* `ContinuousCohomology.coeffShortComplex A H` — the SES of `U`-systems
  `0 → A^U → (res A)^{H∩U} → coker_U → 0`.
* `ContinuousCohomology.colimMap_coeffComparison_isIso` — the colimit
  comparison map is an isomorphism.
* `ContinuousCohomology.colim_coeffCoker_isZero` — `colim_U coker_U = 0`.

## Reuse

`coeffComparisonModuleNatTrans`, `coeffColimMap`, `coeffColimMap_isIso`,
`isColimitCoeffCodomainCocone`, `coeffCodomainCocone` (`CoeffColimitIso.lean`);
`fixedModuleSystem`, `fixedModuleCocone`, `isColimitFixedModuleCocone`
(`ModuleColimit.lean`); AB5 filtered-colimit exactness (`FilteredColimitExact.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Rep Representation

namespace ContinuousCohomology

universe u

section TermKernel

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- **Term-wise cokernel system** `coker_U := (res A)^{H∩U} / A^U` of the
coefficient comparison mono `A^U ↪ (res A)^{H∩U}`, as a functor
`(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (cokernel system coker_U)
@[implicit_reducible]
noncomputable def coeffCokerSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat.{u} k :=
  cokernel (coeffComparisonModuleNatTrans A H)

/-- The cokernel projection natTrans `(res A)^{H∩U} ↠ coker_U`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (cokernel projection)
@[implicit_reducible]
noncomputable def coeffCokerProj :
    (restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A)) ⟶
      coeffCokerSystem A H :=
  cokernel.π (coeffComparisonModuleNatTrans A H)

/-- **Coefficient short exact sequence of `U`-systems**
`0 → A^U → (res A)^{H∩U} → coker_U → 0`: the mono is
`coeffComparisonModuleNatTrans A H`, the epi is the cokernel projection. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coefficient SES of U-systems)
@[implicit_reducible]
noncomputable def coeffShortComplex :
    ShortComplex ((OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (coeffComparisonModuleNatTrans A H) (coeffCokerProj A H)
    (cokernel.condition _)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The `coeffShortComplex` is a short exact sequence: the coefficient comparison
is a mono, its cokernel projection is an epi, and the middle is exact (it is the
canonical `f, cokernel.π f` presentation in an abelian category). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coefficient SES is short exact)
theorem coeffShortComplex_shortExact :
    (coeffShortComplex A H).ShortExact := by
  have hm : Mono (coeffShortComplex A H).f := by
    change Mono (coeffComparisonModuleNatTrans A H)
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective
      ⇑(Submodule.inclusion (invariants_le_res (A := A) (H := H) (U := (U.unop : Subgroup G))))
    exact Submodule.inclusion_injective _
  have he : Epi (coeffShortComplex A H).g := by
    change Epi (cokernel.π (coeffComparisonModuleNatTrans A H))
    infer_instance
  exact { exact := ShortComplex.cokernelSequence_exact (coeffComparisonModuleNatTrans A H) }

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **The colimit comparison map is an isomorphism.** The functorial colimit map
`colim.map (coeffComparisonModuleNatTrans A H)` agrees, up to the canonical
colimit comparison isos on both sides, with `coeffColimMap A H hA hHc`, which is
an iso by `coeffColimMap_isIso` (`prop:colim-finite`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colimit comparison is an iso)
theorem colimMap_coeffComparison_isIso (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) :
    IsIso (colim.map (coeffComparisonModuleNatTrans A H)) := by
  suffices h : IsIso (colimMap (coeffComparisonModuleNatTrans A H)) from h
  -- The codomain colimit cocone is isomorphic, as a cocone, to the `res A`-side
  -- cocone `coeffCodomainCocone` (both are colimits of the codomain system).
  let eCod : colimit.cocone (restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A))
      ≅ coeffCodomainCocone A H hHc :=
    (colimit.isColimit _).uniqueUpToIso (isColimitCoeffCodomainCocone A H hA hHc)
  -- Hence the precomposed cocone is a colimit of `fixedModuleSystem A`,
  -- transported from `isColimitPrecomposeCoeff`.
  let hPre : IsColimit ((Cocone.precompose (coeffComparisonModuleNatTrans A H)).obj
      (colimit.cocone (restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A)))) :=
    (isColimitPrecomposeCoeff A H hA hHc).ofIsoColimit
      ((Cocone.precompose (coeffComparisonModuleNatTrans A H)).mapIso eCod).symm
  -- `colimMap F` is definitionally `(colimit.isColimit _).desc` of the precomposed
  -- cocone, which is an iso since that cocone is a colimit (`hPre`).
  exact ((colimit.isColimit (fixedModuleSystem A)).nonempty_isColimit_iff_isIso_desc).mp ⟨hPre⟩

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **`colim_U coker_U = 0`.** The colimit of the term-wise cokernel system
vanishes: the colimit cokernel projection is an epimorphism (colimits preserve
epis) annihilated by the (epi) colimit comparison, hence the zero morphism onto a
zero object. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colim_U coker_U = 0)
theorem colim_coeffCoker_isZero (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) :
    IsZero (colim.obj (coeffCokerSystem A H)) := by
  have : IsIso (colim.map (coeffComparisonModuleNatTrans A H)) :=
    colimMap_coeffComparison_isIso A H hA hHc
  have : Epi (coeffCokerProj A H) := inferInstanceAs (Epi (cokernel.π _))
  have hcomp : colim.map (coeffComparisonModuleNatTrans A H) ≫ colim.map (coeffCokerProj A H)
      = 0 := by
    rw [← Functor.map_comp]
    change colim.map (coeffComparisonModuleNatTrans A H ≫ cokernel.π _) = 0
    rw [cokernel.condition, Functor.map_zero]
  have hproj0 : colim.map (coeffCokerProj A H) = 0 :=
    (cancel_epi (colim.map (coeffComparisonModuleNatTrans A H))).mp
      (by rw [hcomp, comp_zero])
  have : Epi (colim.map (coeffCokerProj A H)) := inferInstance
  exact IsZero.of_epi_eq_zero (colim.map (coeffCokerProj A H)) hproj0

end TermKernel

section LES

/-!
## Part (b): finite-group LES identification of the termwise kernel

For each fixed `U : OpenNormalSubgroup G` write `Q_U := H ⧸ (U ∩ H)` (the finite
layer group `H/(H∩U)`).  The coefficient inclusion `transportCoeff A H U`
(`LayerTransport.lean`), i.e. `A^U ↪ (res A)^{H∩U}` viewed as a **mono of
`Rep k Q_U`**, generates a per-`U` short exact sequence of representations

    `0 → A^U → (res A)^{H∩U} → coker_U → 0`      (`layerCoeffShortComplex`)

whose finite-group long exact sequence supplies the connecting map
`δ_U : Hⁿ⁻¹(Q_U, coker_U) → Hⁿ(Q_U, A^U)` (`layerCoeffδ`, reusing
`groupCohomology.δ`).  By exactness of `mapShortComplex₁` (mathlib
`GroupCohomology.LongExactSequence`) the image of `δ_U` is exactly the kernel of
the cohomology map `Hⁿ(Q_U, transportCoeff)` induced by the coefficient mono —
this is the LES identification requested by the task.

The term-wise transport `layerTransportMap A H U n = groupCohomology.map f φ`
(with `f := layerGroupEquiv H U` a **group iso** and `φ := transportCoeff`)
factors, via `groupCohomology.map_comp`, as the group-iso isomorphism
`groupCohomology.map f (𝟙 _)` followed by `Hⁿ(Q_U, transportCoeff)`; hence the
kernel of `layerTransportMap` is the isomorphic image of `range δ_U`.  The full
group-iso bridge and the `τ_U` (`layerTransportNatTrans`) restatement are the
deferred proof obligations of the child proof task.
-/

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- **Per-`U` coefficient short exact sequence of representations**
`0 → A^U → (res A)^{H∩U} → coker_U → 0` in `Rep k Q_U`, `Q_U := H/(H∩U)`.
The mono is the equivariant coefficient inclusion `transportCoeff A H U`; the epi
is the categorical cokernel projection. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (per-U coefficient SES in Rep k Q_U)
@[implicit_reducible]
noncomputable def layerCoeffShortComplex :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    ShortComplex (Rep k (H ⧸ (U : Subgroup G).subgroupOf H)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  ShortComplex.mk (transportCoeff A H U) (cokernel.π (transportCoeff A H U))
    (cokernel.condition _)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The per-`U` coefficient sequence is short exact: `transportCoeff` is a mono
(it is the injective submodule inclusion `A^U ↪ (res A)^{H∩U}`), the cokernel
projection is an epi, and the middle is exact (canonical `f, cokernel.π f`
presentation in an abelian category). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (per-U coefficient SES is short exact)
theorem layerCoeffShortComplex_shortExact :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    (layerCoeffShortComplex A H U).ShortExact := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  have hm : Mono (layerCoeffShortComplex A H U).f := by
    change Mono (transportCoeff A H U)
    rw [Rep.mono_iff_injective]
    exact Submodule.inclusion_injective invariants_le_res
  have he : Epi (layerCoeffShortComplex A H U).g := by
    change Epi (cokernel.π (transportCoeff A H U))
    infer_instance
  exact { exact := ShortComplex.cokernelSequence_exact (transportCoeff A H U) }

/-- **Finite-group connecting map** `δ_U : Hⁿ⁻¹(Q_U, coker_U) → Hⁿ(Q_U, A^U)`
for the per-`U` coefficient SES, reusing `groupCohomology.δ`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (connecting map δ_U of the per-U SES)
noncomputable def layerCoeffδ (i j : ℕ) (hij : i + 1 = j) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    groupCohomology (layerCoeffShortComplex A H U).X₃ i ⟶
      groupCohomology (layerCoeffShortComplex A H U).X₁ j :=
  groupCohomology.δ (layerCoeffShortComplex_shortExact A H U) i j hij

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **LES identification of the termwise kernel (coefficient level).** By
exactness of the finite-group long exact sequence for the per-`U` coefficient SES,
the kernel of the coefficient-map cohomology `Hⁿ(Q_U, transportCoeff)` equals the
image of the connecting map `δ_U` out of `Hⁿ⁻¹(Q_U, coker_U)`:

    `ker Hⁿ(Q_U, transportCoeff) = range δ_U`.

This is the reusable identification requested by the task; part (c) combines it
with `colim_U coker_U = 0` to conclude the kernel dies in the colimit. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (ker Hⁿ(transportCoeff) = image δ_U)
theorem layerCoeff_ker_eq_range_δ (i j : ℕ) (hij : i + 1 = j) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    LinearMap.ker
        (groupCohomology.map (MonoidHom.id _) (transportCoeff A H U) j).hom
      = LinearMap.range (layerCoeffδ A H U i j hij).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  have h := (groupCohomology.mapShortComplex₁_exact
    (layerCoeffShortComplex_shortExact A H U) hij).moduleCat_range_eq_ker
  exact h.symm

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **LES identification of the termwise kernel (transport level).** The kernel
of the ordinary group-cohomology layer transport `layerTransportMap A H U n`
is the image, under the group-iso isomorphism `groupCohomology.map
(layerGroupEquiv H U) (𝟙 _)`, of the kernel of `Hⁿ(Q_U, transportCoeff)`, i.e.
(via `layerCoeff_ker_eq_range_δ`) the image of `range δ_U`.  Concretely a class
dies under `τ_U` iff its group-iso transport lies in `range δ_U`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (ker τ_U = image δ_U, transport level)
theorem layerTransportMap_ker_eq (i j : ℕ) (hij : i + 1 = j)
    (x : groupCohomology (Rep.res ((layerHom H U).range).subtype
      (Rep.quotientToInvariants A (U : Subgroup G))) j) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    (layerTransportMap A H U j).hom x = 0 ↔
      (groupCohomology.map (layerGroupEquiv H U).toMonoidHom (𝟙 _) j).hom x
        ∈ LinearMap.range (layerCoeffδ A H U i j hij).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  -- Factor the layer transport `map f transportCoeff` as
  -- `map f (𝟙) ≫ map (id) transportCoeff` via `groupCohomology.map_comp`.
  have hfac : layerTransportMap A H U j =
      groupCohomology.map (layerGroupEquiv H U).toMonoidHom (𝟙 _) j ≫
        groupCohomology.map (MonoidHom.id _) (transportCoeff A H U) j := by
    rw [layerTransportMap, ← groupCohomology.map_comp]
    rfl
  have heq : (layerTransportMap A H U j).hom x =
      (groupCohomology.map (MonoidHom.id _) (transportCoeff A H U) j).hom
        ((groupCohomology.map (layerGroupEquiv H U).toMonoidHom (𝟙 _) j).hom x) := by
    rw [hfac]; rfl
  rw [heq, ← layerCoeff_ker_eq_range_δ A H U i j hij]
  exact (LinearMap.mem_ker).symm

end LES

section Assembly

/-!
## Part (c'): the connecting/transport short complex of `U`-systems and its
colimit exactness

This assembles the connecting map `δ` and the term transport
`layerTransportNatTrans` into a `ShortComplex` of `U`-diagrams

    `coeffCokerLayerSystem (n-1) --δ--> uSideLayerSystem n --τ--> hSideLayerSystem n`,

proves it is **levelwise exact** at the middle term, and applies the AB5 bridge
`colim_mapShortComplex_exact` (`FilteredColimitExact.lean`) to conclude the
colimit short complex is exact.

The connecting map is built natively over the layer group `HU/U =
(layerHom H U).range`: the coefficient short exact sequence
`0 → A^U → (res A)^{H∩U} → coker_U → 0` of `Rep k (HU/U)`
(`cokerLayerShortComplex`, the same SES as part (b)'s `layerCoeffShortComplex`
bridged by `layerGroupEquiv H U`) has connecting map `groupCohomology.δ`, which is
transported through `finiteGroupCohomologyIso` into the continuous-cohomology
shape of the `U`-systems (exactly as `uSideInflationMap` transports
`layerRangeInflMap`).
-/

open groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Per-`U` coefficient short exact sequence over the layer group `HU/U`**
`0 → A^U → (res A)^{H∩U} → coker_U → 0` in `Rep k (HU/U)`, `HU/U =
(layerHom H U).range`.  The mono is the coefficient comparison
`coeffComparison A H U`; the epi is the categorical cokernel projection, so
`X₃ = cokerRep A H U`.  This is the same SES as part (b)'s `layerCoeffShortComplex`
transported to the `HU/U` home along `layerGroupEquiv H U`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (per-U coefficient SES over HU/U)
@[implicit_reducible]
noncomputable def cokerLayerShortComplex (U : OpenNormalSubgroup G) :
    ShortComplex (Rep k ((layerHom H U).range)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  ShortComplex.mk (coeffComparison A H U) (cokernel.π (coeffComparison A H U))
    (cokernel.condition _)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The per-`U` coefficient sequence over `HU/U` is short exact: `coeffComparison`
is a mono (the injective submodule inclusion `A^U ↪ (res A)^{H∩U}`), the cokernel
projection is an epi, and the middle is exact (canonical `f, cokernel.π f`
presentation in an abelian category). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (SES over HU/U is short exact)
theorem cokerLayerShortComplex_shortExact (U : OpenNormalSubgroup G) :
    (cokerLayerShortComplex A H U).ShortExact := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  have hm : Mono (cokerLayerShortComplex A H U).f := by
    change Mono (coeffComparison A H U)
    rw [Rep.mono_iff_injective]
    exact coeffComparison_injective A H U
  have he : Epi (cokerLayerShortComplex A H U).g := by
    change Epi (cokernel.π (coeffComparison A H U))
    infer_instance
  exact { exact := ShortComplex.cokernelSequence_exact (coeffComparison A H U) }

/-- **The degree-`U` connecting map** in the continuous-cohomology shape:
`Hⁱ_cont(HU/U, coker_U) ⟶ Hʲ_cont(HU/U, A^U)` for `i + 1 = j`, obtained by
transporting the ordinary connecting map `groupCohomology.δ` of
`cokerLayerShortComplex` through `finiteGroupCohomologyIso` on both sides.  Its
domain is `(coeffCokerLayerSystem A H i).obj U` and its codomain is
`(uSideLayerSystem A H j).obj U`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (connecting map δ_U, continuous shape)
@[implicit_reducible]
noncomputable def coeffCokerδLevel (U : (OpenNormalSubgroup G)ᵒᵖ) (i j : ℕ)
    (hij : i + 1 = j) :
    (coeffCokerLayerSystem A H i).obj U ⟶ (uSideLayerSystem A H j).obj U :=
  (finiteGroupCohomologyIso (cokerRep A H U.unop) i).hom ≫
    groupCohomology.δ (cokerLayerShortComplex_shortExact A H U.unop) i j hij ≫
    (finiteGroupCohomologyIso
      (Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
          (U.unop : Subgroup G))) j).inv

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Ordinary-cohomology naturality of the connecting map `δ`** for the layer
tower.  For `V ≤ U` (both open normal), the ordinary coker inflation
`cokerRangeInflMap` composed with the level-`V` connecting map equals the level-`U`
connecting map composed with the ordinary domain-side inflation `layerRangeInflMap`:

`cokerRangeInflMap A H h i ≫ δ_V = δ_U ≫ layerRangeInflMap A H h j`.

This is naturality of `groupCohomology.δ` for the change-of-group morphism of
short exact sequences `cokerLayerShortComplex A H U ⟶ cokerLayerShortComplex A H V`
induced by `layerRangeMap H h` on groups and `(domCoeffIncl, codCoeffIncl,
cokerCoeffMap)` on coefficients (the `coeffComparison_naturality` /
`cokerProj_comp_cokerCoeffMap` squares), a specialization of the general
`TateCohomology.map_comm_δ`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (ordinary δ-naturality square)
theorem cokerRangeInflMap_comm_δ {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (i j : ℕ) (hij : i + 1 = j) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    cokerRangeInflMap A H h i ≫
        groupCohomology.δ (cokerLayerShortComplex_shortExact A H V) i j hij
      = groupCohomology.δ (cokerLayerShortComplex_shortExact A H U) i j hij ≫
          layerRangeInflMap A H h j := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V : Subgroup G).Normal := V.isNormal'
  exact TateCohomology.map_comm_δ (layerRangeMap H h)
    (cokerLayerShortComplex_shortExact A H U) (cokerLayerShortComplex_shortExact A H V)
    (domCoeffIncl A H h) (codCoeffIncl A H h) (cokerCoeffMap A H h)
    (coeffComparison_naturality A H h) (cokerProj_comp_cokerCoeffMap A H h) i j hij

omit [TotallyDisconnectedSpace G] in
/-- **Continuous-shape naturality of the connecting map** (`triviality:sylow`
clause (2)).  For `f : U ⟶ V` in `(OpenNormalSubgroup G)ᵒᵖ`, the coker-side
inflation transition followed by the level-`V` connecting map equals the level-`U`
connecting map followed by the `A^U`-side inflation transition — i.e. the
continuous connecting map `coeffCokerδLevel` commutes with the inflation
transition maps (`cokerInflationMap`, `uSideInflationMap`).  The
`finiteGroupCohomologyIso` conjugations telescope, reducing to the ordinary
square `cokerRangeInflMap_comm_δ`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (continuous δ-naturality square)
theorem coeffCokerδLevel_naturality (i j : ℕ) (hij : i + 1 = j)
    {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V) :
    (coeffCokerLayerSystem A H i).map f ≫ coeffCokerδLevel A H V i j hij
      = coeffCokerδLevel A H U i j hij ≫ (uSideLayerSystem A H j).map f := by
  have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
  -- Restate the goal fully expanded and with RAW object types (defeq to the
  -- functor-typed goal) so the `finiteGroupCohomologyIso` cancellations fire
  -- without tripping over the `(coeffCokerLayerSystem ...).obj` seam.
  change ((finiteGroupCohomologyIso (cokerRep A H U.unop) i).hom ≫
        cokerRangeInflMap A H h i ≫ (finiteGroupCohomologyIso (cokerRep A H V.unop) i).inv) ≫
      ((finiteGroupCohomologyIso (cokerRep A H V.unop) i).hom ≫
        groupCohomology.δ (cokerLayerShortComplex_shortExact A H V.unop) i j hij ≫
        (finiteGroupCohomologyIso
          (Rep.res ((layerHom H V.unop).range).subtype
            (Rep.quotientToInvariants A (V.unop : Subgroup G))) j).inv)
    = ((finiteGroupCohomologyIso (cokerRep A H U.unop) i).hom ≫
        groupCohomology.δ (cokerLayerShortComplex_shortExact A H U.unop) i j hij ≫
        (finiteGroupCohomologyIso
          (Rep.res ((layerHom H U.unop).range).subtype
            (Rep.quotientToInvariants A (U.unop : Subgroup G))) j).inv) ≫
      ((finiteGroupCohomologyIso
            (Rep.res ((layerHom H U.unop).range).subtype
              (Rep.quotientToInvariants A (U.unop : Subgroup G))) j).hom ≫
        layerRangeInflMap A H h j ≫
        (finiteGroupCohomologyIso
          (Rep.res ((layerHom H V.unop).range).subtype
            (Rep.quotientToInvariants A (V.unop : Subgroup G))) j).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% (cokerRangeInflMap_comm_δ A H h i j hij)]

/-- **Connecting natural transformation of `U`-systems**
`δ : coeffCokerLayerSystem A H i ⟶ uSideLayerSystem A H j` (`i + 1 = j`).

Its degree-`U` component is `coeffCokerδLevel`.  Naturality expresses that the
continuous connecting map commutes with the inflation transition maps
(`cokerInflationMap` on the coker side, `uSideInflationMap` on the `A^U` side),
i.e. the long-exact-sequence connecting map is natural in the layer tower — the
deferred proof obligation of the child proof task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (δ as a natTrans of U-systems)
@[implicit_reducible]
noncomputable def coeffCokerδNatTrans (i j : ℕ) (hij : i + 1 = j) :
    coeffCokerLayerSystem A H i ⟶ uSideLayerSystem A H j where
  app U := coeffCokerδLevel A H U i j hij
  naturality _ _ f := coeffCokerδLevel_naturality A H i j hij f

omit [TotallyDisconnectedSpace G] in
/-- The degree-`U` component of `coeffCokerδNatTrans` is `coeffCokerδLevel`. -/
theorem coeffCokerδNatTrans_app (i j : ℕ) (hij : i + 1 = j) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (coeffCokerδNatTrans A H i j hij).app U = coeffCokerδLevel A H U i j hij :=
  rfl

/-- **Identity-carrier bridge morphism** `res f (res f⁻¹ Y) ⟶ Y` for the layer
group iso `f = layerGroupEquiv H U`, `Y = (res A)^{H∩U}`.  Its underlying linear
map is the identity; equivariance holds because
`f.symm (f q) = q` (`MulEquiv.symm_apply_apply`).  This bridges the two
presentations of the coefficient inclusion, `coeffComparison` (over `HU/U`) and
`transportCoeff` (over `H/(H∩U)`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (res-cancellation bridge for the layer iso)
@[implicit_reducible]
noncomputable def transportBridge (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    Rep.res (layerGroupEquiv H U).toMonoidHom
        (Rep.res (layerGroupEquiv H U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))) ⟶
      Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  Rep.ofHom ⟨LinearMap.id, fun q => by
    ext y
    simp only [Rep.res_obj_ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, LinearMap.id_comp, LinearMap.comp_id]⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Factorisation of the coefficient inclusion.** `transportCoeff` (over
`H/(H∩U)`) is the restriction along the layer iso of `coeffComparison` (over
`HU/U`), followed by the identity-carrier bridge. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (transportCoeff = res(coeffComparison) ≫
-- bridge)
theorem transportCoeff_eq (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    transportCoeff A H U =
      (Rep.resFunctor (layerGroupEquiv H U).toMonoidHom).map (coeffComparison A H U) ≫
        transportBridge A H U := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  apply Rep.hom_ext
  ext x
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Composability half of the finite-group LES (`δ` then the next term is
zero), transport level.** The connecting map `δ_U` (over `HU/U`) followed by the
ordinary layer transport `layerTransportMap` is zero: it factors through
`δ_U ≫ Hⁿ(coeffComparison) = 0` (the `ShortComplex.zero` of `mapShortComplex₁`)
followed by the layer-iso bridge. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (δ_U ≫ τ_U = 0, ordinary-cohomology level)
theorem coeffCokerδ_layerTransportMap_zero (U : OpenNormalSubgroup G) (i j : ℕ)
    (hij : i + 1 = j) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    groupCohomology.δ (cokerLayerShortComplex_shortExact A H U) i j hij ≫
        layerTransportMap A H U j = 0 := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  -- Factor `layerTransportMap = Hⁿ(coeffComparison) ≫ Hⁿ(bridge)`.
  have hcomp := groupCohomology.map_comp
    (A := Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
    (B := Rep.res (layerGroupEquiv H U).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (C := Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
    (MonoidHom.id ((layerHom H U).range))
    (layerGroupEquiv H U).toMonoidHom (coeffComparison A H U) (transportBridge A H U) j
  have hfac : layerTransportMap A H U j =
      groupCohomology.map (MonoidHom.id _) (coeffComparison A H U) j ≫
        groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportBridge A H U) j := by
    rw [layerTransportMap, transportCoeff_eq A H U]; exact hcomp
  -- Composability of the LES for the `HU/U` coefficient SES.
  have hz : groupCohomology.δ (cokerLayerShortComplex_shortExact A H U) i j hij ≫
      groupCohomology.map (MonoidHom.id _) (coeffComparison A H U) j = 0 :=
    (groupCohomology.mapShortComplex₁ (cokerLayerShortComplex_shortExact A H U) hij).zero
  rw [hfac]
  calc groupCohomology.δ (cokerLayerShortComplex_shortExact A H U) i j hij ≫
        (groupCohomology.map (MonoidHom.id _) (coeffComparison A H U) j ≫
          groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportBridge A H U) j)
      = (groupCohomology.δ (cokerLayerShortComplex_shortExact A H U) i j hij ≫
          groupCohomology.map (MonoidHom.id _) (coeffComparison A H U) j) ≫
          groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportBridge A H U) j :=
        (Category.assoc _ _ _).symm
    _ = 0 ≫ groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportBridge A H U) j := by
          rw [hz]
    _ = 0 := Limits.zero_comp

omit [TotallyDisconnectedSpace G] in
/-- **Levelwise zero-composite of the connecting/transport short complex.** For
each `U`, the degree-`U` connecting map composed with the continuous layer
transport is zero. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (δ_U ≫ τ_U = 0, continuous level)
theorem coeffCokerδLevel_continuousLayerTransport_zero (U : (OpenNormalSubgroup G)ᵒᵖ)
    (i j : ℕ) (hij : i + 1 = j) :
    coeffCokerδLevel A H U i j hij ≫ continuousLayerTransportMap A H U.unop j = 0 := by
  -- Re-spell the connecting map with its (defeq) unfolded codomain so the middle
  -- iso cancellation and the key lemma rewrite are type-correct, and use `change`
  -- to spell the whole composite with its intrinsic (forget-object) domain.
  set d : groupCohomology (cokerRep A H U.unop) i ⟶
      groupCohomology (Rep.res ((layerHom H U.unop).range).subtype
        (Rep.quotientToInvariants A (U.unop : Subgroup G))) j :=
    groupCohomology.δ (cokerLayerShortComplex_shortExact A H U.unop) i j hij with hd
  have hdkey : d ≫ layerTransportMap A H U.unop j = 0 :=
    coeffCokerδ_layerTransportMap_zero A H U.unop i j hij
  change ((finiteGroupCohomologyIso (cokerRep A H U.unop) i).hom ≫ d ≫
        (finiteGroupCohomologyIso (Rep.res ((layerHom H U.unop).range).subtype
            (Rep.quotientToInvariants A (U.unop : Subgroup G))) j).inv) ≫
      ((finiteGroupCohomologyIso (Rep.res ((layerHom H U.unop).range).subtype
            (Rep.quotientToInvariants A (U.unop : Subgroup G))) j).hom ≫
        layerTransportMap A H U.unop j ≫
        (finiteGroupCohomologyIso
          (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((U.unop : Subgroup G).subgroupOf H)) j).inv) = 0
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hdkey,
    Limits.zero_comp, Limits.comp_zero]

/-- **The connecting/transport short complex of `U`-systems**

    `coeffCokerLayerSystem (n-1) --δ--> uSideLayerSystem n --τ--> hSideLayerSystem n`

in the abelian functor category `(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`.  The
first map is the connecting natTrans `coeffCokerδNatTrans`; the second is the term
transport `layerTransportNatTrans A H hHc n`.  The zero-composite condition
`δ ≫ τ = 0` is the levelwise `im δ_U ⊆ ker τ_U` (from the LES), deferred to the
child proof task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (connecting/transport short complex)
@[implicit_reducible]
noncomputable def layerTransportTermShortComplex (hHc : IsClosed (H : Set G))
    (i j : ℕ) (hij : i + 1 = j) :
    ShortComplex ((OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (coeffCokerδNatTrans A H i j hij) (layerTransportNatTrans A H hHc j)
    (by
      refine NatTrans.ext (funext fun U => ?_)
      rw [NatTrans.comp_app, coeffCokerδNatTrans_app, layerTransportNatTrans_app,
        NatTrans.app_zero, ← Category.assoc,
            coeffCokerδLevel_continuousLayerTransport_zero A H U i j hij,
        Limits.zero_comp])

/-- The first map of `layerTransportTermShortComplex` is `coeffCokerδNatTrans`. -/
theorem layerTransportTermShortComplex_f (hHc : IsClosed (H : Set G)) (i j : ℕ) (hij : i + 1 = j) :
    (layerTransportTermShortComplex A H hHc i j hij).f = coeffCokerδNatTrans A H i j hij :=
  rfl

/-- The second map of `layerTransportTermShortComplex` is `layerTransportNatTrans`. -/
theorem layerTransportTermShortComplex_g (hHc : IsClosed (H : Set G)) (i j : ℕ) (hij : i + 1 = j) :
    (layerTransportTermShortComplex A H hHc i j hij).g = layerTransportNatTrans A H hHc j :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **Levelwise exactness at the middle term.** For each `U`, the evaluation of
`layerTransportTermShortComplex` at `U` is exact, i.e. `ker τ_U = im δ_U`.  This is
part (b)'s `layerCoeff_ker_eq_range_δ` / `layerTransportMap_ker_eq` transported
through the continuous-cohomology identification (`finiteGroupCohomologyIso`,
`layerGroupEquiv`).  Deferred to the child proof task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (levelwise exactness ker τ_U = im δ_U)
theorem layerTransportTermShortComplex_exact_levelwise (hHc : IsClosed (H : Set G))
    (i j : ℕ) (hij : i + 1 = j)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    ((layerTransportTermShortComplex A H hHc i j hij).map
      ((CategoryTheory.evaluation (OpenNormalSubgroup G)ᵒᵖ (ModuleCat.{u} k)).obj U)).Exact := by
  -- Length (~80 lines): necessary in substance — exactness of the ordinary short complex `T`
  -- (LES exactness at the middle term plus the factorisation `τ = H(coeffComparison) ≫ H(bridge)`
  -- with the bridge an iso, `hTexact`) and its transport across three `finiteGroupCohomologyIso`s
  -- (two square obligations). The general step is already extracted (`transportCoeff_eq`,
  -- `coeffCokerδ_layerTransportMap_zero`); what remains is one-off bookkeeping. The construction
  -- question is `finiteGroupCohomologyIso` lacking an iso-of-short-complexes form (see the
  -- annotation); strategy direct, not circular.
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
  -- The three `finiteGroupCohomologyIso` identifications between the evaluated
  -- (continuous-cohomology) terms and ordinary group cohomology over `HU/U`.
  set e₁ := finiteGroupCohomologyIso (cokerRep A H U.unop) i with he₁
  set e₂ := finiteGroupCohomologyIso
    (Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
        (U.unop : Subgroup G))) j with he₂
  set e₃ := (hSideCoeffIso A H hHc j U).symm ≪≫ finiteGroupCohomologyIso
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H)) j with he₃
  -- The ordinary short complex over `HU/U`:
  --   Hⁱ(HU/U, coker_U) --δ--> Hʲ(HU/U, A^U) --τ--> Hʲ(H/(H∩U), (res A)^{H∩U}).
  set δ := groupCohomology.δ (cokerLayerShortComplex_shortExact A H U.unop) i j hij with hδ
  set τ := layerTransportMap A H U.unop j with hτ
  set T : ShortComplex (ModuleCat.{u} k) :=
    ShortComplex.mk δ τ (coeffCokerδ_layerTransportMap_zero A H U.unop i j hij) with hT
  -- **`T` is exact.** By the finite-group LES for the coefficient SES over `HU/U`
  -- the range of `δ` is the kernel of `Hʲ(id, coeffComparison)`; and `τ` factors
  -- as `Hʲ(id, coeffComparison) ≫ (group-iso iso)`, so the two kernels agree.
  have hTexact : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    -- LES: range δ = ker (map id coeffComparison).
    have hLES := (groupCohomology.mapShortComplex₁_exact
      (cokerLayerShortComplex_shortExact A H U.unop) hij).moduleCat_range_eq_ker
    -- Factor `τ = Hʲ(id, coeffComparison) ≫ Hʲ(layerGroupEquiv, bridge)`.
    have hcomp := groupCohomology.map_comp
      (A := Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
          (U.unop : Subgroup G)))
      (B := Rep.res (layerGroupEquiv H U.unop).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H)))
      (C := Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H))
      (MonoidHom.id ((layerHom H U.unop).range))
      (layerGroupEquiv H U.unop).toMonoidHom (coeffComparison A H U.unop)
      (transportBridge A H U.unop) j
    have hfac : τ =
        groupCohomology.map (MonoidHom.id _) (coeffComparison A H U.unop) j ≫
          groupCohomology.map (layerGroupEquiv H U.unop).toMonoidHom
            (transportBridge A H U.unop) j := by
      rw [hτ, layerTransportMap, transportCoeff_eq A H U.unop]; exact hcomp
    -- The bridge factor is an iso (identity carrier + group iso).
    have : IsIso (transportBridge A H U.unop) := by
      have : Mono (transportBridge A H U.unop) := by
        rw [Rep.mono_iff_injective]; exact Function.injective_id
      have : Epi (transportBridge A H U.unop) := by
        rw [Rep.epi_iff_surjective]; exact Function.surjective_id
      exact isIso_of_mono_of_epi _
    have : IsIso (groupCohomology.map (layerGroupEquiv H U.unop).toMonoidHom
        (transportBridge A H U.unop) j) :=
      (groupCohomology.mapIso
        (A := Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H))
        (B := Rep.res (layerGroupEquiv H U.unop).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H)))
        (layerGroupEquiv H U.unop).symm (LinearEquiv.refl k _)
        (fun _ => LinearMap.ext fun _ => rfl) j).isIso_hom
    have hρinj : Function.Injective
        (groupCohomology.map (layerGroupEquiv H U.unop).toMonoidHom
          (transportBridge A H U.unop) j).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    -- Assemble: range δ = ker (map id coeffComparison) = ker τ.
    change LinearMap.range δ.hom = LinearMap.ker τ.hom
    have hkers : LinearMap.ker τ.hom =
        LinearMap.ker
          (groupCohomology.map (MonoidHom.id _) (coeffComparison A H U.unop) j).hom := by
      rw [hfac, ModuleCat.hom_comp,
        LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hρinj)]
    rw [hkers]; exact hLES
  -- Transport exactness across the `finiteGroupCohomologyIso` isos: the evaluated
  -- short complex is isomorphic to `T`.
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_).symm hTexact
  · -- e₁.hom ≫ δ = coeffCokerδLevel ≫ e₂.hom
    rw [ShortComplex.map_f, evaluation_obj_map, layerTransportTermShortComplex_f,
      coeffCokerδNatTrans_app, coeffCokerδLevel, ← hδ, ← he₁, ← he₂]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  · -- e₂.hom ≫ τ = continuousLayerTransportMap ≫ e₃.hom
    rw [ShortComplex.map_g, evaluation_obj_map, layerTransportTermShortComplex_g,
      layerTransportNatTrans_app, he₃, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, continuousLayerTransportMap, ← hτ, ← he₂]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- **Colimit exactness (AB5).** The colimit short complex
`colim δ`, `colim τ` is exact at `colim (uSideLayerSystem n)`: filtered colimits
are exact (`colim_mapShortComplex_exact`), so the levelwise-exact
`layerTransportTermShortComplex` maps to an exact colimit short complex. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colimit short complex is exact, AB5)
theorem layerTransportTermShortComplex_colim_exact (hHc : IsClosed (H : Set G))
    (i j : ℕ) (hij : i + 1 = j) :
    ((layerTransportTermShortComplex A H hHc i j hij).map
      (colim (J := (OpenNormalSubgroup G)ᵒᵖ) (C := ModuleCat.{u} k))).Exact :=
  colim_mapShortComplex_exact _
    (layerTransportTermShortComplex_exact_levelwise A H hHc i j hij)

end Assembly

end ContinuousCohomology
