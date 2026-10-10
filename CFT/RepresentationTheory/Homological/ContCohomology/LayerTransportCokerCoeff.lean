/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Part 7: coker coefficient representation and its ordinary-cohomology inflation

Coefficient-level half of `triviality-2-3-2-2-4-2-1-1-1-3-1-1`
(the `U`-indexed continuous-cohomology cokernel system `coeffCokerLayerSystem`).
This module builds everything below the continuous-cohomology transport, so the
sibling task (continuous + functor) can be a thin transport on top.

## Home group

The coker coefficient lives over the layer group `(layerHom H U).range = HU/U`,
exactly as `uSideLayerSystem` (`LayerTransportSystems.lean`).  It is the genuine
cokernel of the coefficient inclusion `A^U ↪ (res A)^{H∩U}` packaged as
`coeffComparison A H U` (`LayerCoefficients.lean`), a morphism of
`Rep k ((layerHom H U).range)`.  This is the **same object** as part (b)'s
`layerCoeffShortComplex A H U .X₃` (coker as `Rep k (H ⧸ (U∩H))`) bridged by
`layerGroupEquiv H U`; the `HU/U` home is chosen to slot into a termwise SES with
the already-built `uSideLayerSystem` (`A^U`) and match its transition machinery.

## Main definitions / results

* `cokerRep A H U` — the coker coefficient `Rep k ((layerHom H U).range)`, the
  genuine `cokernel (coeffComparison A H U)`.
* `codCoeffIncl A H h` — the codomain-side coefficient inclusion
  `(res A)^{H∩U} ↪ (res A)^{H∩V}` (the codomain analogue of `domCoeffIncl`),
  equivariant over `layerRangeMap H h`.
* `coeffComparison_naturality` — the naturality square relating the two
  coefficient inclusions through `coeffComparison`.
* `cokerCoeffMap A H h` — the induced coker coefficient morphism
  `Rep.res (layerRangeMap H h) (cokerRep A H U) ⟶ cokerRep A H V`, built through
  `PreservesCokernel.iso` (`Rep.res` preserves cokernels) and `cokernel.map`.
* `cokerRangeInflMap A H h n` — the ordinary-cohomology coker inflation, with its
  `refl` / `comp` functor laws.
* `cokerInflationMap A H h n` — the continuous-cohomology coker inflation
  (ordinary `cokerRangeInflMap` transported through `finiteGroupCohomologyIso`),
  with `refl` / `comp` laws.
* `coeffCokerLayerSystem A H n` — the coker-side `U`-indexed direct system
  `(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`, in the exact `uSideLayerSystem` shape,
  with `coeffCokerLayerSystem_obj` naming its degree-`U` object.

## Reuse

`coeffComparison`(`_injective`), `layerGroupEquiv_symm_mk` (`LayerCoefficients.lean`);
`layerRangeMap`(`_coe/_refl/_comp`), `domCoeffIncl`, `layerRangeInflMap`
(`LayerTransportSystems.lean`); `invariants_comp_subtype_mono` (`FiniteLayers.lean`);
`Rep.instPreservesColimitsResFunctor` (Mathlib);
`groupCohomology.map_congr`, `groupCohomology.map`(`_id/_comp`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation

namespace ContinuousCohomology

universe u

section CokerCoeff

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- **The coker coefficient representation** `coker_U := (res A)^{H∩U} / A^U`, the
genuine cokernel of the coefficient inclusion `coeffComparison A H U`
(`A^U ↪ (res A)^{H∩U}`), as a representation of the finite layer group
`HU/U = (layerHom H U).range`.  This is the same object as part (b)'s
`layerCoeffShortComplex A H U .X₃` (coker over `H ⧸ (U∩H)`) bridged by
`layerGroupEquiv H U`; it is **not** a placeholder. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker coefficient over HU/U)
@[reducible] noncomputable def cokerRep (U : OpenNormalSubgroup G) :
    Rep k ((layerHom H U).range) :=
  cokernel (coeffComparison A H U)

/-- **Codomain-side coefficient inclusion** `(res A)^{H∩U} ↪ (res A)^{H∩V}` for
`V ≤ U` (both open normal), the codomain analogue of `domCoeffIncl`.  Its
underlying map is `Submodule.inclusion` of the monotone inclusion of fixed
submodules of `res A` (`invariants_comp_subtype_mono` along
`(V∩H) ≤ (U∩H)`), equivariant over the layer-group tower map `layerRangeMap H h`.

Equivariance: on the class `[↑h]` (`h ∈ H`) the source acts through
`(layerGroupEquiv H U).symm (layerRangeMap H h [↑h]) = [h]` by `A.ρ (↑h)`, and the
target through `(layerGroupEquiv H V).symm [↑h] = [h]` by the same `A.ρ (↑h)`; the
fixed-submodule inclusion intertwines these.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal (the shape of `domCoeffIncl`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (codomain coefficient inclusion)
@[implicit_reducible]
noncomputable def codCoeffIncl {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    haveI : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
    Rep.res (layerRangeMap H h)
        (Rep.res (layerGroupEquiv H U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))) ⟶
      Rep.res (layerGroupEquiv H V).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  haveI : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
  Rep.ofHom ⟨Submodule.inclusion
      (invariants_comp_subtype_mono (A := Rep.res H.subtype A)
        (Subgroup.subgroupOf_mono H h)), fun g => by
    obtain ⟨q, hh, rfl⟩ := g
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [show (layerRangeMap H h ⟨layerHom H V hh, ⟨hh, rfl⟩⟩ :
        (layerHom H U).range) = ⟨layerHom H U hh, ⟨hh, rfl⟩⟩ from Subtype.ext rfl,
      layerGroupEquiv_symm_mk, layerGroupEquiv_symm_mk]
    rfl⟩

/-- **Naturality square** relating the two coefficient inclusions through the
coefficient comparison map: for `V ≤ U`,

    `res (coeffComparison A H U) ≫ codCoeffIncl A H h
       = domCoeffIncl A H h ≫ coeffComparison A H V`.

Both composites underlie the same submodule inclusion `A^U ↪ (res A)^{H∩V}`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coefficient naturality square)
theorem coeffComparison_naturality {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Rep.resFunctor (layerRangeMap H h)).map (coeffComparison A H U) ≫ codCoeffIncl A H h
      = domCoeffIncl A H h ≫ coeffComparison A H V := by
  apply Rep.hom_ext
  ext x
  rfl

/-- **The induced coker coefficient morphism**
`Rep.res (layerRangeMap H h) (cokerRep A H U) ⟶ cokerRep A H V` for `V ≤ U`.

Since `Rep.res (layerRangeMap H h)` preserves cokernels
(`Rep.instPreservesColimitsResFunctor`), `Rep.res f (cokernel g)` is canonically
`cokernel (Rep.res f g)` (`PreservesCokernel.iso`); the naturality square then
induces the map of cokernels via `cokernel.map`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker coefficient transition)
noncomputable def cokerCoeffMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Rep.res (layerRangeMap H h) (cokerRep A H U) ⟶ cokerRep A H V :=
  (PreservesCokernel.iso (Rep.resFunctor (layerRangeMap H h)) (coeffComparison A H U)).hom ≫
    cokernel.map ((Rep.resFunctor (layerRangeMap H h)).map (coeffComparison A H U))
      (coeffComparison A H V) (domCoeffIncl A H h) (codCoeffIncl A H h)
      (coeffComparison_naturality A H h)

/-- The defining property of `cokerCoeffMap`: it takes the (restricted) cokernel
projection to the codomain inclusion followed by the cokernel projection. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (defining square of cokerCoeffMap)
theorem cokerProj_comp_cokerCoeffMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Rep.resFunctor (layerRangeMap H h)).map (cokernel.π (coeffComparison A H U)) ≫
        cokerCoeffMap A H h
      = codCoeffIncl A H h ≫ cokernel.π (coeffComparison A H V) := by
  rw [cokerCoeffMap, PreservesCokernel.π_iso_hom_assoc]
  exact cokernel.π_desc _ _ _

/-- Element form of the defining square of `cokerCoeffMap`. -/
theorem cokerCoeffMap_π_apply {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (y) :
    (cokerCoeffMap A H h).hom.toLinearMap
        ((cokernel.π (coeffComparison A H U)).hom.toLinearMap y)
      = (cokernel.π (coeffComparison A H V)).hom.toLinearMap
        ((codCoeffIncl A H h).hom.toLinearMap y) :=
  congrArg (fun m => m.hom.toLinearMap y) (cokerProj_comp_cokerCoeffMap A H h)

end CokerCoeff

section Cohomology

open groupCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep k G) (H : Subgroup G)

/-- **Ordinary-group-cohomology coker inflation**
`Hⁿ(HU/U, coker_U) ⟶ Hⁿ(HV/V, coker_V)` for `V ≤ U` (both open normal), via
`groupCohomology.map` applied to the layer-group tower map `layerRangeMap H h` and
the coker coefficient morphism `cokerCoeffMap A H h`.  Parallel to
`layerRangeInflMap`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (ordinary coker inflation)
noncomputable def cokerRangeInflMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    groupCohomology (cokerRep A H U) n ⟶ groupCohomology (cokerRep A H V) n :=
  groupCohomology.map (layerRangeMap H h) (cokerCoeffMap A H h) n

omit [IsTopologicalGroup G] in
/-- Surjectivity of the underlying map of the cokernel projection. -/
theorem cokerProj_surjective (U : OpenNormalSubgroup G) :
    Function.Surjective (cokernel.π (coeffComparison A H U)).hom.toLinearMap :=
  (Rep.epi_iff_surjective (cokernel.π (coeffComparison A H U))).mp inferInstance

omit [IsTopologicalGroup G] in
/-- Identity law for the ordinary coker inflation. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker inflation, refl law)
theorem cokerRangeInflMap_refl {U : OpenNormalSubgroup G} (n : ℕ) :
    cokerRangeInflMap A H (le_refl (U : Subgroup G)) n = 𝟙 _ := by
  rw [cokerRangeInflMap]
  refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) (layerRangeMap_refl H) ?_ n)
    (groupCohomology.map_id (B := cokerRep A H U) (n := n))
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  rw [cokerCoeffMap_π_apply A H (le_refl (U : Subgroup G)) y]
  rfl

omit [IsTopologicalGroup G] in
/-- Composition law for the ordinary coker inflation (transitivity for
`W ≤ V ≤ U`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker inflation, comp law)
theorem cokerRangeInflMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    cokerRangeInflMap A H h₁ n ≫ cokerRangeInflMap A H h₂ n
      = cokerRangeInflMap A H (h₂.trans h₁) n := by
  rw [cokerRangeInflMap, cokerRangeInflMap, cokerRangeInflMap]
  refine (groupCohomology.map_comp (layerRangeMap H h₁) (layerRangeMap H h₂)
    (cokerCoeffMap A H h₁) (cokerCoeffMap A H h₂) n).symm.trans ?_
  refine groupCohomology.map_congr (layerRangeMap_comp H h₁ h₂) ?_ n
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  have hL : (((Rep.resFunctor (layerRangeMap H h₂)).map (cokerCoeffMap A H h₁) ≫
        cokerCoeffMap A H h₂).hom.toLinearMap)
        ((cokernel.π (coeffComparison A H U)).hom.toLinearMap y)
      = (cokerCoeffMap A H h₂).hom.toLinearMap ((cokerCoeffMap A H h₁).hom.toLinearMap
        ((cokernel.π (coeffComparison A H U)).hom.toLinearMap y)) := rfl
  rw [hL, cokerCoeffMap_π_apply A H h₁ y,
    cokerCoeffMap_π_apply A H h₂ ((codCoeffIncl A H h₁).hom.toLinearMap y),
    cokerCoeffMap_π_apply A H (h₂.trans h₁) y]
  congr 1

end Cohomology

section ContinuousSystem

open CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Continuous-cohomology coker inflation**
`Hⁿ_cont(HU/U, coker_U) ⟶ Hⁿ_cont(HV/V, coker_V)` for `V ≤ U`, the transition map
of the coker-side `U`-indexed direct system.  It is the ordinary inflation
`cokerRangeInflMap` transported through `finiteGroupCohomologyIso` (both layer
groups are finite discrete), exactly as `uSideInflationMap` transports
`layerRangeInflMap`.

`@[implicit_reducible]`: a transparent wrapper — the composite of `cokerRangeInflMap` with the
two known isos `finiteGroupCohomologyIso` (the shape of `uSideInflationMap`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (continuous coker inflation)
@[implicit_reducible]
noncomputable def cokerInflationMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (cokerRep A H U))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (cokerRep A H V))) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (finiteGroupCohomologyIso (cokerRep A H U) n).hom ≫
    cokerRangeInflMap A H h n ≫
    (finiteGroupCohomologyIso (cokerRep A H V) n).inv

omit [TotallyDisconnectedSpace G] in
/-- Identity law for the continuous coker inflation. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (continuous coker inflation, refl)
theorem cokerInflationMap_refl {U : OpenNormalSubgroup G} (n : ℕ) :
    cokerInflationMap A H (le_refl (U : Subgroup G)) n = 𝟙 _ := by
  rw [cokerInflationMap, cokerRangeInflMap_refl, Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
/-- Composition law for the continuous coker inflation (transitivity for
`W ≤ V ≤ U`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (continuous coker inflation, comp)
theorem cokerInflationMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    cokerInflationMap A H h₁ n ≫ cokerInflationMap A H h₂ n
      = cokerInflationMap A H (h₂.trans h₁) n := by
  simp only [cokerInflationMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (cokerRangeInflMap A H h₁ n), cokerRangeInflMap_comp]

/-- **Coker-side `U`-indexed direct system** for the layer transport map
(`triviality:sylow` clause (2)).

The functor `U ↦ Hⁿ_cont(HU/U, coker_U)` on the poset of open normal subgroups of
`G` (opposite category), with the continuous coker inflation maps
`cokerInflationMap` as transition morphisms.  It is in the exact same shape as
`uSideLayerSystem` / `hSideLayerSystem`, so its colimit can be identified via
`homologyFunctor_preservesFilteredColimits` / `homologyColimitIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker-side direct system over U)
@[implicit_reducible]
noncomputable def coeffCokerLayerSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U :=
    (forgetTopModuleCat k).obj
      (continuousCohomology n
        (discreteModel (cokerRep A H U.unop)))
  map {U V} f := cokerInflationMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n
  map_id _ := cokerInflationMap_refl A H n
  map_comp _ _ := (cokerInflationMap_comp A H _ _ n).symm

omit [TotallyDisconnectedSpace G] in
/-- The degree-`U` object of the coker-side system `coeffCokerLayerSystem`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (degree-U object of coker system)
theorem coeffCokerLayerSystem_obj (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (coeffCokerLayerSystem A H n).obj U =
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (cokerRep A H U.unop))) := rfl

end ContinuousSystem

end ContinuousCohomology
