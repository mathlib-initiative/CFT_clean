/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems

public import CFT.RepresentationTheory.Homological.ContCohomology.FunctorLimit


/-!
# Domain-side finite-layer cochain system and its homology-level colimit

This module is the domain-side analogue of the H-side cochain-colimit chain
`finiteLayerCochainSystem` / `finiteLayerCochainCocone` /
`isColimit_homology_finiteLayerCochainCocone`
(`ContinuousCochain.lean` / `HomologyCochainColimit.lean`), but for the
`U`-indexed `(HU/U, A^U)` tower of `LayerTransportSystems.lean`.

## Key simplification vs. the H-side

Each layer group `HU/U = (layerHom H U).range` is a **finite** group, so no
continuous-cochain submodule is needed: we use Mathlib's ordinary
`inhomogeneousCochains` directly (unlike the H-side, whose ambient group is the
infinite profinite `H` and needs `contCochainComplex`). Consequently the
transition maps are just `groupCohomology.cochainsMap (layerRangeMap H h)
(domCoeffIncl A H h)`, and the colimit cocone can be taken tautologically as
`colimit.cocone` (the category `CochainComplex (ModuleCat k) ℕ` has the required
filtered colimits).

## Main definitions

* `uSideCochainSystem A H n` — the `U`-indexed diagram
  `U ↦ C^•(HU/U, A^U) = inhomogeneousCochains (Rep.res (…).subtype (Rep.quotientToInvariants A U))`
  with transitions `cochainsMap (layerRangeMap H h) (domCoeffIncl A H h)`.
* `uSideCochainCocone A H n` — its `colimit.cocone` (a colimit tautologically).
* `isColimit_homology_uSideCochainCocone A H n` — the degree-`n` homology functor
  sends that colimit cocone to a colimit cocone, via
  `CofilteredSystem.preservesColimitsOfShape_homologyFunctor` and
  `isColimitOfPreserves`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section USideCochain

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- General chain-level congruence helper for `groupCohomology.cochainsMap`
between *arbitrary* groups (the `ContinuousCochain.cochainsMap_hom_congr`
variant is fixed to the ambient group `G` on the target side): if two group homs
are equal and two coefficient morphisms have equal underlying linear maps, the
induced cochain maps agree. -/
theorem cochainsMap_hom_congr' {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    {A : Rep k G₂} {B : Rep k G₁} {f₁ f₂ : G₁ →* G₂} (hf : f₁ = f₂)
    (φ : Rep.res f₁ A ⟶ B) (ψ : Rep.res f₂ A ⟶ B)
    (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) :
    groupCohomology.cochainsMap f₁ φ = groupCohomology.cochainsMap f₂ ψ := by
  subst hf
  exact congrArg (fun θ => groupCohomology.cochainsMap f₁ θ)
    (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))

/-- **The domain-side chain-level inflation** `C^•(HU/U, A^U) ⟶ C^•(HV/V, A^V)`
for `V ≤ U` (both open normal): the `cochainsMap` of the layer-group tower map
`layerRangeMap H h` and the coefficient inclusion `domCoeffIncl A H h`. This is
the cochain-level lift of `layerRangeInflMap A H h n`
(`layerRangeInflMap = groupCohomology.map` of the same data).

`@[implicit_reducible]`: a transparent wrapper — one `cochainsMap` of known maps. -/
-- blueprint.tex triviality:sylow (2) (domain-side chain-level inflation)
@[implicit_reducible]
noncomputable def uSideCochainMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    inhomogeneousCochains (Rep.res ((layerHom H U).range).subtype
        (Rep.quotientToInvariants A (U : Subgroup G))) ⟶
      inhomogeneousCochains (Rep.res ((layerHom H V).range).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) :=
  groupCohomology.cochainsMap (layerRangeMap H h) (domCoeffIncl A H h)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- The domain-side chain-level inflation of a subgroup into itself is the
identity (mirror of `cochainInflationMap_refl`). -/
@[simp]
theorem uSideCochainMap_refl {U : OpenNormalSubgroup G} :
    uSideCochainMap A H (le_refl (U : Subgroup G)) = 𝟙 _ := by
  rw [uSideCochainMap]
  refine Eq.trans
    (cochainsMap_hom_congr' (layerRangeMap_refl H) (domCoeffIncl A H (le_refl _))
      (𝟙 _) ?_) groupCohomology.cochainsMap_id
  ext x; rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Transitivity of the domain-side chain-level inflation for `W ≤ V ≤ U`
(mirror of `cochainInflationMap_comp`). -/
theorem uSideCochainMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    uSideCochainMap A H h₁ ≫ uSideCochainMap A H h₂
      = uSideCochainMap A H (h₂.trans h₁) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (W : Subgroup G).Normal := W.isNormal'
  have hcomp := groupCohomology.cochainsMap_comp
    (layerRangeMap H h₁) (layerRangeMap H h₂)
    (A := Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
    (B := Rep.res ((layerHom H V).range).subtype (Rep.quotientToInvariants A (V : Subgroup G)))
    (C := Rep.res ((layerHom H W).range).subtype (Rep.quotientToInvariants A (W : Subgroup G)))
    (domCoeffIncl A H h₁) (domCoeffIncl A H h₂)
  rw [uSideCochainMap, uSideCochainMap, uSideCochainMap]
  refine hcomp.symm.trans ?_
  refine cochainsMap_hom_congr' (layerRangeMap_comp H h₁ h₂) _ _ ?_
  ext x; rfl

/-- **The domain-side finite-layer cochain diagram** as a functor on the poset of
open normal subgroups of `G` (opposite category), `U ↦ C^•(HU/U, A^U) =
inhomogeneousCochains (Rep.res (…).subtype (Rep.quotientToInvariants A U))` with the domain-side
chain-level inflation maps as transitions (analogue of
`finiteLayerCochainSystem`). The degree index `n` is carried for signature
uniformity with the H-side and does not affect the diagram (a cochain complex
carries all degrees at once).

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of known objects and of the maps
`uSideCochainMap`, the functor laws `Prop` fields. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (the domain-side cochain diagram over `U`)
@[implicit_reducible]
noncomputable def uSideCochainSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U :=
    haveI : (U.unop : Subgroup G).Normal := U.unop.isNormal'
    inhomogeneousCochains (Rep.res ((layerHom H (U.unop)).range).subtype
      (Rep.quotientToInvariants A (U.unop : Subgroup G)))
  map {U V} f := uSideCochainMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := have _ := n; uSideCochainMap_refl A H
  map_comp _ _ := (uSideCochainMap_comp A H _ _).symm

/-- **The tautological colimit cocone** of the domain-side cochain diagram: since
`CochainComplex (ModuleCat k) ℕ` has the filtered colimits over
`(OpenNormalSubgroup G)ᵒᵖ`, we take `colimit.cocone`, which is a colimit cocone
by construction (analogue of `finiteLayerCochainCocone`, whose apex is instead
the explicit continuous cochain complex; here no explicit apex is needed since
the layer groups are finite).

`@[implicit_reducible]`: a transparent wrapper — it is `colimit.cocone` of the diagram. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (domain-side cochain colimit cocone)
@[implicit_reducible]
noncomputable def uSideCochainCocone (n : ℕ) : Cocone (uSideCochainSystem A H n) :=
  colimit.cocone (uSideCochainSystem A H n)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The homology functor sends the domain-side cochain colimit cocone to a
colimit cocone** (`profinite-cohom:colim`, homology level). Applying the degree-`n`
homology functor to the tautological chain-level colimit cocone
`uSideCochainCocone A H n` again yields a colimit cocone, because the homology
functor preserves the filtered colimit over `(OpenNormalSubgroup G)ᵒᵖ`
(`CofilteredSystem.preservesColimitsOfShape_homologyFunctor`). Mirror of
`isColimit_homology_finiteLayerCochainCocone`. -/
-- blueprint.tex profinite-cohom:colim, triviality:sylow (2) (homology of domain-side colimit)
theorem isColimit_homology_uSideCochainCocone (n : ℕ) :
    Nonempty (IsColimit
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapCocone
        (uSideCochainCocone A H n))) := by
  have := CofilteredSystem.preservesColimitsOfShape_homologyFunctor
    (k := k) (J := (OpenNormalSubgroup G)ᵒᵖ) (ComplexShape.up ℕ) n
  exact ⟨isColimitOfPreserves _ (colimit.isColimit (uSideCochainSystem A H n))⟩

/-- **Domain-side finite-layer bridge natural isomorphism** (analogue of
`finiteLayerBridgeNatIso` in `Colimit.lean`, for the `(HU/U, A^U)` tower).

Componentwise
`(finiteGroupCohomologyIso (Rep.res (…).subtype (Rep.quotientToInvariants A U)) n).symm`,
it identifies the degree-`n` homology of the domain-side inhomogeneous-cochain
system `uSideCochainSystem A H n` with the domain-side continuous-cohomology
layer system `uSideLayerSystem A H n` (`LayerTransportSystems.lean`).

* Term-wise at `U`, `homologyFunctor n .obj (inhomogeneousCochains (Rep.res
  (…).subtype (Rep.quotientToInvariants A U)))` is, definitionally, `groupCohomology (…) n`, and
  `uSideLayerSystem A H n .obj U` is that same `groupCohomology (…) n` pushed
  through `finiteGroupCohomologyIso (…) n .inv`; hence the component is that
  `finiteGroupCohomologyIso`, reversed.
* Naturality across a transition `V ≤ U` is exactly the definition of
  `uSideInflationMap = finiteGroupCohomologyIso.hom ≫ layerRangeInflMap ≫
  finiteGroupCohomologyIso.inv`, together with the definitional identity
  `layerRangeInflMap A H h n = groupCohomology.map (layerRangeMap H h)
  (domCoeffIncl A H h) n = homologyMap (cochainsMap …) n =
  homologyFunctor n .map (uSideCochainMap A H h)` (cf.
  `layerTransportMap_eq_homologyMap_cochainsMap` in `LayerTransportCochainId.lean`).

Naming: the name `uSideBridgeNatIso` is already taken in this namespace
(`LayerTransportCochainId.lean`, the *cohomology-level* iso
`uSideLayerSystem ≅ uSideOrdinarySystem`), so this cochain-homology-level bridge
is named `uSideCochainBridgeNatIso` to avoid the collision when P3b imports
both. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (domain-side finite-layer bridge iso)
noncomputable def uSideCochainBridgeNatIso (n : ℕ) :
    uSideCochainSystem A H n ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n
      ≅ uSideLayerSystem A H n :=
  NatIso.ofComponents
    (fun U =>
      haveI : (U.unop : Subgroup G).Normal := U.unop.isNormal'
      (finiteGroupCohomologyIso
        (Rep.res ((layerHom H U.unop).range).subtype
          (Rep.quotientToInvariants A (U.unop : Subgroup G))) n).symm)
    (by
      intro U V f
      have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
      have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
      have : (V.unop : Subgroup G).Normal := V.unop.isNormal'
      change HomologicalComplex.homologyMap (uSideCochainMap A H h) n
            ≫ (finiteGroupCohomologyIso
                (Rep.res ((layerHom H V.unop).range).subtype
                  (Rep.quotientToInvariants A (V.unop : Subgroup G))) n).inv
          = (finiteGroupCohomologyIso
                (Rep.res ((layerHom H U.unop).range).subtype
                  (Rep.quotientToInvariants A (U.unop : Subgroup G))) n).inv
            ≫ uSideInflationMap A H h n
      rw [uSideInflationMap, Iso.inv_hom_id_assoc]
      rfl)

omit [TotallyDisconnectedSpace G] in
/-- The degree-`U` component of the inverse of `uSideCochainBridgeNatIso` is the layer
`finiteGroupCohomologyIso`.  Consumers rewrite with this instead of unfolding the
`NatIso.ofComponents` construction. -/
theorem uSideCochainBridgeNatIso_inv_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSideCochainBridgeNatIso A H n).inv.app U =
      (finiteGroupCohomologyIso
        (Rep.res ((layerHom H U.unop).range).subtype
          (Rep.quotientToInvariants A (U.unop : Subgroup G))) n).hom :=
  rfl

end USideCochain

end ContinuousCohomology
