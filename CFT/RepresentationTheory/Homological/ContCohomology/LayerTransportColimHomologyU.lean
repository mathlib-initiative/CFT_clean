/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimHomology

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCochainId

public import CFT.RepresentationTheory.Homological.ContCohomology.ContCochainLayerColim

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso


/-!
# Part 7 (P3): U-side full colimit-comparison iso (Route-A glue, domain side)

This module assembles the **domain-side full colimit-comparison isomorphism**

  `uSideOrdinaryColimHomologyIso A H n :
     colimit (uSideOrdinarySystem A H n)
       ≅ (homologyFunctorN n).obj (colimit (uSideContCochainSystem A H))`

bridging the P3 inhomogeneous-cochain domain-side system and the P4
continuous-cochain domain-side system.  It is the domain-side residual piece
consumed by `colimMap_ordinaryLayerTransportNatTrans_isIso`
(`LayerTransportColimitHomologyIdentify.lean`).

## Route (all pieces except the term-level glue already exist)

1. `HasColimit.isoOfNatIso (uSideBridgeNatIso A H n).symm :
     colimit (uSideOrdinarySystem A H n) ≅ colimit (uSideLayerSystem A H n)`
   — `colimit` of a natural iso is an iso (`uSideBridgeNatIso`,
   `LayerTransportCochainId.lean`).
2. `uSideLayerColimHomologyIso A H n :
     colimit (uSideLayerSystem A H n) ≅ Hⁿ(colimit (uSideCochainSystem A H n))`
   (`LayerTransportColimHomology.lean`).
3. **The domain-side cochain-system glue** `uSideCochainContSystemIso A H n :
     uSideCochainSystem A H n ≅ uSideContCochainSystem A H`, a natural iso of the
   two domain-side cochain systems induced degreewise by the layer-group
   isomorphism `layerGroupEquiv H U` (identifying the finite layer group
   `HU/U = (layerHom H U).range` with `↥H ⧸ (U.subgroupOf H)`) together with the
   finite-discrete continuous-cochain comparison (over the *finite* layer group
   every cochain is continuous).  Its construction is deferred to the proof
   child; the assembly below only consumes its existence.

The final iso is `1 ≪≫ 2 ≪≫ homologyFunctorN n .mapIso (colimit of step 3)`.

## Main definitions

* `uSideCochainContSystemIso` — the missing domain-side cochain-system glue
  (proof deferred).
* `uSideOrdinaryColimHomologyIso` — the assembled full domain-side
  colimit-comparison iso.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology TateCohomology

namespace ContinuousCohomology

universe u

section USideFull

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **The inhomogeneous continuous-layer chain-level inflation** `C^•(H/(H∩U),
A^U) ⟶ C^•(H/(H∩V), A^V)` for `V ≤ U`, using Mathlib's ordinary
`groupCohomology.cochainsMap` (not the continuous-cochain pushforward) of the
conjugated tower map `uSideContTransHom H h` and coefficient inclusion
`uSideContCoeff A H h`.  The inhomogeneous analogue of `uSideContCochainMap`.

`@[implicit_reducible]`: a transparent wrapper — one `cochainsMap` of known maps. -/
-- blueprint.tex triviality:sylow (2) (inhomogeneous continuous-layer inflation)
@[implicit_reducible]
noncomputable def uSideInhomogContMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    inhomogeneousCochains (uSideContRep A H U) ⟶ inhomogeneousCochains (uSideContRep A H V) :=
  groupCohomology.cochainsMap (uSideContTransHom H h) (uSideContCoeff A H h)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Reflexivity for `uSideInhomogContMap` (mirror of `uSideContCochainMap_refl`). -/
theorem uSideInhomogContMap_refl {U : OpenNormalSubgroup G} :
    uSideInhomogContMap A H (le_refl (U : Subgroup G)) = 𝟙 _ := by
  refine Eq.trans (cochainsMap_hom_congr' (uSideContTransHom_refl H)
    (uSideContCoeff A H (le_refl _)) (𝟙 _) ?_) groupCohomology.cochainsMap_id
  rw [uSideContCoeff_hom_toLinearMap]
  ext x
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Transitivity for `uSideInhomogContMap` (mirror of `uSideContCochainMap_comp`). -/
theorem uSideInhomogContMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    uSideInhomogContMap A H h₁ ≫ uSideInhomogContMap A H h₂
      = uSideInhomogContMap A H (h₂.trans h₁) := by
  have hcomp := groupCohomology.cochainsMap_comp
    (A := uSideContRep A H U) (B := uSideContRep A H V) (C := uSideContRep A H W)
    (uSideContTransHom H h₁) (uSideContTransHom H h₂)
    (uSideContCoeff A H h₁) (uSideContCoeff A H h₂)
  rw [uSideInhomogContMap, uSideInhomogContMap, uSideInhomogContMap]
  refine hcomp.symm.trans ?_
  refine cochainsMap_hom_congr' (uSideContTransHom_comp H h₁ h₂) _ _ ?_
  rw [Rep.hom_comp_toLinearMap, uSideContCoeff_hom_toLinearMap, uSideContCoeff_hom_toLinearMap]
  ext x
  rw [LinearMap.comp_apply, Submodule.coe_inclusion, Submodule.coe_inclusion]
  change ((uSideContCoeff A H h₁).hom.toLinearMap x).val = _
  rw [uSideContCoeff_hom_toLinearMap, Submodule.coe_inclusion]

/-- **The inhomogeneous continuous-layer cochain system** (the intermediate
functor bridging `uSideCochainSystem` and `uSideContCochainSystem`): objects
`inhomogeneousCochains (uSideContRep A H U)`, transitions `uSideInhomogContMap`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (intermediate inhomogeneous system)
@[implicit_reducible]
noncomputable def uSideInhomogContSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U := inhomogeneousCochains (uSideContRep A H U.unop)
  map {U V} f := uSideInhomogContMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := have _ := n; uSideInhomogContMap_refl A H
  map_comp _ _ := (uSideInhomogContMap_comp A H _ _).symm

/-- Over the **finite discrete** layer group `↥H ⧸ (H∩U)` every cochain is
continuous, so the continuous-cochain inclusion `contCochainInclusion
(uSideContRep A H U)` is an isomorphism (domain-side analogue of
`finiteLayerContCochainIso`; reuses `isIso_contCochainInclusion`). -/
-- blueprint.tex prop:colim-finite (finite layer: continuous = all cochains, domain side)
@[implicit_reducible]
noncomputable def uSideContCochainInclusionAppIso (U : OpenNormalSubgroup G) :
    contCochainComplex (uSideContRep A H U) ≅ inhomogeneousCochains (uSideContRep A H U) := by
  haveI : DiscreteTopology (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS H U).isOpen'
  exact asIso (contCochainInclusion (uSideContRep A H U))

/-- **Continuous ↦ inhomogeneous continuous-layer natural iso.**  Degreewise
`uSideContCochainInclusionAppIso`; naturality is
`contCochainsMap_comp_contCochainInclusion` for the transition data. -/
-- blueprint.tex prop:colim-finite, profinite-cohom:colim (continuous = inhomogeneous, domain side)
@[implicit_reducible]
noncomputable def uSideContCochainSystemInhomogIso (n : ℕ) :
    uSideContCochainSystem A H ≅ uSideInhomogContSystem A H n :=
  NatIso.ofComponents
    (fun U => uSideContCochainInclusionAppIso A H U.unop)
    (by
      intro U V f
      have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
      change uSideContCochainMap A H h ≫ contCochainInclusion (uSideContRep A H V.unop)
        = contCochainInclusion (uSideContRep A H U.unop) ≫ uSideInhomogContMap A H h
      rw [uSideContCochainMap, uSideInhomogContMap]
      exact contCochainsMap_comp_contCochainInclusion _
        (uSideContTransHom_continuous H h) (uSideContCoeff A H h))

/-- **Inhomogeneous continuous-layer ↦ domain-side finite-layer relabel iso.**
Degreewise the group-iso relabel `cochainsIsoOfCompatiblePair (layerGroupEquiv
H U) (Iso.refl _)` (an iso since `layerGroupEquiv` is a group iso and the
coefficient comparison is the identity, as `uSideContRep A H U` is *definitionally*
`Rep.res (layerGroupEquiv H U) (…)`).  Naturality is the tower compatibility
`uSideContTransHom = (layerGroupEquiv U)⁻¹ ∘ layerRangeMap ∘ (layerGroupEquiv V)`
together with `cochainsMap_comp` and `cochainsMap_hom_congr'`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:functor-limit (b) (group-iso relabel)
@[implicit_reducible]
noncomputable def uSideInhomogRelabelIso (n : ℕ) :
    uSideInhomogContSystem A H n ≅ uSideCochainSystem A H n :=
  NatIso.ofComponents
    (fun U => cochainsIsoOfCompatiblePair (layerGroupEquiv H U.unop)
      (Iso.refl (uSideContRep A H U.unop)))
    (by
      intro U V f
      have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
      change groupCohomology.cochainsMap (uSideContTransHom H h) (uSideContCoeff A H h)
            ≫ groupCohomology.cochainsMap (layerGroupEquiv H V.unop).symm.toMonoidHom
                (compatResSymmHom (layerGroupEquiv H V.unop)
                  (Iso.refl (uSideContRep A H V.unop)))
          = groupCohomology.cochainsMap (layerGroupEquiv H U.unop).symm.toMonoidHom
                (compatResSymmHom (layerGroupEquiv H U.unop)
                  (Iso.refl (uSideContRep A H U.unop)))
            ≫ groupCohomology.cochainsMap (layerRangeMap H h) (domCoeffIncl A H h)
      rw [← groupCohomology.cochainsMap_comp, ← groupCohomology.cochainsMap_comp]
      refine cochainsMap_hom_congr' ?_ _ _ ?_
      · ext x
        simp only [MonoidHom.comp_apply, uSideContTransHom, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply]
      · ext x
        rfl)

/-- **The domain-side cochain-system glue** `uSideCochainSystem A H n ≅
uSideContCochainSystem A H` (`triviality:sylow` (2), `profinite-cohom:colim`).

A natural isomorphism of the two domain-side cochain systems (functors
`(OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ`).  The `U`-object
comparison is `inhomogeneousCochains (Rep.res ((layerHom H U).range).subtype
(fixedRep A U)) ≅ contCochainComplex (uSideContRep A H U)`: the layer group
`HU/U = (layerHom H U).range` is **finite**, so (a) the coefficient rep can be
re-based along the second-isomorphism group iso `layerGroupEquiv H U`
(`LayerIso.lean`) to the `subgroupOf`-quotient `↥H ⧸ (U.subgroupOf H)` via
`cochainsMap` of that iso, and (b) over the finite discrete quotient every
cochain is continuous, so the continuous-cochain inclusion is an iso
(the domain-side analogue of `finiteLayerContCochainIso`).  Naturality is the
`layerRangeMap` / `uSideContTransHom` tower compatibility.

It is assembled from an intermediate *inhomogeneous* continuous-layer system
`uSideInhomogContSystem` (objects `inhomogeneousCochains (uSideContRep A H U)`,
transitions `cochainsMap (uSideContTransHom …) (uSideContCoeff …)`):

* `uSideContCochainSystemInhomogIso : uSideContCochainSystem ≅ uSideInhomogContSystem`
  degreewise `contCochainInclusion` (an iso over each finite discrete layer),
  natural by `contCochainsMap_comp_contCochainInclusion`; and
* `uSideInhomogRelabelIso : uSideInhomogContSystem ≅ uSideCochainSystem`
  degreewise `cochainsIsoOfCompatiblePair (layerGroupEquiv H U) (Iso.refl _)`
  (the group-iso relabel of `groupCohomology.cochainsMap`), natural by the
  `layerRangeMap`/`uSideContTransHom` tower compatibility. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
@[implicit_reducible]
noncomputable def uSideCochainContSystemIso (n : ℕ) :
    uSideCochainSystem A H n ≅ uSideContCochainSystem A H :=
  (uSideInhomogRelabelIso A H n).symm ≪≫ (uSideContCochainSystemInhomogIso A H n).symm

/-- **U-side full colimit-comparison iso** (`triviality:sylow` (2),
`prop:colim-finite`, `profinite-cohom:colim`).  The filtered colimit over
`U ⊴ G` of the ordinary domain-side system `uSideOrdinarySystem A H n`
(`U ↦ Hⁿ(HU/U, A^U)`) is identified with the degree-`n` homology of the filtered
colimit of the domain-side *continuous* finite-layer cochain complexes
`uSideContCochainSystem A H`.

This is the domain-side residual piece of `colimMap_ordinaryLayerTransportNatTrans_isIso`
(the analogue of the H-side `hSideLayerColimHomologyIso`, now carried through the
ordinary→layer bridge on the domain and to the continuous-cochain colimit on the
codomain).  It composes:

1. `HasColimit.isoOfNatIso (uSideBridgeNatIso A H n).symm` (ordinary ⇒ layer);
2. `uSideLayerColimHomologyIso A H n` (layer colimit ⇒ Hⁿ of the inhomogeneous
   cochain colimit);
3. `homologyFunctorN n .mapIso` of `HasColimit.isoOfNatIso
   (uSideCochainContSystemIso A H n)` (inhomogeneous ⇒ continuous cochain
   colimit). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def uSideOrdinaryColimHomologyIso (n : ℕ) :
    colimit (uSideOrdinarySystem A H n) ≅
      (homologyFunctorN (k := k) n).obj (colimit (uSideContCochainSystem A H)) :=
  HasColimit.isoOfNatIso (uSideBridgeNatIso A H n).symm ≪≫
    uSideLayerColimHomologyIso A H n ≪≫
    (homologyFunctorN (k := k) n).mapIso
      (HasColimit.isoOfNatIso (uSideCochainContSystemIso A H n))

end USideFull

end ContinuousCohomology
