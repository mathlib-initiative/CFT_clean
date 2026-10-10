/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturalityOrdinary

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimitCont

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport


/-!
# Part 7: cochain-level / conjugation identification of the layer transport natTrans

This module is the home of the P1–P2 sub-lemmas of the Route-A proof of
`colimMap_layerTransportNatTrans_isIso`
(`CFT/ProfiniteCohomology/LayerTransportColimitHomologyIdentify.lean`), for the
profinite triviality node (`triviality:sylow` clause (2), citing
`prop:colim-finite`).

## P2 — `finiteGroupCohomologyIso` conjugation, naturally in `U`

The continuous layer transport natural transformation `layerTransportNatTrans`
(`LayerTransportNaturality.lean`) has degree-`U` component
`continuousLayerTransportMap A H U n`, which is *definitionally* the conjugate

`finiteGroupCohomologyIso.hom ≫ layerTransportMap ≫ finiteGroupCohomologyIso.inv`

of the ordinary group-cohomology transport map `layerTransportMap`
(`LayerTransport.lean`).  Here we package this conjugation **naturally in `U`**:

* `uSideOrdinarySystem A H n` — the ordinary-cohomology domain-side system
  `U ↦ Hⁿ(HU/U, A^U)` with the ordinary sub-quotient inflation
  `layerRangeInflMap` as transition maps.
* `hSideOrdinarySystem A H n` — the ordinary-cohomology codomain-side system
  `U ↦ Hⁿ(H/(H∩U), (res A)^{H∩U})`, obtained by reindexing the ordinary
  `finiteLayerSystem (Rep.res H.subtype A) n` along `restrictionIndexFunctor H`.
* `ordinaryLayerTransportNatTrans A H n : uSideOrdinarySystem ⟶ hSideOrdinarySystem`
  — the ordinary transport, with component `layerTransportMap A H U n` and
  naturality `layerRangeInflMap_layerTransportMap_naturality`.
* `uSideBridgeNatIso A H n : uSideLayerSystem ≅ uSideOrdinarySystem` and
  `hSideBridgeNatIso A H hHc n : hSideLayerSystem ≅ hSideOrdinarySystem` — the two
  natural isomorphisms of `(OpenNormalSubgroup G)ᵒᵖ`-indexed systems whose
  components are the layer `finiteGroupCohomologyIso`s (`contLayerIso` on the
  `H`-side), with naturality supplied by `contLayerIso_inflation_intertwine`
  (`hSide`) and the definitional conjugation (`uSide`).
* `layerTransportNatTrans_eq_conj` — the packaged identity

  `layerTransportNatTrans = Φ.hom ≫ ordinaryLayerTransportNatTrans ≫ Ψ.inv`,

  the conjugation of the ordinary transport by the two bridge isos.

## Reuse

* `layerTransportNatTrans`, `continuousLayerTransportMap_naturality`
  (`LayerTransportNaturality.lean`).
* `layerRangeInflMap`, `uSideLayerSystem`, `hSideLayerSystem`, `uSideInflationMap`
  (`LayerTransportSystems.lean`).
* `layerRangeInflMap_layerTransportMap_naturality`
  (`LayerTransportNaturalityOrdinary.lean`).
* `contLayerIso`, `contLayerIso_inflation_intertwine`, `finiteGroupCohomologyIso`
  (`CupColimitCont.lean`, `FiniteGroupCohomology.lean`).
* `finiteLayerSystem` (`FiniteLayers.lean`), `restrictionIndexFunctor`
  (`HSideColimit.lean`).

## P1 — cochain-level identification of the ordinary transport map

* `ContinuousCohomology.layerTransportMap_eq_homologyMap_cochainsMap` — the
  identification
  `layerTransportMap A H U n =
    HomologicalComplex.homologyMap
      (groupCohomology.cochainsMap (layerGroupEquiv H U).toMonoidHom
        (transportCoeff A H U)) n`
  as an equality of `ModuleCat k` morphisms.  Since Mathlib defines
  `groupCohomology.map f φ n` as `HomologicalComplex.homologyMap (cochainsMap f φ) n`
  (`Mathlib/.../GroupCohomology/Functoriality.lean`), the identification is
  definitional; it is packaged as a named lemma so the Route-A colimit
  identification can move ordinary transport maps to the cochain level.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section Conjugation

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Ordinary-cohomology domain-side `U`-indexed system** for the layer transport
map (`triviality:sylow` clause (2)): `U ↦ Hⁿ(HU/U, A^U)` with the ordinary
sub-quotient inflation `layerRangeInflMap` as transition morphisms.  This is the
"before conjugation" version of `uSideLayerSystem`: applying
`finiteGroupCohomologyIso` termwise turns it back into `uSideLayerSystem`. -/
-- blueprint.tex triviality:sylow (2) (ordinary domain-side direct system over `U`)
@[implicit_reducible]
noncomputable def uSideOrdinarySystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := groupCohomology
    (Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
        (U.unop : Subgroup G))) n
  map {U V} f := layerRangeInflMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n
  map_id _ := layerRangeInflMap_refl A H n
  map_comp _ _ := (layerRangeInflMap_comp A H _ _ n).symm

/-- **Ordinary-cohomology codomain-side `U`-indexed system** for the layer
transport map (`triviality:sylow` clause (2)): `U ↦ Hⁿ(H/(H∩U), (res A)^{H∩U})`,
obtained by reindexing the ordinary `H`-side finite-layer inflation system
`finiteLayerSystem (Rep.res H.subtype A) n` over `U ⊴ G` along the cofinal functor
`restrictionIndexFunctor H` (`U ↦ H ∩ U`).  This is the "before conjugation"
version of `hSideLayerSystem` (which uses `finiteLayerSystemCont` instead). -/
-- blueprint.tex triviality:sylow (2) (ordinary codomain-side direct system over `U`)
@[implicit_reducible]
noncomputable def hSideOrdinarySystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k :=
  restrictionIndexFunctor H ⋙ finiteLayerSystem (Rep.res H.subtype A) n

/-- **Ordinary-cohomology layer transport as a morphism of the two ordinary
`U`-systems** (`triviality:sylow` clause (2)): degree-`U` component
`layerTransportMap A H U n`, with naturality the ordinary square
`layerRangeInflMap_layerTransportMap_naturality`. -/
-- blueprint.tex triviality:sylow (2) (ordinary transport as a morphism of the two `U`-systems)
@[implicit_reducible]
noncomputable def ordinaryLayerTransportNatTrans (n : ℕ) :
    uSideOrdinarySystem A H n ⟶ hSideOrdinarySystem A H n where
  app U := layerTransportMap A H U.unop n
  naturality {U V} f :=
    layerRangeInflMap_layerTransportMap_naturality A H
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n

/-- **Domain-side bridge natural isomorphism** `uSideLayerSystem ≅ uSideOrdinarySystem`
(`triviality:sylow` clause (2)), with degree-`U` component the layer
`finiteGroupCohomologyIso` of `A^U` over `HU/U`.  Naturality is the definitional
conjugation identity `uSideInflationMap = fgci.hom ≫ layerRangeInflMap ≫ fgci.inv`. -/
-- blueprint.tex triviality:sylow (2) (domain-side layer identification, natural in `U`)
@[implicit_reducible]
noncomputable def uSideBridgeNatIso (n : ℕ) :
    uSideLayerSystem A H n ≅ uSideOrdinarySystem A H n :=
  NatIso.ofComponents
    (fun U => finiteGroupCohomologyIso
      (Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
          (U.unop : Subgroup G))) n)
    (by
      intro U V f
      have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
      change uSideInflationMap A H h n
            ≫ (finiteGroupCohomologyIso
                (Rep.res ((layerHom H V.unop).range).subtype
                  (Rep.quotientToInvariants A (V.unop : Subgroup G))) n).hom
          = (finiteGroupCohomologyIso
                (Rep.res ((layerHom H U.unop).range).subtype
                  (Rep.quotientToInvariants A (U.unop : Subgroup G))) n).hom
            ≫ layerRangeInflMap A H h n
      rw [uSideInflationMap, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])

/-- **Codomain-side bridge natural isomorphism** `hSideLayerSystem ≅ hSideOrdinarySystem`
(`triviality:sylow` clause (2)), with degree-`U` component the layer
`contLayerIso` (`= finiteGroupCohomologyIso` of `(res A)^{H∩U}` over `H/(H∩U)`).
Naturality is the change-of-group intertwining `contLayerIso_inflation_intertwine`
(the same intertwining used in `continuousLayerTransportMap_naturality`). -/
-- blueprint.tex triviality:sylow (2) (codomain-side layer identification, natural in `U`)
@[implicit_reducible]
noncomputable def hSideBridgeNatIso (hHc : IsClosed (H : Set G)) (n : ℕ) :
    hSideLayerSystem A H hHc n ≅ hSideOrdinarySystem A H n :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  NatIso.ofComponents
    (fun U => contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n)
    (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (contLayerIso_inflation_intertwine (Rep.res H.subtype A) n
        ((restrictionIndexFunctor H).map f) a).symm)

omit [TotallyDisconnectedSpace G] in
/-- The degree-`U` component of `uSideBridgeNatIso` is the layer `finiteGroupCohomologyIso`. -/
theorem uSideBridgeNatIso_hom_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSideBridgeNatIso A H n).hom.app U =
      (finiteGroupCohomologyIso
        (Rep.res ((layerHom H U.unop).range).subtype (Rep.quotientToInvariants A
          (U.unop : Subgroup G))) n).hom :=
  rfl

/-- The degree-`U` component of the inverse of `hSideBridgeNatIso` is the inverse of the
layer `contLayerIso`. -/
theorem hSideBridgeNatIso_inv_app (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    (hSideBridgeNatIso A H hHc n).inv.app U =
      (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n).inv :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The degree-`U` component of `ordinaryLayerTransportNatTrans` is `layerTransportMap`. -/
theorem ordinaryLayerTransportNatTrans_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (ordinaryLayerTransportNatTrans A H n).app U = layerTransportMap A H U.unop n :=
  rfl

/-- **P2 — the continuous layer transport natTrans is the conjugation, natural in
`U`, of the ordinary transport by the two layer `finiteGroupCohomologyIso`s**
(`triviality:sylow` clause (2)).

Concretely `layerTransportNatTrans A H hHc n` equals
`Φ.hom ≫ (ordinary transport natTrans) ≫ Ψ.inv`, where `Φ = uSideBridgeNatIso`
and `Ψ = hSideBridgeNatIso` are the two `(OpenNormalSubgroup G)ᵒᵖ`-indexed natural
isomorphisms assembled from the layer `finiteGroupCohomologyIso`s.  This is the
`natTrans`-level packaging of the definitional identity
`continuousLayerTransportMap = fgci.hom ≫ layerTransportMap ≫ fgci.inv`
(`LayerTransportCont.lean`). -/
-- blueprint.tex triviality:sylow (2) (transport natTrans = conjugated ordinary transport)
theorem layerTransportNatTrans_eq_conj (hHc : IsClosed (H : Set G)) (n : ℕ) :
    layerTransportNatTrans A H hHc n
      = (uSideBridgeNatIso A H n).hom ≫ ordinaryLayerTransportNatTrans A H n
          ≫ (hSideBridgeNatIso A H hHc n).inv := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  apply NatTrans.ext
  funext U
  rw [NatTrans.comp_app, NatTrans.comp_app, layerTransportNatTrans_app, uSideBridgeNatIso_hom_app,
    hSideBridgeNatIso_inv_app, ordinaryLayerTransportNatTrans_app, continuousLayerTransportMap,
    hSideCoeffIso, contLayerIso]
  simp only [Iso.trans_inv, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rfl

end Conjugation

section CochainId

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  (A : Rep k G) (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- **P1** (`blueprint.tex triviality:sylow (2)`): the ordinary layer transport
map is `HomologicalComplex.homologyMap` of the inhomogeneous-cochain morphism
`groupCohomology.cochainsMap` induced by the layer group iso `layerGroupEquiv H U`
and the coefficient morphism `transportCoeff A H U`.

Since Mathlib defines `groupCohomology.map f φ n` as
`HomologicalComplex.homologyMap (cochainsMap f φ) n`, this identification is
definitional; it is packaged as a named lemma so the Route-A colimit
identification can move ordinary transport maps to the cochain complex level. -/
-- blueprint.tex triviality:sylow (2) (cochain-level identification of the term-wise transport map)
theorem layerTransportMap_eq_homologyMap_cochainsMap (n : ℕ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    layerTransportMap A H U n =
      HomologicalComplex.homologyMap
        (groupCohomology.cochainsMap (layerGroupEquiv H U).toMonoidHom
          (transportCoeff A H U)) n :=
  rfl

end CochainId

end ContinuousCohomology
