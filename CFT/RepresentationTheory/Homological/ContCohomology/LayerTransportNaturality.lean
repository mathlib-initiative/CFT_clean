/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturalityOrdinary

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimitCont


/-!
# Part 7: naturality-in-`U` of the continuous layer transport map

This module STATES the naturality-in-`U` squares for the continuous layer
transport map `continuousLayerTransportMap A H U n`
(`CFT/ProfiniteCohomology/LayerTransportCont.lean`) and assembles them into a
**morphism of the two `U`-indexed direct systems**

* the domain side `uSideLayerSystem A H n` (`U ↦ Hⁿ_cont(HU/U, A^U)`), and
* the codomain side `hSideLayerSystem A H hHc n` (`U ↦ Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`),

both from `CFT/ProfiniteCohomology/LayerTransportSystems.lean`, for the profinite
triviality node (`triviality:sylow` clause (2), citing `prop:colim-finite`).

## Faithfulness — a MORPHISM of direct systems, NOT a term-wise iso

The output is a `NatTrans` between the two `U`-indexed direct SYSTEMS, i.e. a
morphism of functors `(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`.  The two systems
are **not** term-wise isomorphic (their coefficients `A^U ⊊ (res A)^{H∩U}` differ
in general); the transport becomes an isomorphism only after passing to the
colimit over `U` (handled by `triviality-2-3-2-2`).  We do **not** claim a
term-wise iso here.

## Main statements

* `ContinuousCohomology.continuousLayerTransportMap_naturality` — the
  naturality square: for `V ≤ U` (both open normal), the domain-side inflation
  transition followed by the level-`V` transport equals the level-`U` transport
  followed by the codomain-side inflation transition.
* `ContinuousCohomology.layerTransportNatTrans` — the assembled morphism of
  direct systems `uSideLayerSystem A H n ⟶ hSideLayerSystem A H hHc n` built from
  `continuousLayerTransportMap`, with its naturality field discharged by the
  square lemma.

## Reshaped (`tasks/sources/CONTCOHOM_TOPREP.md` §2)

At `port-source` the codomain of `continuousLayerTransportMap A H U n` was definitionally the
degree-`U` object of `hSideLayerSystem`. On the upstream `TopRep` API the H-side layer coefficient
`(relInvariantsFunctor k (H∩U)).obj (discreteModel (res A))` is only isomorphic to the transport's
`discreteModel (Rep.quotientToInvariants (res A) (H∩U))`, so the transport is followed by the
coefficient identification `hSideCoeffIso` (with API lemma
`hSideCoeffIso_hom_comp_contLayerIso_hom`).
-/

@[expose] public section

open CategoryTheory Rep

namespace ContinuousCohomology

universe u

section Naturality

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **H-side coefficient identification** at level `U`: the codomain
`Hⁿ_cont(H/(H∩U), (res A)^{H∩U})` of `continuousLayerTransportMap A H U.unop n`, whose
coefficient is the discrete model of `Rep.quotientToInvariants (res A) (H∩U)`, is identified with
the degree-`U` object of `hSideLayerSystem A H hHc n`, whose coefficient is the finite layer
`(relInvariantsFunctor k (H∩U)).obj (discreteModel (res A))`.  It is the coefficient iso
`relInvariantsDiscreteModelIso` (inverted) passed through continuous cohomology and the
forgetful functor.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at `port-source` the H-side layer coefficient
was `fixedRepTop (res A) (H∩U) = discreteModel (fixedRep (res A) (H∩U))` definitionally, so this
identification was the identity; on the upstream `TopRep` API the two carriers are different
subtypes of `A`, as for `contLayerIso`.) -/
-- blueprint.tex triviality:sylow (2) (codomain of the transport = the `H/(H∩U)`-side layer)
@[implicit_reducible]
noncomputable def hSideCoeffIso (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((U.unop : Subgroup G).subgroupOf H)))) ≅
      (hSideLayerSystem A H hHc n).obj U :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  ((forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
    (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
      (((restrictionIndexFunctor H).obj U).unop : Subgroup H)))).symm

omit [TotallyDisconnectedSpace G] in
/-- The H-side coefficient identification followed by the layer identification `contLayerIso`
of the H-side system is `finiteGroupCohomologyIso` of the transport codomain: the two
coefficient isos cancel. -/
@[reassoc]
theorem hSideCoeffIso_hom_comp_contLayerIso_hom (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    haveI : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
    (hSideCoeffIso A H hHc n U).hom
        ≫ (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n).hom
      = (finiteGroupCohomologyIso
          (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((U.unop : Subgroup G).subgroupOf H)) n).hom := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  rw [hSideCoeffIso, contLayerIso, Iso.symm_hom, Iso.trans_hom, Iso.inv_hom_id_assoc]
  rfl

/-- **Naturality-in-`U` square** for the continuous layer transport map
(`triviality:sylow` clause (2)).

For a morphism `f : U ⟶ V` in `(OpenNormalSubgroup G)ᵒᵖ` (equivalently
`V ≤ U`, both open normal), the transport map at level `U` followed by the
codomain-side (`H/(H∩U)`) inflation transition `hSideLayerSystem.map f` equals the
domain-side (`HU/U`) inflation transition `uSideLayerSystem.map f` followed by the
transport map at level `V`:

`uSide.map f ≫ transport V = transport U ≫ hSide.map f`.

This is the compatibility that makes `continuousLayerTransportMap` a **morphism of
the two `U`-indexed direct systems** (module docstring): it is NOT a term-wise
iso, only a natural transformation of the two systems.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the transport lands in the H-side layer
object through the coefficient identification `hSideCoeffIso`, which was the identity at
`port-source`.) -/
-- blueprint.tex triviality:sylow (2) (naturality-in-`U` square of the transport map)
theorem continuousLayerTransportMap_naturality (hHc : IsClosed (H : Set G)) (n : ℕ)
    {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V) :
    (uSideLayerSystem A H n).map f ≫ continuousLayerTransportMap A H V.unop n
        ≫ (hSideCoeffIso A H hHc n V).hom
      = (continuousLayerTransportMap A H U.unop n ≫ (hSideCoeffIso A H hHc n U).hom)
        ≫ (hSideLayerSystem A H hHc n).map f := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  have hUn : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have hVn : (V.unop : Subgroup G).Normal := V.unop.isNormal'
  have : ((U.unop : Subgroup G).subgroupOf H).Normal := hUn.subgroupOf H
  have : ((V.unop : Subgroup G).subgroupOf H).Normal := hVn.subgroupOf H
  have h : (V.unop : Subgroup G) ≤ (U.unop : Subgroup G) := fun _ hx => (leOfHom f.unop) hx
  -- The H-side change-of-group intertwine `contLayerIso_inflation_intertwine` (for the group
  -- `↥H`, coefficient `Rep.res H.subtype A`, layers `restrictionONS H U/V`), as a morphism
  -- identity: the layer identifications intertwine `hSideLayerSystem.map f` with the
  -- ordinary H-side `inflationMap`.
  have hHmor :
      (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n).hom
        ≫ inflationMap (A := Rep.res H.subtype A) (Subgroup.subgroupOf_mono H h) n
      = (hSideLayerSystem A H hHc n).map f
        ≫ (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj V) n).hom := by
    ext a
    exact contLayerIso_inflation_intertwine (Rep.res H.subtype A) n
      ((restrictionIndexFunctor H).map f) a
  -- Compare after the (iso) layer identification at `V`; the coefficient isos cancel against
  -- `contLayerIso`, leaving the ordinary naturality square of `layerTransportMap`.
  rw [← cancel_mono
      (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj V) n).hom,
    Category.assoc, Category.assoc, Category.assoc, ← hHmor]
  simp only [hSideCoeffIso_hom_comp_contLayerIso_hom_assoc, hSideCoeffIso_hom_comp_contLayerIso_hom,
    Iso.inv_hom_id, Category.comp_id, uSideLayerSystem, uSideInflationMap,
    continuousLayerTransportMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [layerRangeInflMap_layerTransportMap_naturality A H h n]

/-- **Morphism of the two `U`-indexed direct systems** bridged by the continuous
layer transport map (`triviality:sylow` clause (2)).

This is the natural transformation `uSideLayerSystem A H n ⟶ hSideLayerSystem A H
hHc n` whose degree-`U` component is `continuousLayerTransportMap A H U.unop n` (followed by
the H-side coefficient identification `hSideCoeffIso`, the identity at `port-source`),
with naturality discharged by `continuousLayerTransportMap_naturality`.

**A morphism of systems, NOT a term-wise iso** (module docstring): the two systems
have strictly different coefficients in general, so this transformation induces an
isomorphism only after the colimit over `U` (`triviality-2-3-2-2`). -/
-- blueprint.tex triviality:sylow (2) (transport as a morphism of the two `U`-systems)
@[implicit_reducible]
noncomputable def layerTransportNatTrans (hHc : IsClosed (H : Set G)) (n : ℕ) :
    uSideLayerSystem A H n ⟶ hSideLayerSystem A H hHc n where
  app U := continuousLayerTransportMap A H U.unop n ≫ (hSideCoeffIso A H hHc n U).hom
  naturality _ _ f := continuousLayerTransportMap_naturality A H hHc n f

/-- The degree-`U` component of `layerTransportNatTrans`: the continuous layer transport
followed by the H-side coefficient identification. -/
theorem layerTransportNatTrans_app (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (layerTransportNatTrans A H hHc n).app U =
      continuousLayerTransportMap A H U.unop n ≫ (hSideCoeffIso A H hHc n U).hom :=
  rfl

end Naturality

end ContinuousCohomology
