/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimHomologyU

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportHSideOrdinaryColim

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit


/-!
# Part 7 (P3, term level): the colimit-free homology-system identity

This module is the **colimit-free heart** of the master square
`colimMap_ordinaryLayerTransportNatTrans_eq`
(`LayerTransportColimitHomologyIdentify.lean`).  Instead of comparing the two
colimit apexes, it packages the comparison as an equality of
`(OpenNormalSubgroup G)ᵒᵖ`-indexed **natural transformations** valued in
`ModuleCat k`.  Applying `colimMap` to this identity (child `-2`) then produces
the master square.

## Main definitions

* `uSysHomologyIso A H n : uSideOrdinarySystem A H n ≅
    uSideContCochainSystem A H ⋙ homologyFunctorN n` — the domain-side
  homology-system identification.  It is assembled from
  `(uSideBridgeNatIso A H n).symm` (ordinary ⇒ layer),
  `(uSideCochainBridgeNatIso A H n).symm` (layer ⇒ Hⁿ of the inhomogeneous cochain
  system; the term data behind `uSideLayerColimHomologyIso`), and
  `homologyFunctorN n` whiskered onto `uSideCochainContSystemIso A H n`
  (inhomogeneous ⇒ continuous cochain system).
* `hSysHomologyIso A H hHc n : hSideOrdinarySystem A H n ≅
    hSideContCochainSystem A H ⋙ homologyFunctorN n` — the codomain-side
  identification.  It is assembled from `(hSideBridgeNatIso A H hHc n).symm`
  (ordinary ⇒ continuous-cohomology layer) followed by the cofinally-reindexed
  finite-layer bridge iso `finiteLayerBridgeNatIso (Rep.res H.subtype A) n`
  (continuous-cohomology layer ⇒ Hⁿ of the inhomogeneous finite-layer cochain
  system) and the continuous/discrete finite-layer identification
  `contFiniteLayerCochainSystemIso (Rep.res H.subtype A)` (the term data feeding
  `hSideContCochainColimApexIso`).

## Main statement

* `ordinaryLayerTransportNatTrans_termHomology_eq` — the colimit-free identity

    `ordinaryLayerTransportNatTrans A H n
       = (uSysHomologyIso A H n).hom
         ≫ Functor.whiskerRight (coeffContCochainNatTrans A H) (homologyFunctorN n)
         ≫ (hSysHomologyIso A H hHc n).inv`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology TateCohomology

namespace ContinuousCohomology

universe u

section TermHomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Domain-side homology-system identification natural iso** (`triviality:sylow`
(2), `prop:colim-finite`).  Term-wise, natural-in-`U` version of
`uSideOrdinaryColimHomologyIso` (no colimit): it identifies the ordinary
domain-side system `uSideOrdinarySystem A H n` (`U ↦ Hⁿ(HU/U, A^U)`) with the
degree-`n` homology of the domain-side *continuous* finite-layer cochain system
`uSideContCochainSystem A H`.

It composes:
1. `(uSideBridgeNatIso A H n).symm` (ordinary ⇒ layer, the `finiteGroupCohomologyIso`
   bridge);
2. `(uSideCochainBridgeNatIso A H n).symm` (layer ⇒ `Hⁿ` of the inhomogeneous
   cochain system, the term data feeding `uSideLayerColimHomologyIso`);
3. `homologyFunctorN n` whiskered onto `uSideCochainContSystemIso A H n`
   (inhomogeneous ⇒ continuous cochain system). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
@[implicit_reducible]
noncomputable def uSysHomologyIso (n : ℕ) :
    uSideOrdinarySystem A H n ≅ uSideContCochainSystem A H ⋙ homologyFunctorN (k := k) n :=
  (uSideBridgeNatIso A H n).symm ≪≫ (uSideCochainBridgeNatIso A H n).symm ≪≫
    Functor.isoWhiskerRight (uSideCochainContSystemIso A H n) (homologyFunctorN (k := k) n)

/-- **Codomain-side homology-system identification natural iso** (`triviality:sylow`
(2), `prop:colim-finite`).  Term-wise, natural-in-`U` version of
`hSideOrdinaryColimHomologyIso` (no colimit): it identifies the ordinary
codomain-side system `hSideOrdinarySystem A H n` (`U ↦ Hⁿ(H/(H∩U), (res A)^{H∩U})`)
with the degree-`n` homology of the H-side continuous finite-layer cochain system
`hSideContCochainSystem A H`.

It composes:
1. `(hSideBridgeNatIso A H hHc n).symm` (ordinary ⇒ continuous-cohomology layer,
   the `contLayerIso` bridge);
2. `finiteLayerBridgeNatIso (Rep.res H.subtype A) n` reindexed cofinally along
   `restrictionIndexFunctor H` (continuous-cohomology layer ⇒ `Hⁿ` of the
   inhomogeneous finite-layer cochain system);
3. the reindexed continuous/discrete finite-layer identification
   `contFiniteLayerCochainSystemIso (Rep.res H.subtype A)` (each finite discrete
   layer has `contCochainSubmodule = ⊤`), reversed and whiskered by `homologyFunctorN n`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
@[implicit_reducible]
noncomputable def hSysHomologyIso (hHc : IsClosed (H : Set G)) (n : ℕ) :
    hSideOrdinarySystem A H n ≅ hSideContCochainSystem A H ⋙ homologyFunctorN (k := k) n :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  (hSideBridgeNatIso A H hHc n).symm ≪≫
    Functor.isoWhiskerLeft (restrictionIndexFunctor H)
      (finiteLayerBridgeNatIso (Rep.res H.subtype A) n) ≪≫
    (Functor.isoWhiskerLeft (restrictionIndexFunctor H)
      (Functor.isoWhiskerRight (contFiniteLayerCochainSystemIso (Rep.res H.subtype A))
        (homologyFunctorN (k := k) n))).symm

omit [T2Space G] [TotallyDisconnectedSpace G] in
private lemma uSys_hom_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSysHomologyIso A H n).hom.app U
      = (homologyFunctorN (k := k) n).map ((uSideCochainContSystemIso A H n).hom.app U) := by
  rw [uSysHomologyIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    Iso.symm_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    uSideCochainBridgeNatIso_inv_app, ← uSideBridgeNatIso_hom_app]
  -- The statement itself compares `(uSideOrdinarySystem A H n).obj U = groupCohomology _ n`
  -- with `(homologyFunctorN n).obj _`; they agree only through Mathlib's `groupCohomology`
  -- definition, so the cancellation is closed by `exact` (annotated `upstream`).
  exact Iso.inv_hom_id_app_assoc _ _ _

omit [T2Space G] in
/-- **H-side unfolding of the per-`U` codomain identification** (`triviality:sylow`
(2), `prop:colim-finite`).  Exposes `(hSysHomologyIso).inv.app U` as the explicit
composite of its three component data: the degree-`n` homology of the
continuous/discrete finite-layer relabelling `contFiniteLayerCochainSystemIso`,
the inverse finite-layer `bridgeU` component of `finiteLayerBridgeNatIso`, and
the `contLayerIso` (all at the reindexed layer `H ∩ U`).  Used to state the
remaining core identity in fully explicit component form. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite
theorem hSysHomologyIso_inv_app [CompactSpace ↑H] (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (hSysHomologyIso A H hHc n).inv.app U
      = (homologyFunctorN (k := k) n).map
          ((contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
            ((restrictionIndexFunctor H).obj U))
        ≫ (finiteLayerBridgeNatIso (Rep.res H.subtype A) n).inv.app
            ((restrictionIndexFunctor H).obj U)
        ≫ (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n).hom := by
  simp only [hSysHomologyIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    hSideBridgeNatIso, NatIso.ofComponents_hom_app, Category.assoc]

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- **Cochain-complex-level core identity** (`triviality:sylow` (2),
`prop:colim-finite`).  The genuine remaining mathematical content of
`layerTransportMap_eq_conj_homologyMap_core`, after all the
`finiteGroupCohomologyIso`/`bridgeU` packaging has been discharged: the
inhomogeneous-cochain morphism `groupCohomology.cochainsMap (layerGroupEquiv H U)
(transportCoeff A H U)` underlying the term-wise transport map equals the cochain
composite of the domain-side relabelling `uSideCochainContSystemIso.hom.app U`,
the coefficient cochain map `contCochainComplexPost (transportCoeff A H U)`, and
the continuous/discrete finite-layer relabelling
`contFiniteLayerCochainSystemIso.hom.app (H∩U)`.  Provable degreewise
(`HomologicalComplex.hom_ext`, `ModuleCat.hom_ext`, `LinearMap.ext`), mirroring
the degreewise cochain computations in
`uSideContCochainMap_transportCoeff_naturality`.  Deferred to a proof child. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite
theorem layerTransport_core_cochain_identity (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : (U.unop : Subgroup G).Normal := U.unop.isNormal'
    haveI : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
    groupCohomology.cochainsMap (layerGroupEquiv H U.unop).toMonoidHom
        (transportCoeff A H U.unop)
      = (uSideCochainContSystemIso A H n).hom.app U
        ≫ contCochainComplexPost (transportCoeff A H U.unop)
        ≫ (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
            ((restrictionIndexFunctor H).obj U) := by
  -- Length (~55 lines): necessary as written — the two iso unfoldings (`hinv`, `hR`) and the
  -- degreewise cochain computation are each irreducible steps, now all by API rewrites
  -- (`asIso_hom`, `cochainsMap_f_hom`, `contCochainInclusion_f_apply`,
  -- `contCochainComplexPost_f_hom_apply`).  The degreewise rewrite chain could become a
  -- `cochainsMapOfCompatiblePair_f_hom_apply` lemma in `TateCohomology.CohomologyGroupIso`
  -- once a second consumer needs it.  Strategy is direct (cancel the iso on the left, compare
  -- degreewise), not circular.
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
  -- Work with the inverse of the domain-side relabelling iso, whose components
  -- are the *forward* cochain maps `contCochainInclusion` (subtype) and
  -- `cochainsMapOfCompatiblePair (layerGroupEquiv) (Iso.refl)` (relabel by
  -- `layerGroupEquiv.symm`), both of which have explicit degreewise formulas.
  have hinv : (uSideCochainContSystemIso A H n).inv.app U
      = contCochainInclusion (uSideContRep A H U.unop)
        ≫ cochainsMapOfCompatiblePair (layerGroupEquiv H U.unop)
            (Iso.refl (uSideContRep A H U.unop)) := by
    have hc : (cochainsIsoOfCompatiblePair (layerGroupEquiv H U.unop)
        (Iso.refl (uSideContRep A H U.unop))).hom
        = cochainsMapOfCompatiblePair (layerGroupEquiv H U.unop)
            (Iso.refl (uSideContRep A H U.unop)) := by
      rw [cochainsIsoOfCompatiblePair, asIso_hom]
    simp only [uSideCochainContSystemIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      uSideContCochainSystemInhomogIso, uSideInhomogRelabelIso, NatIso.ofComponents_hom_app,
      uSideContCochainInclusionAppIso, asIso_hom, hc]
  -- Reformulated core identity: multiply the goal on the left by
  -- `(uSideCochainContSystemIso).inv.app U`.
  have key : (uSideCochainContSystemIso A H n).inv.app U
        ≫ groupCohomology.cochainsMap (layerGroupEquiv H U.unop).toMonoidHom
            (transportCoeff A H U.unop)
      = contCochainComplexPost (transportCoeff A H U.unop)
        ≫ (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
            ((restrictionIndexFunctor H).obj U) := by
    rw [hinv]
    have hR : (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
          ((restrictionIndexFunctor H).obj U)
        = contCochainInclusion
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((U.unop : Subgroup G).subgroupOf H)) := rfl
    rw [hR]
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    -- Both composites are the layer-group relabelling of `x` pushed through `transportCoeff`;
    -- the domain-side factor relabels by `layerGroupEquiv.symm` then `layerGroupEquiv`.
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, contCochainInclusion_f_apply,
      contCochainInclusion_f_apply, contCochainComplexPost_f_hom_apply,
      cochainsMapOfCompatiblePair, groupCohomology.cochainsMap_f_hom,
      groupCohomology.cochainsMap_f_hom]
    simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply]
    rw [LinearMap.funLeft_apply, LinearMap.compLeft_apply, Function.comp_apply,
      LinearMap.funLeft_apply, compatResSymmHom_hom_toLinearMap, Iso.refl_inv]
    have hg : ⇑(layerGroupEquiv H U.unop).symm.toMonoidHom
        ∘ ⇑(layerGroupEquiv H U.unop).toMonoidHom ∘ g = g := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [hg, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_apply,
      Representation.IntertwiningMap.toLinearMap_apply]
  -- Cancel the iso on the left to recover the stated (hom-app) identity.
  exact (Iso.inv_comp_eq ((uSideCochainContSystemIso A H n).app U)).mp key

/-- **Cochain/bridge-level core of the per-`U` homology-system identity**
(`triviality:sylow` (2), `prop:colim-finite`).  With the domain-side
`finiteGroupCohomologyIso` conjugation already cancelled (see
`uSys_hom_app`), the per-`U` identity reduces to this equation, in which the
domain-side factor is the bare degree-`n` homology of the inhomogeneous ⇒
continuous cochain relabelling `uSideCochainContSystemIso.hom.app U`, the middle
factor is the degree-`n` homology of the coefficient cochain map
`contCochainComplexPost (transportCoeff A H U)`, and the codomain-side factor is
the still-packaged `(hSysHomologyIso).inv.app U` (whose components are the
continuous/discrete finite-layer identification, the `bridgeU` finite-layer
bridge, and the `contLayerIso`).  This is the genuine remaining mathematical
content: a colimit-free, `finiteGroupCohomologyIso`-conjugation-free identity of
the term-wise transport map with the conjugated homology of the coefficient
cochain map.  Deferred to the proof child. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite
theorem layerTransportMap_eq_conj_homologyMap_core (hHc : IsClosed (H : Set G))
    (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    layerTransportMap A H U.unop n
      = (homologyFunctorN (k := k) n).map ((uSideCochainContSystemIso A H n).hom.app U)
        ≫ (homologyFunctorN (k := k) n).map
            (contCochainComplexPost (transportCoeff A H U.unop))
        ≫ (hSysHomologyIso A H hHc n).inv.app U := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
  -- Unfold the codomain-side iso into its three explicit component data, then
  -- cancel the two bridge factors, leaving only the finite-layer relabelling:
  -- `contLayerIso` coincides with the homology-level `bridgeU`
  -- (`contLayerIso_eq_bridgeU`), and the `finiteLayerBridgeNatIso` component is
  -- that same `bridgeU`, so `bridgeU.inv ≫ bridgeU.hom = 𝟙`.
  have hcancel :
      (finiteLayerBridgeNatIso (Rep.res H.subtype A) n).inv.app
          ((restrictionIndexFunctor H).obj U)
        ≫ (contLayerIso (Rep.res H.subtype A) ((restrictionIndexFunctor H).obj U) n).hom
      = 𝟙 _ := by
    rw [contLayerIso_eq_bridgeU]
    exact Iso.inv_hom_id _
  have hcod : (hSysHomologyIso A H hHc n).inv.app U
      = (homologyFunctorN (k := k) n).map
          ((contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
            ((restrictionIndexFunctor H).obj U)) := by
    rw [hSysHomologyIso_inv_app A H hHc n U]
    rw [hcancel]
    -- `hSideOrdinarySystem.obj U = groupCohomology _ n` against `(homologyFunctorN n).obj _`:
    -- the two objects agree only through Mathlib's `groupCohomology` definition, so
    -- `rw [Category.comp_id]` cannot match; `exact` closes it (annotated `upstream`).
    exact Category.comp_id _
  rw [hcod]
  -- Reduce the term-wise map to `Hⁿ` of the underlying cochain-complex identity
  -- (P1 + the core cochain identity), then split it into the three factors.
  -- The composite is written explicitly so elaboration bridges the defeq object
  -- mismatches between `uSideContCochainSystem.obj U` and `contCochainComplex ...`.
  have hLHS : layerTransportMap A H U.unop n
      = (homologyFunctorN (k := k) n).map
          ((uSideCochainContSystemIso A H n).hom.app U
            ≫ contCochainComplexPost (transportCoeff A H U.unop)
            ≫ (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
                ((restrictionIndexFunctor H).obj U)) := by
    rw [layerTransportMap_eq_homologyMap_cochainsMap A H U.unop n,
      layerTransport_core_cochain_identity A H n U]
    rfl
  -- (After the Mathlib bump the two `Functor.map_comp` rewrites close the goal via `rw`'s
  -- trailing auto-`rfl`; the former explicit `rfl` is now redundant and has been removed.)
  rw [hLHS, Functor.map_comp, Functor.map_comp]

/-- **Per-`U` (term-wise) form of the homology-system identity** (`triviality:sylow`
(2), `prop:colim-finite`).  For each open normal `U`, `layerTransportMap A H U n`
equals the conjugate of the degree-`n` homology of the `U`-component coefficient
cochain map `contCochainComplexPost (transportCoeff A H U)` by the `U`-components
of the two homology-system identification isos.  Colimit-free, naturality-free
heart of `ordinaryLayerTransportNatTrans_termHomology_eq`; its proof is P1
(`layerTransportMap_eq_homologyMap_cochainsMap`) plus the term-level cochain
identifications feeding `uSysHomologyIso`/`hSysHomologyIso`, deferred to the
proof child. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite
theorem ordinaryLayerTransportNatTrans_termHomology_eq_app (hHc : IsClosed (H : Set G))
    (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (ordinaryLayerTransportNatTrans A H n).app U
      = ((uSysHomologyIso A H n).hom
        ≫ Functor.whiskerRight (coeffContCochainNatTrans A H) (homologyFunctorN (k := k) n)
        ≫ (hSysHomologyIso A H hHc n).inv).app U := by
  change layerTransportMap A H U.unop n = _
  simp only [NatTrans.comp_app, uSys_hom_app, Functor.whiskerRight_app]
  rw [show (coeffContCochainNatTrans A H).app U
        = contCochainComplexPost (transportCoeff A H U.unop) from rfl]
  exact layerTransportMap_eq_conj_homologyMap_core A H hHc n U

/-- **Colimit-free term-level homology-system identity** (`triviality:sylow` (2),
`prop:colim-finite`).  The ordinary layer-transport natural transformation is the
degree-`n` homology of the coefficient continuous-cochain natural transformation,
conjugated by the two homology-system identification isos:

  `ordinaryLayerTransportNatTrans A H n
     = (uSysHomologyIso A H n).hom
       ≫ Functor.whiskerRight (coeffContCochainNatTrans A H) (homologyFunctorN n)
       ≫ (hSysHomologyIso A H hHc n).inv`.

The per-`U` content is P1 (`layerTransportMap_eq_homologyMap_cochainsMap`:
`layerTransportMap A H U n = Hⁿ(groupCohomology.cochainsMap (layerGroupEquiv H U)
(transportCoeff A H U))`) combined with the term-level cochain identifications
used to build the two comparison isos, matching the `U`-component
`contCochainComplexPost (transportCoeff A H U)` of `coeffContCochainNatTrans A H`.
Applying `colimMap` to this identity produces the master square
`colimMap_ordinaryLayerTransportNatTrans_eq` (child `-2`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite
theorem ordinaryLayerTransportNatTrans_termHomology_eq (hHc : IsClosed (H : Set G))
    (n : ℕ) :
    ordinaryLayerTransportNatTrans A H n
      = (uSysHomologyIso A H n).hom
        ≫ Functor.whiskerRight (coeffContCochainNatTrans A H) (homologyFunctorN (k := k) n)
        ≫ (hSysHomologyIso A H hHc n).inv := by
  apply NatTrans.ext
  funext U
  exact ordinaryLayerTransportNatTrans_termHomology_eq_app A H hHc n U

end TermHomology

end ContinuousCohomology
