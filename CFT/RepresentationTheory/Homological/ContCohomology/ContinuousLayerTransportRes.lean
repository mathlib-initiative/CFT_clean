/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportRes

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestrictionConjugation


/-!
# Part 7: per-layer compatibility of `layerTransportNatTrans` with the continuous
finite-layer restriction `continuousLayerRes`

This module assembles the finite per-layer compatibility used by the
`continuousRes`↔cocone-leg bridge of the profinite triviality node
(`triviality:sylow` clause (2)): the degree-`W₀` component of the transport
natural transformation `layerTransportNatTrans`, applied to the `fgc⁻¹`-shaped
per-layer class `z = fgc⁻¹ ∘ TateCohomology.res ∘ fgc` of a finite continuous layer
class `y`, agrees with the continuous finite-layer restriction
`continuousLayerRes` of `y`.

The identity in fact holds **before** post-composing with the H-side cocone leg
(the inflation `continuousInf (Rep.res H.subtype A) n (restrictionONS H W₀)`),
so both the element-level statement `layerTransportNatTrans_app_eq_forget_continuousLayerRes`
and its `hSideLeg`-post-composed corollary
`hSideLeg_layerTransportNatTrans_app_eq` are provided.

## Route

Both sides collapse to a single ordinary group-cohomology composite conjugated
by `finiteGroupCohomologyIso` on source and target:

* `layerTransportNatTrans.app W₀ = continuousLayerTransportMap A H W₀ n`
  (`LayerTransportNaturality.lean`), and definitionally
  `continuousLayerTransportMap = fgc_range.hom ≫ layerTransportMap ≫ fgc_HInt.inv`
  (`LayerTransportCont.lean`);
* the `fgc_range` layers cancel against the `fgc_range.inv` inside `z`, leaving
  `fgc_full.hom ≫ TateCohomology.res ≫ layerTransportMap ≫ fgc_HInt.inv`;
* the finite change-of-group square
  `res_layerTransportMap_eq_layerRes` (`LayerTransportRes.lean`) rewrites
  `TateCohomology.res ≫ layerTransportMap = layerRes`;
* the conjugation form `forget_continuousLayerRes_eq_conj`
  (`ContinuousRestrictionConjugation.lean`) recognises
  `fgc_full.hom ≫ layerRes ≫ fgc_HInt.inv = (forgetTopModuleCat k).map
  (continuousLayerRes A H n W₀)`.

## Reuse

`res_layerTransportMap_eq_layerRes` (fact 1),
`forget_continuousLayerRes_eq_conj` (fact 2), `continuousLayerTransportMap`,
`layerTransportNatTrans`, `continuousInf`, `restrictionONS`.

## Reshape

(`tasks/sources/CONTCOHOM_TOPREP.md` §2.) At `port-source` the finite layer
`fixedRepTop A W₀` was definitionally `discreteModel (fixedRep A W₀)`, so `fgc_full` applied to
a class `y` of `(finiteLayerSystemCont A n).obj W₀` directly. On Mathlib's `TopRep` API the layer
is `(relInvariantsFunctor k W₀).obj (discreteModel A)`, so `fgc_full` is replaced by the layer
identification `contLayerIso A W₀ n` (`= fgc_full` after the relabelling iso
`relInvariantsDiscreteModelIso`, `CupColimitCont.lean`), and the H-side cocone leg takes the
discrete model `continuousInf (discreteModel (Rep.res H.subtype A))`.

-- blueprint.tex triviality:sylow (2) (per-layer transport ↔ continuous restriction)
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section LayerTransportRes

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G) (hHc : IsClosed (H : Set G)) (n : ℕ)
  (W₀ : (OpenNormalSubgroup G)ᵒᵖ)

/-- **Per-layer compatibility of the transport natural transformation with the
continuous finite-layer restriction** (`triviality:sylow` clause (2)).

The degree-`W₀` component of `layerTransportNatTrans A H hHc n`, applied to the
`fgc⁻¹`-shaped per-layer class

  `z := fgc_range.inv (TateCohomology.res (fgc_full.hom y))`,

equals the continuous finite-layer restriction of `y`, where
`fgc_full := contLayerIso A W₀ n` (the layer identification; reshaped, see the module doc) and
`fgc_range := finiteGroupCohomologyIso
  (Rep.res (layerHom H W₀).range.subtype (Rep.quotientToInvariants A W₀)) n`.

The `fgc_range` layers cancel; the identity reduces to the finite
transport-vs-restriction square `res_layerTransportMap_eq_layerRes` and the
conjugation form `forget_continuousLayerRes_eq_conj`. -/
-- blueprint.tex triviality:sylow (2) (per-layer transport ↔ continuous restriction)
theorem layerTransportNatTrans_app_eq_forget_continuousLayerRes
    (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj W₀)) :
    haveI : (W₀.unop : Subgroup G).Normal := W₀.unop.isNormal'
    (layerTransportNatTrans A H hHc n).app W₀
        ((finiteGroupCohomologyIso
              (Rep.res ((layerHom H W₀.unop).range).subtype
                (Rep.quotientToInvariants A (W₀.unop : Subgroup G))) n).inv
          ((TateCohomology.res (Rep.quotientToInvariants A (W₀.unop : Subgroup G))
                ((layerHom H W₀.unop).range) n).hom
            ((contLayerIso A W₀ n).hom y)))
      = (forgetTopModuleCat k).map (continuousLayerRes A H n W₀.unop) y := by
  have : (W₀.unop : Subgroup G).Normal := W₀.unop.isNormal'
  have : ((W₀.unop : Subgroup G).subgroupOf H).Normal := W₀.unop.isNormal'.subgroupOf H
  -- The `contLayerIso ≫ TateCohomology.res ≫ fgc_range.inv` prefix, packaged as a map.
  set M := (contLayerIso A W₀ n).hom
      ≫ TateCohomology.res (Rep.quotientToInvariants A (W₀.unop : Subgroup G))
          ((layerHom H W₀.unop).range) n
      ≫ (finiteGroupCohomologyIso
          (Rep.res ((layerHom H W₀.unop).range).subtype
            (Rep.quotientToInvariants A (W₀.unop : Subgroup G))) n).inv with hM
  -- Morphism-level identity: `M ≫ transport = forget.map continuousLayerRes`.
  have hmor : M ≫ (layerTransportNatTrans A H hHc n).app W₀
      = (forgetTopModuleCat k).map (continuousLayerRes A H n W₀.unop) := by
    rw [forget_continuousLayerRes_eq_conj A H n W₀.unop,
      ← res_layerTransportMap_eq_layerRes A H W₀.unop n, layerTransportNatTrans_app,
      continuousLayerTransportMap, hM, contLayerIso, hSideCoeffIso]
    -- cancel `fgc_range.inv ≫ fgc_range.hom = 𝟙`
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  -- Turn the morphism identity into the element identity at `y`.
  have h := congr($hmor y)
  rw [hM] at h
  simp only [ModuleCat.comp_apply] at h
  exact h

/-- The H-side cocone leg `continuousInf (Rep.res H.subtype A) n (restrictionONS H W₀)`
post-composed onto the per-layer compatibility
`layerTransportNatTrans_app_eq_forget_continuousLayerRes`.  This is the exact
`hSideLeg`-level form consumed by the `continuousRes`↔cocone-leg assembly. -/
-- blueprint.tex triviality:sylow (2) (per-layer compatibility, hSide-leg form)
theorem hSideLeg_layerTransportNatTrans_app_eq
    (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj W₀)) :
    haveI : (W₀.unop : Subgroup G).Normal := W₀.unop.isNormal'
    (forgetTopModuleCat k).map
        (continuousInf (discreteModel (Rep.res H.subtype A)) n (restrictionONS H W₀.unop))
        ((layerTransportNatTrans A H hHc n).app W₀
          ((finiteGroupCohomologyIso
                (Rep.res ((layerHom H W₀.unop).range).subtype
                  (Rep.quotientToInvariants A (W₀.unop : Subgroup G))) n).inv
            ((TateCohomology.res (Rep.quotientToInvariants A (W₀.unop : Subgroup G))
                  ((layerHom H W₀.unop).range) n).hom
              ((contLayerIso A W₀ n).hom y))))
      = (forgetTopModuleCat k).map
          (continuousInf (discreteModel (Rep.res H.subtype A)) n (restrictionONS H W₀.unop))
          ((forgetTopModuleCat k).map (continuousLayerRes A H n W₀.unop) y) :=
  congrArg _ (layerTransportNatTrans_app_eq_forget_continuousLayerRes A H hHc n W₀ y)

end LayerTransportRes

end ContinuousCohomology
