/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.DeflationHomologyRelabel
import CFT.ProfiniteCohomology.LayerBridgeTate
import CFT.ProfiniteCohomology.TateRestrictionLimit

/-!
# corLayer/layerBridge factor of the Hₙ transition bridge square

This module packages the `corLayerEquiv`/`layerBridgeEquiv.symm` factor of the
homology transition bridge square `deflationHomology_transition_bridge_layer`
(`HomologyDeflationTransitionBridge.lean`, task
`profinite-cohom-18-2-4-1-2-2-1-1-3-1-3`) as a reusable instance of the landed
transport lemma
`deflationHomology_compatiblePair_naturality_transport_inv`
(`DeflationHomologyRelabel.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — corLayer/layerBridge factor transport
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

section CorLayerFactor

variable {G : Type u} [Group G]
  (H : Subgroup G) {V U : Subgroup G} [V.Normal] [U.Normal]

/-- The subgroup equality `(U.subgroupOf H).map (mk' (V.subgroupOf H))
= ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).comap (corLayerEquiv H V)`,
the `comap`-form of `corLayerEquiv_map_layer`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — comap form of corLayerEquiv_map_layer
theorem corLayerEquiv_comap_layer (hVU : V ≤ U) :
    (U.subgroupOf H).map (QuotientGroup.mk' (V.subgroupOf H))
      = ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).comap
          (corLayerEquiv H V).toMonoidHom := by
  rw [← corLayerEquiv_map_layer H V U hVU]
  exact (Subgroup.comap_map_eq_self_of_injective (corLayerEquiv H V).injective _).symm

/-- The bridging equiv `t` out of which `layerBridgeEquiv` is defined: Noether's
third isomorphism `quotientQuotientEquivQuotient` (backwards) composed with the
`quotientMulEquivOfEq` for `corLayerEquiv_comap_layer`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — layer-bridge transport equiv
noncomputable def corLayerBridgeT (hVU : V ≤ U) :
    (↥H ⧸ (U.subgroupOf H)) ≃*
      ((↥H ⧸ (V.subgroupOf H)) ⧸
        ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).comap
          (corLayerEquiv H V).toMonoidHom) :=
  (QuotientGroup.quotientQuotientEquivQuotient (V.subgroupOf H) (U.subgroupOf H)
      (Subgroup.subgroupOf_mono H hVU)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (corLayerEquiv_comap_layer H hVU))

-- BUMP: A.1 — `QuotientGroup.map_mk` on the `subgroupOf`/`MonoidHom.id` coercions is a `default`-only defeq; Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
theorem corLayerBridgeT_mk (hVU : V ≤ U) (h : H) :
    corLayerBridgeT H hVU (QuotientGroup.mk h)
      = QuotientGroup.mk (QuotientGroup.mk h) := by
  rw [corLayerBridgeT, MulEquiv.trans_apply]
  have hs : (QuotientGroup.quotientQuotientEquivQuotient (V.subgroupOf H) (U.subgroupOf H)
        (Subgroup.subgroupOf_mono H hVU)).symm (QuotientGroup.mk h)
      = QuotientGroup.mk (QuotientGroup.mk h) :=
    QuotientGroup.quotientQuotientEquivQuotient_symm_mk _ _ _ h
  rw [hs, QuotientGroup.quotientMulEquivOfEq_mk]

/-- Compatibility of `layerBridgeEquiv.symm` with the bridging equiv. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — bridging-equiv factorisation
theorem layerBridgeEquiv_symm_eq_bridge (hVU : V ≤ U)
    (q : ↥H ⧸ (U.subgroupOf H)) :
    (layerBridgeEquiv H V U hVU).symm q
      = quotRelabelEquiv (corLayerEquiv H V)
          ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))
          (corLayerBridgeT H hVU q) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [layerBridgeEquiv_symm_mk, corLayerBridgeT_mk, quotRelabelEquiv_mk]

variable {k : Type u} [CommRing k]

/-- The coefficient iso `χ` for the corLayer/layerBridge factor: identifies the
transported coefficient `fixedRep (A^V|_{restrictionQuotientMap}) (U₂.comap e)`,
pulled back along the bridging equiv `t`, with the relabelled doubly-layered
coefficient `doublyLayeredCoeffRelabel`.  Built from the canonical
`fixedRepCompatIso` for the pair `(corLayerEquiv H V, tateLayerRelabelIso A H)`
(carrier identity, since `tateLayerRelabelIso` is the identity coercion) and the
group-relabel identification `layerBridgeEquiv_symm_eq_bridge`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — corLayer/layerBridge coeff iso χ
noncomputable def corLayerBridgeCoeff (A : Rep k G) (hVU : V ≤ U) :
    Rep.res (corLayerBridgeT H hVU).toMonoidHom
        (fixedRep (Rep.res (restrictionQuotientMap H V) (fixedRep A V))
          (((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).comap
            (corLayerEquiv H V).toMonoidHom))
      ≅ doublyLayeredCoeffRelabel A H hVU :=
  (Rep.resFunctor (corLayerBridgeT H hVU).toMonoidHom).mapIso
      (fixedRepCompatIso (corLayerEquiv H V)
        ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)) (tateLayerRelabelIso A H)).symm
    ≪≫ Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k _) (by
        intro g
        refine LinearMap.ext fun x => ?_
        apply Subtype.ext
        induction g using QuotientGroup.induction_on with
        | H h => rfl))

end CorLayerFactor

section FactorLemma

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- **corLayer/layerBridge factor of the Hₙ transition bridge square.**

This is the `_gen_inv`-shaped factor equation obtained by instantiating
`deflationHomology_compatiblePair_naturality_transport_inv` for the
`corLayerEquiv`/`layerBridgeEquiv.symm` factor of
`deflationHomology_transition_bridge_layer`.  It rewrites the LHS factor
`deflationHomology B U₂ n ≫ (iso layerBridge.symm, refl).inv` of the transition
bridge square, exposing the leading `(iso corLayerEquiv, tateLayerRelabelIso).inv`
(so it can cancel against the sibling factor on the other side) and leaving the
pure quotient-relabel transport `(iso t χ).inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — corLayer/layerBridge factor equation
theorem deflationHomology_transition_bridge_corLayer_factor
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    haveI : Fintype (↥H ⧸ ((V : Subgroup G).subgroupOf H)) := Fintype.ofFinite _
    haveI : ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G))).Normal := inferInstance
    deflationHomology
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (fixedRep A (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (Iso.refl (doublyLayeredCoeffRelabel A H hVU)) n).inv
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) n).inv
        ≫ deflationHomology
            (Rep.res (restrictionQuotientMap H (V : Subgroup G)) (fixedRep A (V : Subgroup G)))
            (((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))).comap
              (corLayerEquiv H (V : Subgroup G)).toMonoidHom) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerBridgeT H hVU)
            (corLayerBridgeCoeff H A hVU) n).inv := by
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
  haveI : Fintype (↥H ⧸ ((V : Subgroup G).subgroupOf H)) := Fintype.ofFinite _
  exact (deflationHomology_compatiblePair_naturality_transport_inv
    (corLayerEquiv H (V : Subgroup G))
    ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
      (corLayerSubgroup H (V : Subgroup G)))
    (tateLayerRelabelIso A H)
    (corLayerBridgeT H hVU)
    (corLayerBridgeCoeff H A hVU)
    (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
    (Iso.refl (doublyLayeredCoeffRelabel A H hVU))
    (layerBridgeEquiv_symm_eq_bridge H hVU)
    (by rfl)
    n).symm

end FactorLemma

end CFT.ProfiniteCohomology
