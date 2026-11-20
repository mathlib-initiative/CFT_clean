/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationHomologyRelabel

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerBridgeTate


/-!
# infTrans factor of the Hₙ transition bridge square

This module packages the `infTransEquiv.symm`/`infTransCoeffIso` factor of the
homology transition bridge square `deflationHomology_transition_bridge_layer`
(`HomologyDeflationTransitionBridge.lean`, task
`profinite-cohom-18-2-4-1-2-2-1-1-3-1-3`) as a reusable instance of the landed
transport lemma
`deflationHomology_compatiblePair_naturality_transport_inv`
(`DeflationHomologyRelabel.lean`).

Unlike the sibling `corLayer` factor
(`HomologyDeflationTransitionBridgeCorLayer.lean`), the infTrans factor lives
*entirely* on the `H`-side quotients `↥H ⧸ (restrictionONS H V)`,
`↥H ⧸ (restrictionONS H U)`, `(↥H⧸W')⧸(quotOfQuot W' V')`; there is no full-group
relabel.  Accordingly the "full-group" pair fed to the transport lemma is the
identity `(MulEquiv.refl _, Iso.refl _)`, and the entire mathematical content of
the factor is carried by the pure Noether third-isomorphism bridging equiv `t`
(`infTransBridgeT`) with coefficient iso `χ` (`infTransBridgeCoeff`), built out of
`QuotientGroup.quotientQuotientEquivQuotient`/`TateCohomology.infTransCoeffIso`.

-- blueprint.tex profinite-cohom:functor-limit (b) — infTrans factor transport
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

section InfTransFactor

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

variable {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

/-- The bridging equiv `t` for the infTrans factor: `↥H ⧸ (restrictionONS H U)`
identified with `(↥H⧸(restrictionONS H V)) ⧸ ((quotOfQuot …).comap (refl))` via
`QuotientGroup.quotientQuotientEquivQuotient.symm` (Noether's third isomorphism) followed by the
inverse of the identity quotient relabel `quotRelabelEquiv (MulEquiv.refl _) U₂`
(which absorbs the `comap (MulEquiv.refl _)` presentation of the layer subgroup).
This is the infTrans analogue of `corLayerBridgeT`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — infTrans bridging equiv `t`
noncomputable def infTransBridgeT :
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    (↥H ⧸ (restrictionONS H U : Subgroup H)) ≃*
      ((↥H ⧸ (restrictionONS H V : Subgroup H)) ⧸
        (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)).comap
          (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom) :=
  haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm.trans
    (quotRelabelEquiv (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H)))
      (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H))).symm

/-- The coefficient iso `χ` for the infTrans factor, built from
`TateCohomology.infTransCoeffIso` transported across the identity full-group relabel
and the bridging equiv `t`.  Its underlying linear map is the identity-on-vectors
inflation-transitivity identification `infTransCoeffLinearEquiv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — infTrans factor coeff iso χ
noncomputable def infTransBridgeCoeff :
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    Rep.res (infTransBridgeT H hVU).toMonoidHom
        (Rep.quotientToInvariants
            (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)))
          ((quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)).comap
            (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom))
      ≅ Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H) :=
  haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  (Rep.resFunctor (infTransBridgeT H hVU).toMonoidHom).mapIso
      (fixedRepCompatIso (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H)))
        (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H))
        (Iso.refl (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))))).symm
    ≪≫ Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k _) (by
        intro g
        refine LinearMap.ext fun x => ?_
        apply Subtype.ext
        induction g using QuotientGroup.induction_on with
        | H hh => rfl))
    ≪≫ TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
        (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
        (restrictionONS_mono H hVU)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace ↥H] in
/-- Carrier lemma for `infTransBridgeCoeff`: it is the identity on underlying `A`-vectors
(`fixedRepCompatIso`, the relabel `Rep.mkIso` and `infTransCoeffIso` all are).  Consumers
should rewrite with this instead of unfolding `infTransBridgeCoeff`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — infTrans coeff iso χ on carriers
@[simp]
theorem infTransBridgeCoeff_hom_apply_coe
    (x : (haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
      haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
      haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
          (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
      Rep.res (infTransBridgeT H hVU).toMonoidHom
        (Rep.quotientToInvariants
            (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)))
          ((quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)).comap
            (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom))).V) :
    (((infTransBridgeCoeff A H hVU).hom.hom.toLinearMap x :
        (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H)).V) : A.V)
      = ((x.val : (Rep.quotientToInvariants (Rep.res H.subtype A)
          (restrictionONS H V : Subgroup H)).V) : A.V) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace ↥H] in
theorem infTransBridgeT_mk
    (hh : ↥H) :
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    infTransBridgeT H hVU (QuotientGroup.mk hh)
      = QuotientGroup.mk (QuotientGroup.mk hh) := by
  have : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  have : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  have : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  rw [infTransBridgeT, MulEquiv.trans_apply]
  have hs : (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
        (QuotientGroup.mk hh)
      = QuotientGroup.mk (QuotientGroup.mk hh) := by
    rw [MulEquiv.symm_apply_eq, QuotientGroup.quotientQuotientEquivQuotient]
    exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
      (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
      (restrictionONS_mono H hVU) hh).symm
  rw [hs, MulEquiv.symm_apply_eq, quotRelabelEquiv_mk]
  rfl

end InfTransFactor

section FactorLemma

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **infTrans factor of the Hₙ transition bridge square.**

Instantiates `deflationHomology_compatiblePair_naturality_transport_inv` for the
`infTransEquiv.symm`/`infTransCoeffIso` factor of
`deflationHomology_transition_bridge_layer`.  The full-group relabel is the
identity `(MulEquiv.refl _, Iso.refl _)`, so the exposed leading factor
`(iso (MulEquiv.refl _) (Iso.refl _)).inv` is (up to
`groupHomologyIsoOfCompatiblePair_refl`) the identity, and all the content is in
the pure Noether-bridge transport `(iso t χ).inv` with `t = infTransBridgeT`,
`χ = infTransBridgeCoeff`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — infTrans factor equation
theorem deflationHomology_transition_bridge_infTrans_factor
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) :
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    haveI : Fintype (↥H ⧸ (restrictionONS H V : Subgroup H)) := Fintype.ofFinite _
    haveI : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
    deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
            (quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
                (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
            (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
                (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
                (restrictionONS_mono H hVU)) n).inv
      = (groupHomologyIsoOfCompatiblePair
            (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H)))
            (Iso.refl
              (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
                (Rep.quotientToInvariants (Rep.res H.subtype A)
                  (restrictionONS H V : Subgroup H)))) n).inv
        ≫ deflationHomology
            (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)))
            ((quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)).comap
              (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom) n
        ≫ (groupHomologyIsoOfCompatiblePair (infTransBridgeT H hVU)
            (infTransBridgeCoeff A H hVU) n).inv := by
  have : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  have : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  have : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  exact (deflationHomology_compatiblePair_naturality_transport_inv
    (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H)))
    (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H))
    (Iso.refl (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))))
    (infTransBridgeT H hVU)
    (infTransBridgeCoeff A H hVU)
    (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
    (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
        (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
        (restrictionONS_mono H hVU))
    (by
      intro q
      induction q using QuotientGroup.induction_on with
      | H hh =>
        rw [infTransBridgeT_mk, quotRelabelEquiv_mk]
        have hs : (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
              (QuotientGroup.mk hh)
            = QuotientGroup.mk (QuotientGroup.mk hh) := by
          rw [MulEquiv.symm_apply_eq, QuotientGroup.quotientQuotientEquivQuotient]
          exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
      (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
      (restrictionONS_mono H hVU) hh).symm
        rw [hs]
        rfl)
    (by rw [infTransBridgeCoeff]; rfl)
    n).symm

end FactorLemma

end ContinuousCohomology
