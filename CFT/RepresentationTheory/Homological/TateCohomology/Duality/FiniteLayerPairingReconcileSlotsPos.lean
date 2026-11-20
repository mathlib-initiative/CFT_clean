/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaPairingGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosApply

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposApply

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualASideReconcile

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingReconcileHomSlotNonpos


/-!
# Coefficient-slot reconciliations for the residual collapse (`i ≥ 2`)

This module supplies the two coefficient-slot factors consumed by the
positive-degree residual `(G ⧸ U) ⧸ N ↔ G ⧸ U` collapse
(`dual-4-3-3-2-4-1-4-1-1`), the positive-degree analogues of the nonpositive-degree
slot reconciliations `cofinalNonposHomSlotReconcile`
(`CFT/Duality/FiniteLayerPairingReconcileHomSlotNonpos.lean`) and
`cofinalNonposASideReconcile`
(`CFT/ClassFormations/NakayamaTateNonposResidualASideReconcile.lean`).

With
* `e := cofinalResidualQuotientEquiv U : Q ≃* Γ` (`Q = (G ⧸ U) ⧸ N`, `Γ = G ⧸ U`,
  `N = U.map (mk' U)`),
* `φB := cofinalResidualLayerCollapseIso A U : (A^U)^N ≅ Rep.res e (A^U)`,
* `φC := cofinalResidualLayerCollapseIso C U : (C^U)^N ≅ Rep.res e (C^U)`,

the group-iso relabel `nakayamaPairing_compatiblePair_groupIso e φB φC i` rewrites
the residual `nakayamaPairing C_Q A_Q i` over `Q` into the `(φA ⊗ φB)`-transport of
`nakayamaPairing C_U A_U i` over `Γ`, postcomposed with the `φC` relabel.  The two
lemmas here identify the group-iso factors on the two slots with the honest
theta-side slot classes.

* **`cofinalPosASideReconcile`** (A slot, `f3`): the `φB`-transport factor carries
  the NT A class `(cofinalPosASideFactorIso A i hi (op U)).hom.hom w` back to `w`.
  Both the NT factor and the transport factor are built from the same Noether-III
  iso `aIso = tateCohomologyIsoOfCompatiblePair
  (QuotientGroup.quotientQuotientEquivQuotient …).symm (infTransCoeffIso A U U) (2-i)`,
  and `aIso.symm = φB`-transport (the whole
  coefficient content, the degree-agnostic `cofinalNonposASide_aIso_symm_eq`
  reused from `NakayamaTateNonposResidualASideReconcile`), so the two factors
  cancel.
* **`cofinalPosHomSlotReconcile`** (Hom slot, `f1`): the `φA`-transport factor
  carries the NT Hom class over `Q` back to the theta Hom class `homReduced` over
  `Γ`.  This is the positive-degree analogue of `cofinalNonposHomSlotReconcile`,
  read off the degree-agnostic iso identity `cofinalNonposHomSlotReconcile_iso`.

`blueprint.tex cf:nakayama-tate-profinite` (case `i ≥ 2`), `eq:finrec-infl-gamma`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open ContinuousCohomology (IsFixedBy)
open ClassFieldTheory ClassFieldTheory

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `tateCP_eqToHom_deg` (degree-cast naturality of the compatible-pair relabel iso)
-- is reused from the shared low-level module
-- `ClassFieldTheory.NakayamaTateNonposResidualASideReconcile` (imported above and
-- opened via `open ClassFieldTheory`); no local copy is kept.

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **A-slot (`f3`) reconciliation, `i ≥ 2`.**  The `φB`-transport factor
`(tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)).inv` (the second-slot factor
that `nakayamaPairing_compatiblePair_groupIso` puts on the residual pairing) carries
the NT-side A class `(cofinalPosASideFactorIso A i hi (op U)).hom.hom w` back to the
theta-side A class `w`.  Here `e = cofinalResidualQuotientEquiv U` and
`φB = cofinalResidualLayerCollapseIso A U`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, A-slot residual reconciliation)
theorem cofinalPosASideReconcile (i : ℤ) (hi : 2 ≤ i) (U : OpenNormalSubgroup G)
    (w : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
        (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso A U).symm (2 - i)).inv.hom
        ((cofinalPosASideFactorIso A i hi (op U)).hom.hom w)
      = w := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- The NT factor is `aIso.symm` for the Noether-III iso `aIso`, and `aIso.symm` is the
  -- `φB`-transport (`cofinalNonposASide_aIso_symm_eq`), so the two factors cancel.
  rw [cofinalPosASideFactorIso, ← cofinalNonposASide_aIso_symm_eq A i U]
  exact Iso.inv_hom_id_apply _ w

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
open scoped Classical in
/-- **Hom-slot (`f1`) reconciliation, `i ≥ 2`.**  The NT-side Hom class fed to the
first slot of the residual `nakayamaPairing` over `Q = (G ⧸ U) ⧸ N` is the
`φA`-transport (the first-slot factor of `nakayamaPairing_compatiblePair_groupIso`)
of the theta-side Hom class `homReduced` over `Γ = G ⧸ U`, where
`φA = (ihomResGen e φB φC).symm`, `e = cofinalResidualQuotientEquiv U`,
`φB = cofinalResidualLayerCollapseIso A U`, `φC = cofinalResidualLayerCollapseIso C U`.

Positive-degree analogue of `cofinalNonposHomSlotReconcile`, read off the same
degree-agnostic iso identity `cofinalNonposHomSlotReconcile_iso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, Hom-slot residual reconciliation)
theorem cofinalPosHomSlotReconcile {C : Rep ℤ G} (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))
      i.toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : NeZero i.toNat := ⟨by omega⟩
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (ihomResGen (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso A U)
          (cofinalResidualLayerCollapseIso C U)).symm i).inv.hom
      (Multiplicative.toAdd
        (cofinalLayerCoeffEquiv
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (Rep.quotientToInvariants A (U : Subgroup G))
          (Rep.quotientToInvariants C (U : Subgroup G))
          (cofinalResidualTrivialAction A U) i
          (cofinalHomSidePosLayerReductionEquiv A i hi (op U) hAU (Multiplicative.ofAdd xU))))
      = ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
          eqToHom (show tateCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
              = tateCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
          (_root_.tateCohomologyFunctor i).map
            (ClassFieldTheory.homFixedRepIso A C U (fun u a => hAU a u u.property)).hom).hom xU :=
                by
  have : NeZero i.toNat := ⟨by omega⟩
  -- The degree-agnostic iso identity `R ≪≫ L = M ≪≫ P` of the nonpositive Hom-slot
  -- reconciliation, evaluated at the reduced class `W` of `xU`; the pos reduction
  -- `cofinalHomSidePosLayerReductionEquiv` is `R` precomposed with the `Ĥⁱ ↔ Hⁱ` prefix.
  have h := congrArg (fun φ => φ.hom.hom
    (((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).symm ≪≫
        eqToIso (show tateCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ((i.toNat : ℤ))
            = tateCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i by
          rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)])).hom.hom xU))
    (cofinalNonposHomSlotReconcile_iso A C i U hAU)
  simp only [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [cofinalLayerCoeffEquiv_eq_mapIso, cofinalHomSidePosLayerReductionEquiv]
  simp only [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
    unop_op]
  simp only [LinearEquiv.coe_addEquiv_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h, Iso.hom_inv_id_apply]
  simp only [Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom]

end TateCohomology
