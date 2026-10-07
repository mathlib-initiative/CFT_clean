/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.NakayamaPairingGroupIso
import CFT.Duality.HomRep
import CFT.ClassFormations.CofinalLayerHomTNPos
import CFT.ClassFormations.CofinalLayerHomTNPosApply
import CFT.ClassFormations.CofinalLayerHomTNNonposApply
import CFT.ClassFormations.NakayamaTateNonposResidualASideReconcile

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
  iso `aIso = tateCohomologyIsoOfCompatiblePair (infTransEquiv U U).symm
  (infTransCoeffIso A U U) (2-i)`, and `aIso.symm = φB`-transport (the whole
  coefficient content, the degree-agnostic `cofinalNonposASide_aIso_symm_eq`
  reused from `NakayamaTateNonposResidualASideReconcile`), so the two factors
  cancel.
* **`cofinalPosHomSlotReconcile`** (Hom slot, `f1`): the `φA`-transport factor
  carries the NT Hom class over `Q` back to the theta Hom class `homReduced` over
  `Γ`.  This is the positive-degree analogue of `cofinalNonposHomSlotReconcile`
  and is deferred to child `dual-4-3-3-2-4-1-4-1-1-1`.

`blueprint.tex cf:nakayama-tate-profinite` (case `i ≥ 2`), `eq:finrec-infl-gamma`.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.ProfiniteCohomology (IsFixedBy)
open CFT.FiniteReciprocity CFT.ClassFormations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `tateCP_eqToHom_deg` (degree-cast naturality of the compatible-pair relabel iso)
-- is reused from the shared low-level module
-- `CFT.ClassFormations.NakayamaTateNonposResidualASideReconcile` (imported above and
-- opened via `open CFT.ClassFormations`); no local copy is kept.

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

open scoped Classical in
/-- **A-slot (`f3`) reconciliation, `i ≥ 2`.**  The `φB`-transport factor
`(tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)).inv` (the second-slot factor
that `nakayamaPairing_compatiblePair_groupIso` puts on the residual pairing) carries
the NT-side A class `(cofinalPosASideFactorIso A i hi (op U)).hom.hom w` back to the
theta-side A class `w`.  Here `e = cofinalResidualQuotientEquiv U` and
`φB = cofinalResidualLayerCollapseIso A U`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, A-slot residual reconciliation)
theorem cofinalPosASideReconcile (i : ℤ) (hi : 2 ≤ i) (U : OpenNormalSubgroup G)
    (w : ↥(_root_.tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
        (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso A U).symm (2 - i)).inv.hom
        ((cofinalPosASideFactorIso A i hi (op U)).hom.hom w)
      = w := by
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  set aIso := CFT.Foundations.tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G) (le_refl _)).symm
    (CFT.Foundations.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _))
    (2 - i) with haIso
  set φBiso := CFT.Foundations.tateCohomologyIsoOfCompatiblePair
    (cofinalResidualQuotientEquiv U) (cofinalResidualLayerCollapseIso A U).symm (2 - i)
    with hφBiso
  -- The NT A class is `aIso.inv.hom w` (definitional unfolding of
  -- `cofinalPosASideFactorIso = aIso.symm`).
  have hNT : (cofinalPosASideFactorIso A i hi (op U)).hom.hom w = aIso.inv.hom w := rfl
  rw [hNT]
  -- `aIso.symm = φBiso`, hence `aIso.inv = φBiso.hom`.
  have hkey : aIso.inv = φBiso.hom := by
    -- Reuse the degree-agnostic A-slot iso equation hoisted below both trees.
    have := cofinalNonposASide_aIso_symm_eq A i U
    rw [haIso, hφBiso, ← this]
    rfl
  rw [hkey]
  have hid := ConcreteCategory.congr_hom φBiso.hom_inv_id w
  simpa using hid

open scoped Classical in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Hom-slot (`f1`) reconciliation, `i ≥ 2`.**  The NT-side Hom class fed to the
first slot of the residual `nakayamaPairing` over `Q = (G ⧸ U) ⧸ N` is the
`φA`-transport (the first-slot factor of `nakayamaPairing_compatiblePair_groupIso`)
of the theta-side Hom class `homReduced` over `Γ = G ⧸ U`, where
`φA = (ihomResGen e φB φC).symm`, `e = cofinalResidualQuotientEquiv U`,
`φB = cofinalResidualLayerCollapseIso A U`, `φC = cofinalResidualLayerCollapseIso C U`.

Positive-degree analogue of `cofinalNonposHomSlotReconcile`; deferred to child
`dual-4-3-3-2-4-1-4-1-1-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, Hom-slot residual reconciliation)
theorem cofinalPosHomSlotReconcile {C : Rep ℤ G} (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : NeZero i.toNat := ⟨by omega⟩
    (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (ihomResGen (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso A U)
          (cofinalResidualLayerCollapseIso C U)).symm i).inv.hom
      (Multiplicative.toAdd
        (cofinalLayerCoeffEquiv
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
          (cofinalResidualTrivialAction A U) i
          (cofinalHomSidePosLayerReductionEquiv A i hi (op U) hAU (Multiplicative.ofAdd xU))))
      = ((CFT.Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
          eqToHom (show _root_.tateCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
              = _root_.tateCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
          (_root_.tateCohomologyFunctor i).map
            (CFT.ClassFormations.homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom xU := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  -- The categorical iso identity `R ≪≫ L = M ≪≫ P` underlying the element identity.
  -- This is *degree-agnostic* (never uses the sign of `i`): the identical `key` is
  -- proved in the nonpositive Hom-slot reconciliation `cofinalNonposHomSlotReconcile`
  -- (`CFT/Duality/FiniteLayerPairingReconcileHomSlotNonpos.lean`).
  have key :
      homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i ≪≫
          cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i
        = (_root_.tateCohomologyFunctor i).mapIso
              (homFixedRepIso A C U (fun u a => hAU a u u.2)) ≪≫
            Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i := by
    have hL :
        cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i
          = (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).symm ≪≫
              (_root_.tateCohomologyFunctor i).mapIso
                (homFixedRepIso A C U (fun u a => hAU a u u.2)) ≪≫
              Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
                (ihomResGen (cofinalResidualQuotientEquiv U)
                  (cofinalResidualLayerCollapseIso A U)
                  (cofinalResidualLayerCollapseIso C U)).symm i := by
      rw [homLayerCoeffReductionCohomologyIso, Iso.symm_symm_eq,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_trans,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_trans]
      rw [cofinalLayerCoeffRepIso_eq_reflPair]
      refine Foundations.tateCohomologyIsoOfCompatiblePair_congr_group _ _ i ?he ?hφ
      case he =>
        symm
        have h1 : (cofinalResidualQuotientEquiv U).trans
              (MulEquiv.refl (G ⧸ (U : Subgroup G))) = cofinalResidualQuotientEquiv U :=
          MulEquiv.ext (fun _ => rfl)
        rw [h1]
        show (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).trans
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).symm = MulEquiv.refl _
        exact MulEquiv.self_trans_symm _
      case hφ =>
        letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
        letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
        letI : Module ℤ (↑(Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
              (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
            (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
          (Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
              (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
            (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
        letI : Module ℤ (↑((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
          ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
        refine LinearMap.ext fun x => ?_
        refine LinearMap.ext fun aa => ?_
        refine Subtype.ext ?_
        refine Subtype.ext ?_
        rfl
    rw [hL, Iso.self_symm_id_assoc]
  -- Element derivation.  The pos reduction `cofinalHomSidePosLayerReductionEquiv`
  -- carries the extra prefix `hom1 ≪≫ homcast` (the `Ĥⁱ ↔ Hⁱ` iso and its degree
  -- cast) versus the nonpos `cofinalNonposReductionFactor`; this prefix is common to
  -- both sides and factors through unchanged.  Set `W := (hom1 ≪≫ homcast).hom.hom xU`.
  -- Step 2: `R.hom ≫ L.hom = M.hom ≫ P.hom` from `key`.
  have hkeyhom :
      (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom
          ≫ (cofinalLayerCoeffRepIso
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i).hom
        = ((_root_.tateCohomologyFunctor i).mapIso
              (homFixedRepIso A C U (fun u a => hAU a u u.2))).hom
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i).hom := by
    have := congrArg Iso.hom key
    simpa only [Iso.trans_hom] using this
  -- Step 3: reassemble `L.hom.hom (R.hom.hom W) = P.hom.hom (M.hom.hom W)`.
  have hLR :
      (cofinalLayerCoeffRepIso
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i).hom.hom
          ((homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom.hom
            (((CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).symm ≪≫
                eqToIso (show _root_.tateCohomology
                      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ((i.toNat : ℤ))
                    = _root_.tateCohomology
                      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i by
                  rw [hdeg])).hom.hom xU))
        = (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i).hom.hom
            (((_root_.tateCohomologyFunctor i).mapIso
                (homFixedRepIso A C U (fun u a => hAU a u u.2))).hom.hom
              (((CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).symm ≪≫
                  eqToIso (show _root_.tateCohomology
                        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ((i.toNat : ℤ))
                      = _root_.tateCohomology
                        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i by
                    rw [hdeg])).hom.hom xU)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hkeyhom, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  -- Step 4: the fused identity `main`.  Its LHS is definitionally the NT-side Hom class
  -- fed to `P.inv` (`cofinalLayerCoeffEquiv_eq_mapIso` + unfolding
  -- `cofinalHomSidePosLayerReductionEquiv`, both `rfl`), so `exact main` bridges the
  -- `Multiplicative`/`finiteLayerSystem` packaging by defeq (which `rw` cannot, since
  -- `finiteLayerSystem.obj` does not unfold at `instances` transparency).
  have main :
      (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
          (ihomResGen (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso A U)
            (cofinalResidualLayerCollapseIso C U)).symm i).inv.hom
        ((cofinalLayerCoeffRepIso
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i).hom.hom
          ((homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom.hom
            (((CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).symm ≪≫
                eqToIso (show _root_.tateCohomology
                      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ((i.toNat : ℤ))
                    = _root_.tateCohomology
                      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i by
                  rw [hdeg])).hom.hom xU)))
        = ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
            eqToHom (show _root_.tateCohomology
                  (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
                = _root_.tateCohomology
                  (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
              rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
            (_root_.tateCohomologyFunctor i).map
              (CFT.ClassFormations.homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom xU := by
    rw [hLR]
    -- `P.inv.hom (P.hom.hom (M.hom.hom W)) = M.hom.hom W`, and `M.hom.hom W` is the RHS.
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (ihomResGen (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso A U)
          (cofinalResidualLayerCollapseIso C U)).symm i).hom_inv_id]
    rfl
  exact main

end CFT.Duality
