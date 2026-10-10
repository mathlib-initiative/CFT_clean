/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualASideLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualASideMatch


/-!
# A-slot (`f3`) coefficient reconciliation for the residual collapse (`i ≤ 0`)

Deliverable of `dual-4-3-1-3-1-3-1-3-2-2` (A-slot sibling of the Hom slot
`dual-4-3-1-3-1-3-1-3-2-1`), the easier of the two coefficient-slot
reconciliations of parent `dual-4-3-1-3-1-3-1-3-2`.

For `i ≤ 0`, the residual finite-layer Nakayama–Tate pairing over
`Q = (G/U)/N` (`N = U.map (mk' U)`) feeds its A slot the class
`(cofinalNonposASideFactorIso A i hi U).hom.hom yU` in `Ĥ^{2-i}(Q, (A^U)^N)`,
obtained from `yU ∈ H^{2-i}(G/U, A^U)` by the Noether-III A-side dualization
iso.  The theta-side pairing over `G/U` feeds its A slot the class
`((tateCohomologyIsoGroupCohomology (A^U) (2-i).toNat).inv ≫ eqToHom).hom yU` in
`Ĥ^{2-i}(G/U, A^U)`.  We show the `φB`-transport factor
`φB_inv := (tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)).inv`
(`e := cofinalResidualQuotientEquiv U`, `φB := cofinalResidualLayerCollapseIso A U`)
that `nakayamaPairing_compatiblePair_groupIso` puts on the second slot carries
the NT A class back to the theta A class.

## Route

`cofinalNonposASideFactorIso A i hi U` is *definitionally*
`E1.symm ≪≫ hcast ≪≫ aIso.symm` with
`E1 = tateCohomologyIsoGroupCohomology (A^U) (2-i).toNat`,
`hcast : Ĥ^{(2-i).toNat} ≅ Ĥ^{2-i}` the degree `eqToIso`, and
`aIso = tateCohomologyIsoOfCompatiblePair (infTransEquiv U U (le_refl)).symm
(infTransCoeffIso A U U (le_refl)) (2-i)`.  Hence its `.hom.hom yU` equals
`aIso.inv.hom (theta_A)` (the `E1.symm`/`hcast` factors are exactly the two
factors of `theta_A`).  So the whole identity reduces to the iso equation
`aIso.symm = tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)`, which we get
from the compatible-pair symm identity `tateCP_symm_hom_eq` (flipping the group
direction `(infTransEquiv U U).symm ↦ infTransEquiv U U`) plus
`tateCohomologyIsoOfCompatiblePair_congr_group`: the group isos
`infTransEquiv U U = cofinalResidualQuotientEquiv U` agree
(both `⟦⟦g⟧⟧ ↦ ⟦g⟧`), and the coefficient isos `infTransCoeffIso A U U` and
`cofinalResidualLayerCollapseIso A U` are both identity on underlying `A`-vectors.
-/

@[expose] public section

open CategoryTheory Rep Opposite ContinuousCohomology
open TateCohomology (tateCohomologyIsoGroupCohomology)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A]
  [Module.Free ℤ A] in
/-- **Group-iso identification `(G/U)/N ≃* G/U`.**  The `H = F = U` Noether-III
inflation-transitivity group iso `infTransEquiv U U` and the residual reciprocity
group iso `cofinalResidualQuotientEquiv U` agree: both send the double coset
`⟦⟦g⟧⟧ ↦ ⟦g⟧`. -/
-- blueprint.tex eq:finrec-infl-gamma (residual group iso, N = U/U)
lemma infTransEquiv_self_eq_cofinalResidualQuotientEquiv (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G) (le_refl _)
      = cofinalResidualQuotientEquiv U := by
  let : (U : Subgroup G).Normal := U.isNormal'
  refine MulEquiv.ext fun z => ?_
  induction z using QuotientGroup.induction_on with
  | H w =>
  induction w using QuotientGroup.induction_on with
  | H g =>
  have hL : QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
        (le_refl _) (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g := by
    simp
  rw [hL, cofinalResidualQuotientEquiv_mk]

section DegreeCast

-- `Fintype` out of `[Finite]` for Mathlib's `tateCohomology` in `tateCP_eqToHom_deg` only: the
-- source carried a file-level `attribute [local instance] Fintype.ofFinite`, which the port
-- standard (rule 1) forbids. A named `local instance` is `instanceReducible`, so the statement
-- stays defeq-interchangeable with the `Fintype.ofFinite _` spelling of
-- `tateCohomologyIsoOfCompatiblePair`.
noncomputable local instance instFintypeOfFiniteNTNonposResidualASideReconcile
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Degree-cast naturality of `tateCohomologyIsoOfCompatiblePair`.**  For a
compatible pair `(e, φ)` and a degree equality `h : m = n`, the degree-cast
`eqToHom` commutes with the compatible-pair relabel iso.  Proved by `subst h`
(the two `eqToHom`s become identities).  Single home shared by the nonpositive
residual collapse (`FiniteLayerPairingResidualCollapseNonpos`) and the positive
slot reconciliations (`FiniteLayerPairingReconcileSlotsPos`), both of which import
this module. -/
lemma tateCP_eqToHom_deg {H₁ H₂ : Type} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep ℤ H₁} {B : Rep ℤ H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) {m n : ℤ} (h : m = n)
    (w : ↥(tateCohomology B m)) :
    (eqToHom (show tateCohomology A m = tateCohomology A n by
        rw [h])).hom
        ((TateCohomology.tateCohomologyIsoOfCompatiblePair e φ m).hom.hom w)
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).hom.hom
          ((eqToHom (show tateCohomology B m = tateCohomology B n by
            rw [h])).hom w) := by
  subst h
  simp

end DegreeCast

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **A-slot iso equation (any degree).**  The Noether-III A-side dualization iso
`aIso = tateCohomologyIsoOfCompatiblePair (infTransEquiv U U).symm (infTransCoeffIso A U U) (2-i)`
(the second factor of `cofinalNonposASideFactorIso`, read as an iso) satisfies
`aIso.symm = tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)`, where
`e = cofinalResidualQuotientEquiv U` and `φB = cofinalResidualLayerCollapseIso A U`.
This is the whole coefficient content of the A-slot reconciliation.  The proof
never uses any sign constraint on `i`, so the statement holds in every degree and
is reused by the positive-degree A-slot reconciliation (`i ≥ 2`) as well. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-slot iso equation, any degree)
lemma cofinalNonposASide_aIso_symm_eq (i : ℤ) (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm
        (TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _))
        (2 - i)).symm
      = TateCohomology.tateCohomologyIsoOfCompatiblePair
          (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso A U).symm (2 - i) := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  set e0 := (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
    (le_refl _)).symm with he0
  set φ0 := TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _)
    with hφ0
  -- Flip the group direction: `aIso.symm = CP e0.symm (reverseCoeff e0 φ0) (2-i)`.
  have hsymm :
      TateCohomology.tateCohomologyIsoOfCompatiblePair e0.symm (reverseCoeff e0 φ0) (2 - i)
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair e0 φ0 (2 - i)).symm :=
    Iso.ext (tateCP_symm_hom_eq e0 φ0 (2 - i))
  -- Match group iso and coefficient iso.
  have hcg :
      TateCohomology.tateCohomologyIsoOfCompatiblePair e0.symm (reverseCoeff e0 φ0) (2 - i)
        = TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso A U).symm (2 - i) := by
    refine TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group
      (reverseCoeff e0 φ0) (cofinalResidualLayerCollapseIso A U).symm (2 - i) ?_ ?_
    · rw [he0, MulEquiv.symm_symm]
      exact infTransEquiv_self_eq_cofinalResidualQuotientEquiv U
    · refine DFunLike.ext _ _ fun a => Subtype.ext (Subtype.ext ?_)
      simp only [Representation.IntertwiningMap.toLinearMap_apply]
      rw [reverseCoeff_hom_hom_apply e0 φ0, cofinalResidualLayerCollapseIso_symm_hom_apply_coe,
        ← TateCohomology.infTransCoeffIso_hom_hom_apply_coe (h := le_refl _), ← hφ0,
        Iso.inv_hom_id_apply]
  rw [← hsymm, hcg]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Unfolding API for `cofinalNonposASideFactorIso`.**  On elements, the ModuleCat-level
A-side dualization iso is the comparison `(tateCohomologyIsoGroupCohomology _ _).inv`, then the
degree cast, then the inverse of the inflation-transitivity compatible-pair Tate iso. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side dualization iso, elementwise)
theorem cofinalNonposASideFactorIso_hom_hom_apply (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G)
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
    (cofinalNonposASideFactorIso A i hi U).hom.hom yU
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
            (le_refl _)).symm
          (TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _))
          (2 - i)).inv.hom
        (((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
            (2 - i).toNat).inv ≫
          eqToHom (show tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                (((2 - i).toNat : ℤ))
              = tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom yU) :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **A-slot (`f3`) reconciliation, `i ≤ 0`.**  The `φB`-transport factor
`(tateCohomologyIsoOfCompatiblePair e φB.symm (2-i)).inv` carries the NT-side A
class `(cofinalNonposASideFactorIso A i hi U).hom.hom yU` back to the theta-side A
class `((tateCohomologyIsoGroupCohomology (A^U) (2-i).toNat).inv ≫ eqToHom).hom yU`.
Here `e = cofinalResidualQuotientEquiv U` and `φB = cofinalResidualLayerCollapseIso A U`.
This is the second-slot factor consumed by the residual `nakayamaPairing`
group-iso relabel. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-slot reconciliation);
-- blueprint.tex eq:finrec-infl-gamma (residual layer collapse)
theorem cofinalNonposASideReconcile (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G)
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
        (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso A U).symm (2 - i)).inv.hom
        ((cofinalNonposASideFactorIso A i hi U).hom.hom yU)
      = ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
            (2 - i).toNat).inv ≫
          eqToHom (show tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                (((2 - i).toNat : ℤ))
              = tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom yU := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have := neZero_twoSubToNat hi
  -- Abbreviations.
  set aIso := TateCohomology.tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G) (le_refl _)).symm
    (TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _))
    (2 - i) with haIso
  set φBiso := TateCohomology.tateCohomologyIsoOfCompatiblePair
    (cofinalResidualQuotientEquiv U) (cofinalResidualLayerCollapseIso A U).symm (2 - i)
    with hφBiso
  set theta := ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
        (2 - i).toNat).inv ≫
      eqToHom (show tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
            (((2 - i).toNat : ℤ))
          = tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom yU with htheta
  -- Item 1: the NT A class is `aIso.inv.hom theta` (unfolding API lemma).
  rw [cofinalNonposASideFactorIso_hom_hom_apply, ← haIso, ← htheta]
  -- Item 2-4: `aIso.symm = φBiso`, hence `aIso.inv = φBiso.hom`.
  have hkey : aIso.inv = φBiso.hom := by
    have := cofinalNonposASide_aIso_symm_eq A i U
    rw [haIso, hφBiso, ← this]
    rfl
  rw [hkey]
  -- Collapse `φBiso.inv ∘ φBiso.hom = id`.
  simp

end ClassFieldTheory
