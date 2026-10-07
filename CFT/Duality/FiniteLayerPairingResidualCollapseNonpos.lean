/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerPairingReconcileHomSlotNonpos
import CFT.ClassFormations.NakayamaTateNonposResidualASideReconcile
import CFT.FiniteReciprocity.InvTopGroupIsoZmodQZ

/-!
# Residual `(G ⧸ U) ⧸ N ↔ G ⧸ U` collapse for `invTop ∘ nakayamaPairing` (`i ≤ 0`)

This module supplies the **collapse identity** (`dual-4-3-1-3-1-3-1-3`) that
reconciles the NT-side `ℚ/ℤ`-valued invariant `zmodQZ ∘ invTop ∘ nakayamaPairing`
computed over the *residual* quotient `Q = (G ⧸ U) ⧸ N` (with
`N = U.map (mk' U)`, which acts trivially) with the theta-side invariant computed
over `G ⧸ U`.

`N` is trivial, so the two finite groups are canonically identified by the
residual quotient equivalence `e := cofinalResidualQuotientEquiv U : Q ≃* G ⧸ U`,
and the residual coefficient modules `(A^U)^N`, `(C^U)^N` collapse back to
`A^U`, `C^U` by the Noether-III relabels `cofinalResidualLayerCollapseIso`.

## Assembly

The proof threads three landed inputs:

* the **group-iso relabel** of the finite Nakayama–Tate cup pairing
  `nakayamaPairing_compatiblePair_groupIso` (`CFT/FiniteReciprocity/…`), which
  rewrites `nakayamaPairing` over `Q` into the `(φA ⊗ φB)`-transport of
  `nakayamaPairing` over `G ⧸ U`, postcomposed with the `φC`-relabel;
* the two **coefficient-slot reconciliations** `cofinalNonposHomSlotReconcile`
  (Hom slot, `f1`) and `cofinalNonposASideReconcile` (A slot, `f3`), which show
  the `φA`/`φB` factors carry the residual slot classes back to the honest theta
  slot classes;
* the **`ℚ/ℤ`-valued invariant backbone** `zmodQZ_invTop_naturality_groupIso`
  (`CFT/FiniteReciprocity/…`), applied with the canonical cocycle transport
  `cofinalResidualCocycleLayer_eq_transport` (which is `rfl`).

`blueprint.tex cf:nakayama-tate-profinite`, `tn:cup-delta-gamma`,
`eq:finrec-infl-gamma`.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology
open CFT.ClassFormations
open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `tateCP_eqToHom_deg` (degree-cast naturality of the compatible-pair relabel iso)
-- is hoisted into the shared low-level module
-- `CFT.ClassFormations.NakayamaTateNonposResidualASideReconcile` (imported above and
-- opened via `open CFT.ClassFormations`), so both this nonpositive collapse and the
-- positive slot reconciliations consume the single copy.

open scoped Classical in
/-- **Residual `(G ⧸ U) ⧸ N ↔ G ⧸ U` collapse for `invTop ∘ nakayamaPairing`
(`i ≤ 0`).**  The NT-side `ℚ/ℤ` invariant over the residual quotient
`Q = (G ⧸ U) ⧸ N` agrees with the theta-side invariant over `G ⧸ U`.  This is
the collapse identity `dual-4-3-1-3-1-3-1-3` consumed by the finite-layer
pairing reconciliation `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`. -/
-- blueprint.tex cf:nakayama-tate-profinite (residual (G/U)/N ↔ G/U collapse, i ≤ 0)
-- blueprint.tex tn:cup-delta-gamma (invTop group-iso invariance); eq:finrec-infl-gamma
theorem cofinalResidualInvTopNakayamaCollapse
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (z : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := module_finite_fixedRep _ _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      module_finite_fixedRep _ _
    -- ℤ-freeness of `(A^U)^K` (f.g. + torsion-free over the PID `ℤ`), torsion-freeness inherited from
    -- `A` through the two invariants submodules; all over `hV2` (the default since Mathlib #44219).
    haveI hTFA : Module.IsTorsionFree ℤ ↑A := inferInstance
    haveI hTF1 : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    haveI hTF2 : Module.IsTorsionFree ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      ⟨fun r hr x y h => Subtype.ext (hTF1.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Module.free_of_finite_type_torsion_free'
    zmodQZ (G := (G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
        (invTop (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
          (isClassModule_fixedRep
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants C (U : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)))
          (cofinalResidualCocycleLayer_isFundamental fm U)
          ((eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
              _root_.tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
              by norm_num)).hom
            ((nakayamaPairing (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
              (Multiplicative.toAdd
                  (cofinalLayerCoeffEquiv
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
                    (cofinalResidualTrivialAction A U) i
                    (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z)))
                ⊗ₜ[ℤ]
                Multiplicative.toAdd
                  (Multiplicative.ofAdd
                    ((cofinalNonposASideFactorIso A i hi U).hom.hom yU))))))
      = zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fm U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
            (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)
            ((eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (i + (2 - i))
                  = _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega)).hom
              ((nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
                  (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
                (((_root_.tateCohomologyFunctor i).map
                      (homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom z
                  ⊗ₜ[ℤ]
                  ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                        (2 - i).toNat).inv ≫
                      eqToHom (show _root_.tateCohomology
                            (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                          = _root_.tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                            (2 - i) by
                        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
                    yU)))) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
  haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    module_finite_fixedRep A (U : Subgroup G)
  haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    module_finite_fixedRep _ _
  -- ℤ-freeness of `(A^U)^K`: f.g. + torsion-free over the PID `ℤ`, torsion-freeness inherited from `A`
  -- through the two invariants submodules; all over `hV2` (the default since Mathlib #44219).
  haveI hTFA : Module.IsTorsionFree ℤ ↑A := inferInstance
  haveI hTF1 : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  haveI : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  haveI hTF2 : Module.IsTorsionFree ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    ⟨fun r hr x y h => Subtype.ext (hTF1.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Module.free_of_finite_type_torsion_free'
  -- The theta-side `invTop`-argument `x`.
  set x := (eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
              (i + (2 - i))
            = _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
          congr 1; omega)).hom
        ((nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
            (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
          (((_root_.tateCohomologyFunctor i).map
                (homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom z
            ⊗ₜ[ℤ]
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                  (2 - i).toNat).inv ≫
                eqToHom (show _root_.tateCohomology
                      (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                    = _root_.tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                      (2 - i) by
                  rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
              yU)) with hx
  -- STEP 1.  Rewrite the NT `invTop`-argument into the backbone shape
  -- `(tateCohomologyIsoOfCompatiblePair e φC.symm 2).hom.hom x`.
  have harg :
      (eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
            _root_.tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
            by norm_num)).hom
          ((nakayamaPairing (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
            (Multiplicative.toAdd
                (cofinalLayerCoeffEquiv
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                  (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
                  (cofinalResidualTrivialAction A U) i
                  (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z)))
              ⊗ₜ[ℤ]
              Multiplicative.toAdd
                (Multiplicative.ofAdd
                  ((cofinalNonposASideFactorIso A i hi U).hom.hom yU))))
        = (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom x := by
    rw [nakayamaPairing_compatiblePair_groupIso (cofinalResidualQuotientEquiv U)
      (cofinalResidualLayerCollapseIso A U) (cofinalResidualLayerCollapseIso C U) i]
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      toAdd_ofAdd]
    erw [cofinalNonposHomSlotReconcile A i hi U hAU z,
      cofinalNonposASideReconcile A i hi U yU]
    rw [hx]
    exact tateCP_eqToHom_deg (cofinalResidualQuotientEquiv U)
      (cofinalResidualLayerCollapseIso C U).symm (by omega) _
  rw [harg]
  -- STEP 2.  Apply the `ℚ/ℤ`-valued invariant backbone with the canonical
  -- cocycle transport (`cofinalResidualCocycleLayer_eq_transport`, `rfl`).
  exact zmodQZ_invTop_naturality_groupIso (cofinalResidualQuotientEquiv U)
    (Rep.quotientToInvariants C (U : Subgroup G))
    (fundamentalCocycleLayer fm U.toOpenSubgroup)
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
    (cofinalResidualLayerCollapseIso C U)
    (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
    (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)
    (isClassModule_fixedRep
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
      (Rep.quotientToInvariants C (U : Subgroup G))
      (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)))
    (cofinalResidualCocycleLayer_isFundamental fm U)
    x

end CFT.Duality
