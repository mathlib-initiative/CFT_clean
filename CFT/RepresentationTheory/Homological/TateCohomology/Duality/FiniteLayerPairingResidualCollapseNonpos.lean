/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingReconcileHomSlotNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualASideReconcile

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.InvTopGroupIsoZmodQZ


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
  (`CFT/FiniteReciprocity/…`), applied after rewriting the canonical residual cocycle with
  its transport equation `cofinalResidualCocycleLayer_eq_transport` (`invTop_congr_cocycle`).

The two halves are the lemmas `cofinalResidualNakayamaArgReconcile` (the `invTop`-argument)
and `cofinalResidualZmodQZInvTop_collapse` (the backbone).

`blueprint.tex cf:nakayama-tate-profinite`, `tn:cup-delta-gamma`,
`eq:finrec-infl-gamma`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ClassFieldTheory
open ContinuousCohomology (IsFixedBy)

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `tateCP_eqToHom_deg` (degree-cast naturality of the compatible-pair relabel iso)
-- is hoisted into the shared low-level module
-- `ClassFieldTheory.NakayamaTateNonposResidualASideReconcile` (imported above and
-- opened via `open ClassFieldTheory`), so both this nonpositive collapse and the
-- positive slot reconciliations consume the single copy.

/-- `invTop` depends on its cocycle only through the cocycle: rewriting the cocycle along an
equation transports the fundamental-class proof.  Lets consumers rewrite a cocycle with its
unfolding equation (e.g. `cofinalResidualCocycleLayer_eq_transport`) instead of unfolding the
definition by defeq. -/
private lemma invTop_congr_cocycle {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    {D : Rep ℤ Γ} {c c' : groupCohomology.cocycles₂ D} (h : c = c') (hD : IsClassModule D)
    (hγ : IsFundamentalClass D (tateClassOfCocycle D c)) :
    invTop D c hD hγ = invTop D c' hD (h ▸ hγ) := by
  subst h
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **The `ℚ/ℤ`-invariant backbone of the residual collapse** (STEP 2 of
`cofinalResidualInvTopNakayamaCollapse`).  Over `Q = (G ⧸ U) ⧸ N`, the `ℚ/ℤ` invariant of the
canonical residual cocycle `cofinalResidualCocycleLayer fm U`, fed the compatible-pair transport of
a class `x` over `Γ = G ⧸ U`, is the `ℚ/ℤ` invariant of `x` over `Γ`: the canonical cocycle is the
transport of the layer cocycle (`cofinalResidualCocycleLayer_eq_transport`), so this is
`zmodQZ_invTop_naturality_groupIso`. -/
-- blueprint.tex tn:cup-delta-gamma (invTop group-iso invariance); eq:finrec-infl-gamma
theorem cofinalResidualZmodQZInvTop_collapse {C : Rep ℤ G} (fm : FormationModule C)
    (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    ∀ x : ↥(tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2),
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
          ((TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom x))
      = zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fm U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
            (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup) x) := by
  intro x
  -- The statement's instance terms as local instances: `exact` must synthesize the backbone's
  -- `Fintype`/`DecidableEq` on `G ⧸ U` to these, not to `QuotientGroup.fintype` (which loops).
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  rw [invTop_congr_cocycle (cofinalResidualCocycleLayer_eq_transport fm U)]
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
    _ x

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **The `invTop`-argument of the residual collapse** (STEP 1 of
`cofinalResidualInvTopNakayamaCollapse`).  The NT-side `nakayamaPairing` class over
`Q = (G ⧸ U) ⧸ N` is the compatible-pair transport (`e = cofinalResidualQuotientEquiv U`,
`φC = cofinalResidualLayerCollapseIso C U`) of the theta-side class over `Γ = G ⧸ U`: the
group-iso relabel `nakayamaPairing_compatiblePair_groupIso` followed by the two slot
reconciliations `cofinalNonposHomSlotReconcile` and `cofinalNonposASideReconcile`. -/
-- blueprint.tex cf:nakayama-tate-profinite (residual (G/U)/N ↔ G/U collapse, i ≤ 0)
theorem cofinalResidualNakayamaArgReconcile
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (z : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      module_finite_fixedRep A (U : Subgroup G)
    haveI : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      module_free_fixedRep A (U : Subgroup G)
    haveI : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      module_finite_fixedRep _ _
    haveI : Module.Free ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      module_free_fixedRep _ _
    (eqToHom (show tateCohomology
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
          tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
          by norm_num)).hom
        ((nakayamaPairing (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
          (Multiplicative.toAdd
              (cofinalLayerCoeffEquiv
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                (Rep.quotientToInvariants A (U : Subgroup G))
                (Rep.quotientToInvariants C (U : Subgroup G))
                (cofinalResidualTrivialAction A U) i
                (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z)))
            ⊗ₜ[ℤ]
            Multiplicative.toAdd
              (Multiplicative.ofAdd
                ((cofinalNonposASideFactorIso A i hi U).hom.hom yU))))
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom
        ((eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                      (i + (2 - i))
                    = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                  congr 1; omega)).hom
                ((nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
                    (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
                  (((_root_.tateCohomologyFunctor i).map
                        (homFixedRepIso A C U (fun u a => hAU a u u.property)).hom).hom z
                    ⊗ₜ[ℤ]
                    ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                          (2 - i).toNat).inv ≫
                        eqToHom (show tateCohomology
                              (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                            = tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                              (2 - i) by
                          rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
                      yU))) := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : NeZero (2 - i).toNat := neZero_twoSubToNat hi
  rw [nakayamaPairing_compatiblePair_groupIso (cofinalResidualQuotientEquiv U)
    (cofinalResidualLayerCollapseIso A U) (cofinalResidualLayerCollapseIso C U) i]
  -- `rw`, not `simp only`: simp applies the `rfl`-lemma `tensorHom_tmul` as a `dsimp` step,
  -- leaving a default-transparency defeq in the term (seamcheck `ARG ModuleCat.comp_apply`).
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    toAdd_ofAdd]
  -- `erw`, not `rw`, for the Hom slot: the instance arguments of `cofinalLayerCoeffEquiv` on
  -- `Q` in `cofinalNonposHomSlotReconcile` (`letI … := Classical.decEq _`) differ from the
  -- goal's (scoped `Classical`) up to unfolding; `rw`/`simp only` find no instance.
  erw [cofinalNonposHomSlotReconcile A i hi U hAU z]
  have hA := cofinalNonposASideReconcile A i hi U yU
  dsimp only [ModuleCat.Hom.hom] at hA
  rw [hA]
  exact tateCP_eqToHom_deg (cofinalResidualQuotientEquiv U)
    (cofinalResidualLayerCollapseIso C U).symm (by omega) _

omit [TotallyDisconnectedSpace G] in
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
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      module_finite_fixedRep _ _
    haveI : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      module_finite_fixedRep _ _
    -- ℤ-freeness of `(A^U)^K` (f.g. + torsion-free over the PID `ℤ`), torsion-freeness inherited
    -- from `A` through the two invariants submodules; all over `hV2` (the default since
    -- Mathlib #44219).
    haveI hTFA : Module.IsTorsionFree ℤ ↑A := inferInstance
    haveI hTF1 : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
      Module.free_of_finite_type_torsion_free'
    haveI hTF2 : Module.IsTorsionFree ℤ
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      ⟨fun r hr x y h => Subtype.ext (hTF1.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      Module.free_of_finite_type_torsion_free'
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
          ((eqToHom (show tateCohomology
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
              tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
              by norm_num)).hom
            ((nakayamaPairing
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
              (Multiplicative.toAdd
                  (cofinalLayerCoeffEquiv
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                    (Rep.quotientToInvariants A (U : Subgroup G))
                    (Rep.quotientToInvariants C (U : Subgroup G))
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
            ((eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (i + (2 - i))
                  = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega)).hom
              ((nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
                  (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
                (((_root_.tateCohomologyFunctor i).map
                      (homFixedRepIso A C U (fun u a => hAU a u u.property)).hom).hom z
                  ⊗ₜ[ℤ]
                  ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                        (2 - i).toNat).inv ≫
                      eqToHom (show tateCohomology
                            (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                          = tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                            (2 - i) by
                        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
                    yU)))) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : NeZero (2 - i).toNat := neZero_twoSubToNat hi
  -- `ℤ`-finiteness and freeness of `A^U` and `(A^U)^N` (all `Prop`-valued, so any proof
  -- matches the statement's inlined ones by proof irrelevance).
  have : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    module_finite_fixedRep A (U : Subgroup G)
  have : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    module_free_fixedRep A (U : Subgroup G)
  have : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    module_free_fixedRep _ _
  -- STEP 1: the NT `invTop`-argument is the compatible-pair transport of the theta-side one;
  -- STEP 2: the `ℚ/ℤ`-valued invariant backbone.
  rw [cofinalResidualNakayamaArgReconcile A i hi U hAU z yU]
  exact cofinalResidualZmodQZInvTop_collapse fm U _

end TateCohomology
