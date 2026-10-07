/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.NakayamaTateNonposResidualASideLeg
import CFT.ClassFormations.NakayamaTateNonposResidualHgamma
import CFT.ClassFormations.NakayamaTateNonposResidualCoeffIsoBridge
import CFT.ClassFormations.ResidualNakayamaTatePontryagin
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDefl
import CFT.ClassFormations.CofinalLayerHomTNPosResidualASideMatch
import CFT.ClassFormations.NakayamaTateNonposResidualNTRecon
import CFT.ClassFormations.ResidualResClassInputs

/-!
# Nonpos residual-clause deliverable lemma (`i ≤ 0`, `-3-2`)

This module produces the exact lemma
`CFT.ClassFormations.cofinalNonposLayerResidualNTEquiv_naturality`
consumed by the glue `-3-3` (`cofinalNonposRelativeNTFactor_naturality` in
`NakayamaTateNonposLayerNatural.lean`).  It is the `i ≤ 0` DEFLATION mirror of the
still-open pos-degree deliverable `-1-1-1-3-3-3-3`.

The assembly (STEPs 1–4 of the task route) applies the landed nonpos deflation
tool `nakayamaTatePontryaginEquiv_deflation_naturality` (`-4-1-3`) at the reduced
quotient surjection `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW : Q_{V.obj} ↠
Q_{W.obj}`, bridges the tool's `Rep.res q̄`-native inner equiv to the `V`-native
residual equiv via the class-module transport (B)
`nakayamaTatePontryaginEquiv_classModuleIso_naturality` and the module-argument
transport (A) `nakayamaTatePontryaginEquiv_moduleIso_naturality`, and substitutes
the A-side leg identity `cofinalNonposASideLeg` (`-3-2-2`).
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology
open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

-- The `maxHeartbeats` bump is needed because the STEP-1 `residualNakayamaTatePontryaginEquiv_eq`
-- unfolding and the STEP-2 `nakayamaTatePontryaginEquiv_deflation_naturality` rewrite both
-- `whnf`-reduce the reducible abbrev `cofinalNonposReducedQuot` inside the `Rep.res q̄`
-- doubly-fixed coefficient objects; the transport API (TRANSPORT-API.md) does not cover this
-- change-of-quotient deflation intertwining.  Classified slow (not a loop): passes at 800k in ~9s.
set_option maxHeartbeats 800000 in
-- BUMP: A.1 (`respectTransparency.types`): Tate/residual carrier seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Nonpos residual-clause deliverable lemma** (`i ≤ 0`, `-3-2`).  See module
docstring; DEFLATION mirror of the pos deliverable `-1-1-1-3-3-3-3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, residual deflation clause) ;
-- tn:nakayama-tate (dual form) ; foundations:inf-res (Prop. 1.29)
theorem cofinalNonposLayerResidualNTEquiv_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (hfixC : IsFixedBy C (W.obj : Subgroup G)) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (V.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
    haveI : Finite (G ⧸ (W.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
    letI : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Classical.decEq _
    haveI hAnoethV : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
      convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
        try (first | rfl | exact Subsingleton.elim _ _)
    haveI hfinAV : Module.Finite ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))) using 2 <;>
        try (first | rfl | exact Subsingleton.elim _ _)
    haveI hfinAW : Module.Finite ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))) using 2 <;>
        try (first | rfl | exact Subsingleton.elim _ _)
    -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
    -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
    haveI hATF : IsAddTorsionFree ↑A :=
      Module.isTorsionFree_int_iff_isAddTorsionFree.mp
        (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
    haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
      ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
        (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI hfreeAV : Module.Free ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI hfreeAW : Module.Free ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    haveI hDV : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
      isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
    haveI hDW : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (W.obj : Subgroup G)) :=
      isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm)
    ∀ (y : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))))),
    residualNakayamaTatePontryaginEquiv
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
        (Rep.quotientToInvariants A (W.obj : Subgroup G)) hDW
        (cofinalResidualCocycleLayer fm W.obj)
        (cofinalResidualCocycleLayer_isFundamental fm W.obj) i
        (finiteHeartHomDeflationMul
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
          (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
          (cofinalNonposReducedQuot_surjective W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi
          (AddEquiv.toMultiplicative
            (cofinalNonposCoeffTransportTate A C i V.obj W.obj
              (leOfHom ((trivializingProperty A).ι.map f)) W.property hfixC).toLinearEquiv.toAddEquiv
            y))
      = cofinalNonposReducedATransition A i hi f
          (residualNakayamaTatePontryaginEquiv
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
            (Rep.quotientToInvariants A (V.obj : Subgroup G)) hDV
            (cofinalResidualCocycleLayer fm V.obj)
            (cofinalResidualCocycleLayer_isFundamental fm V.obj) i y) := by
  -- STEP 1: expose both residual equivs as `nakayamaTatePontryaginEquiv` over `Q_W`/`Q_V`.
  -- The doubly-fixed `Module.Finite/Free` instances are supplied explicitly below so the
  -- `residualNakayamaTatePontryaginEquiv_eq` rewrite does not drive an expensive typeclass
  -- search through the reducible `cofinalNonposReducedQuot` abbrev.
  intros
  rename_i y
  haveI hDV : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
  letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (G ⧸ (V.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
  haveI : Finite (G ⧸ (W.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
  letI : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
  letI : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
  letI : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
  letI : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Fintype.ofFinite _
  letI : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Classical.decEq _
  letI : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Classical.decEq _
  haveI hAnoethV : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  haveI hfinAV : Module.Finite ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (V.obj : Subgroup G).subtype))).mpr
      (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (V.obj : Subgroup G).subtype))) using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  haveI hfinAW : Module.Finite ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (W.obj : Subgroup G).subtype))).mpr
      (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (W.obj : Subgroup G).subtype))) using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
  -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  haveI hfreeAV : Module.Free ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  haveI hfreeAW : Module.Free ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  haveI hffV : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
    module_finite_fixedRep _ _
  haveI hffW : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
    module_finite_fixedRep _ _
  haveI hfrV : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := inferInstance
  haveI hfrW : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := inferInstance
  rw [residualNakayamaTatePontryaginEquiv_eq, residualNakayamaTatePontryaginEquiv_eq]
  -- STEP 2: apply the nonpos deflation naturality tool at `π = q̄`.
  have hgamma := cofinalNonposResidualHgamma C fm W.obj V.obj
    (leOfHom ((trivializingProperty A).ι.map f)) hfixC
  have hC' := residualResClassModule C fm W.obj V.obj
    ((trivializingProperty A).ι.map f) hfixC
  have hγ' := residualResFundamentalClass C fm W.obj V.obj
    ((trivializingProperty A).ι.map f) hfixC
  rw [nakayamaTatePontryaginEquiv_deflation_naturality
      (C := Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
      (c := cofinalResidualCocycleLayer fm W.obj)
      (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
      (cofinalNonposReducedQuot_surjective W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)))
      _ _
      (classIsoCocycle (cofinalNonposResCCoeffIso C W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)) hfixC).symm
        (cofinalResidualCocycleLayer fm V.obj))
      hC' hγ' hgamma
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi]
  -- STEPs 3-4 (transport bridge + A-side leg substitution): identify the LHS
  -- `PontryaginDual.map (finiteHeartAInflationCMH q̄ A_arg i hi)` applied to the
  -- `Rep.res q̄`-native deflation-tool inner equiv with the RHS
  -- `cofinalNonposReducedATransition` applied to the V-native residual equiv.
  -- The core deflation-inflation duality intertwining (STEP 2) is above and
  -- machine-checked; what remains is (STEP 4) rewriting the outer
  -- `PontryaginDual.map (finiteHeartAInflationCMH …)` via `cofinalNonposASideLeg`
  -- into `cofinalNonposReducedATransition ∘ (pdlc …).symm`, and (STEP 3) the
  -- coefficient transport bridge (the (B) class-module and (A) module transports,
  -- with the crux Hom-side `hbridge`).  Deferred to the child reduction.
  -- STEP 4 (term-level to dodge the `rw`-motive instance-transparency wall): rewrite
  -- the outer A-side inflation dual `PontryaginDual.map (finiteHeartAInflationCMH q̄ …)`
  -- via the A-side leg `cofinalNonposASideLeg`.
  refine Eq.trans (DFunLike.congr_fun (cofinalNonposASideLeg A i hi f) _) ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine congrArg (cofinalNonposReducedATransition A i hi f) ?_
  -- Now: `(pdlc ψ).symm (nak_res (T_V y)) = nak_V y`, where
  --   nak_res = nakayamaTatePontryaginEquiv (res q̄ C^W) c' hC' hγ' (res q̄ A^W) i,
  --   nak_V   = nakayamaTatePontryaginEquiv C^V c_V _ _ A^V i,
  --   T_V     = the coefficient transport iso on Tate layers,
  --   ψ       = cofinalNonposResACoeffIso A W.obj V.obj hVW W.property.
  set φ := cofinalNonposResCCoeffIso C W.obj V.obj
    (leOfHom ((trivializingProperty A).ι.map f)) hfixC with hφdef
  set ψ := cofinalNonposResACoeffIso A W.obj V.obj
    (leOfHom ((trivializingProperty A).ι.map f)) W.property with hψdef
  -- STEP 3 crux at the `Rep`-morphism level (bifunctoriality of `Rep.ihom` +
  -- naturality of `MonoidalClosed.pre`): the coefficient transport `T` followed by
  -- the class-module iso `φ` equals the module-argument precomposition along `ψ`.
  have hbridgeRep :
      (cofinalNonposCoeffTransport A C V.obj W.obj
          (leOfHom ((trivializingProperty A).ι.map f)) W.property hfixC).hom
        ≫ (Rep.ihom (Rep.res (cofinalNonposReducedQuot W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))).map φ.hom
      = (MonoidalClosed.pre ψ.hom).app
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := by
    have hbr :
        cofinalNonposResCCoeffIso C W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) hfixC
          = residualCoeffReconIsoC C W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) hfixC :=
      cofinalNonposResCoeffIso_eq_residualCoeffReconIso C W.obj V.obj _ hfixC
    have hbrA :
        cofinalNonposResACoeffIso A W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) W.property
          = residualCoeffReconIsoA A W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) W.property :=
      cofinalNonposResCoeffIso_eq_residualCoeffReconIso A W.obj V.obj _ W.property
    rw [hφdef, hψdef, hbr, hbrA, cofinalNonposCoeffTransport]
    simp only [Iso.trans_hom, Functor.mapIso_hom, ihomPreIso, Iso.symm_hom, Category.assoc,
      cofinalNonposReducedQuot]
    erw [← (MonoidalClosed.pre (residualCoeffReconIsoA A W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)) W.property).hom).naturality
        (residualCoeffReconIsoC C W.obj V.obj
          (leOfHom ((trivializingProperty A).ι.map f)) hfixC).hom]
    rw [show (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))).map
          (residualCoeffReconIsoC C W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) hfixC).inv
        = (ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))).map
          (residualCoeffReconIsoC C W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) hfixC).inv from rfl]
    erw [← CategoryTheory.Functor.map_comp_assoc]
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  -- STEP 3 (B)/(A)/endgame: consume `hbridgeRep` through the class-module transport
  -- naturality (B), the module-argument transport naturality (A), and the
  -- `pontryaginDualLayerCongr` inverse.
  -- `hcompat` for (B): the transported cocycle `c' = classIsoCocycle φ.symm cV` has
  -- fundamental class matched to `cV`'s under `(tateCohomologyFunctor 2).map φ.hom`.
  -- Both `hcompat` and `hcrux` are obtained by *application* of pre-elaborated generic
  -- lemmas (ELABORATION.md technique 11) so their giant Tate-Hom types are inferred,
  -- not re-elaborated inline (which alone overflows the 800k budget).
  have hcompat := classIsoCocycle_hcompat_symm φ (cofinalResidualCocycleLayer fm V.obj)
  -- `hcrux`: the class-module Hom-transport along `φ` precomposed with the coefficient
  -- transport `T_V` equals the module-argument Hom-transport along `ψ` (from `hbridgeRep`).
  have hcrux := tateHomTransport_bridge φ ψ
    (cofinalNonposCoeffTransport A C V.obj W.obj
      (leOfHom ((trivializingProperty A).ι.map f)) W.property hfixC) hbridgeRep i y
  -- The module-argument transport (A), obtained by *application* (technique 11) so its
  -- giant `nakayamaTatePontryaginEquiv` type is inferred rather than written.
  have hA := nakayamaTatePontryaginEquiv_moduleIso_naturality ψ
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
    (cofinalResidualCocycleLayer fm V.obj)
    (isClassModule_fixedRep
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
      (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
    (cofinalResidualCocycleLayer_isFundamental fm V.obj) i y
  -- Endgame: move the outer `.symm` across; unfold the coefficient transport to `mapIso`
  -- form (so it matches `hcrux`); identify `pontryaginDualLayerCongr` with
  -- `PontryaginDual.map (multiplicativeCtsHom …)`; then chain (A), `hcrux`, (B).
  rw [MulEquiv.symm_apply_eq, cofinalNonposCoeffTransportTate_eq,
    pontryaginDualLayerCongr_mapIso_apply, ← hA, ← hcrux]
  exact (nakayamaTatePontryaginEquiv_classModuleIso_naturality φ _ _ hC' hγ'
    _ _ hcompat _ i _).symm

end CFT.ClassFormations
