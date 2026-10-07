/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.NakayamaTateNonposLayerNatural
import CFT.ClassFormations.DeflationForwardMorphismNTNat
import CFT.ClassFormations.CofinalLayerHomTNNonposCoeffTransportMor
import CFT.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransportFactor
import CFT.ClassFormations.NakayamaTateNonposResidualASideLeg
import CFT.ClassFormations.NakayamaTateNonposResidualCoeffIsoBridge
import CFT.ClassFormations.CofinalLayerCodomainBridge
import CFT.ClassFormations.ResidualInflationHgamma
import CFT.ClassFormations.ResidualNakayamaTatePontryagin

/-!
# Honest (hfixC-free) nonpos residual-clause deliverable lemma (`i ≤ 0`, Route 2)

Deliverable of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-2`, the `i ≤ 0`
DEFLATION mirror of the accepted pos-degree Route-2 residual clause
`cofinalHomSidePosLayerResidualNTEquiv_naturality`
(`CofinalLayerHomTNPosResidualNTNatural.lean`).

The landed Route-1 nonpos residual clause `cofinalNonposLayerResidualNTEquiv_naturality`
(`NakayamaTateNonposLayerResidualNTEquiv.lean`) carries an explicit hypothesis
`hfixC : IsFixedBy C W.obj` and consumes the hfixC-based coefficient transport
`cofinalNonposCoeffTransportTate … hfixC` and the deflation tool
`nakayamaTatePontryaginEquiv_deflation_naturality` (which applies duality at the
non-class middle `res q̄ C^W`, hence needs `IsClassModule (res q̄ C^W)`, i.e. exactly
`hfixC`).  On the cofinal `trivializingProperty A` subsystem only `A` is
trivialized; `C` is NOT, so `hfixC` is FALSE / unavailable and the glue `-3-3`
cannot consume that clause.

This module reproves the residual clause in the **hfixC-free Route-2 form**,
carrying only `hAU = W.property`, matching the honest Tate-level coefficient
transport MORPHISM `ψ_tate = nonposCoeffTransportTateMor A C W.obj V.obj hVW
W.property i` produced by `-3-3-1` (so the two clauses chain).  Because `ψ_tate`
runs deflation-input → V-native, the honest clause is the TRANSPOSE of the refuted
forward shape: for `z ∈ Ĥⁱ(ihom(res q̄ A^W)(res q̄ C^W))` (the deflation INPUT),

    residual_W (finiteHeartHomDeflationMul C^W q̄ hq̄ A^W i hi z)
      = cofinalNonposReducedATransition A i hi f
          (residual_V (Multiplicative.ofAdd (ψ_tate.hom (Multiplicative.toAdd z)))).

## Route 2 — change-of-group, no `IsFixedBy C W` (deflation transpose of pos)

1. `residualNakayamaTatePontryaginEquiv_eq` rewrites both `residual_•` to
   `nakayamaTatePontryaginEquiv` over `Q_W`/`Q_V`.
2. The combined nonpos change-of-group CORE primitive
   `nakayamaTatePontryaginEquiv_deflMor_naturality` (`-3-3-2-1`, the deflation
   transpose of `nakayamaTatePontryaginEquiv_infMor_naturality`) at `π = q̄`,
   `C = C^W`, `D = C^V`, `φ = residualCoeffReconMorphismC C W.obj V.obj hVW`, fed the
   combined fundamental-class compatibility `residualInflationForwardHgamma` (the
   honest `cf:inv-map`(ii) relation `(φ_* ∘ inf)(γ_{C^W}) = #ker q̄ • γ_{C^V}`,
   direction-independent).  Duality is applied ONLY at the genuine class modules
   `C^W`/`C^V`, never at the non-class middle `res q̄ C^W`.
3. Factor `ψ_tate` (= the def-equal `coeffTransportTateMor …`) via
   `coeffTransportTateMor_hom_factor` into the class-module MORPHISM transport
   `classModuleTateHomMapMor (residualCoeffReconMorphismC …)` then the A-module ISO
   transport `coeffModuleTateHomMap (residualCoeffReconIsoA …).symm`; the A-module
   factor is moved out by `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality`.
4. The outer A-side `PontryaginDual.map (finiteHeartAInflationCMH …)` is identified
   with `cofinalNonposReducedATransition ∘ (pdlc …).symm` via the A-side leg
   `cofinalNonposASideLeg` (`-3-2-2`); the two reconciliation isos coincide by the
   bridge `cofinalNonposResCoeffIso_eq_residualCoeffReconIso`, and both sides then
   reduce to `PontryaginDual.map` of the same continuous hom.

`ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.  Homed BELOW
both `NakayamaTateNonposLayerNatural` and the deflMor primitive to avoid the import
cycle documented in `-3-3`'s notes.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology
open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
  {C : Rep ℤ G} (fm : FormationModule C)

-- The doubly-fixed residual coefficient carriers make the STEP-1
-- `residualNakayamaTatePontryaginEquiv_eq` rewrite and the final
-- `nakayamaTatePontryaginEquiv`/`PontryaginDual.map` unifications heavy (the same
-- `whnf` cost documented on the Route-1 clause `cofinalNonposLayerResidualNTEquiv_naturality`,
-- which also uses 800000); the transport-API abbreviations (TRANSPORT-API.md) act on the
-- undualized Tate layers and do not cover these doubly-fixed dual-side unifications, so the
-- elaboration needs the raised (≤ target-cap 800000) heartbeat budget below.
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- **Honest (hfixC-free) nonpos residual-clause deliverable lemma** (`i ≤ 0`,
`-3-3-2`).  DEFLATION mirror of the pos deliverable
`cofinalHomSidePosLayerResidualNTEquiv_naturality`, carrying only `W.property`
(no `IsFixedBy C`) and routing the C-side through the honest forward morphism
`residualCoeffReconMorphismC` and the combined deflation change-of-group core
`nakayamaTatePontryaginEquiv_deflMor_naturality`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Route 2, hfixC-free residual clause);
-- tn:nakayama-tate (dual form); foundations:inf-res (Prop. 1.29)
theorem cofinalHomSideNonposLayerResidualNTEquiv_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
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
    ∀ (z : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.res
            (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))).obj
          (Rep.res
            (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))))),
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
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi z)
      = cofinalNonposReducedATransition A i hi f
          (residualNakayamaTatePontryaginEquiv
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
            (Rep.quotientToInvariants A (V.obj : Subgroup G)) hDV
            (cofinalResidualCocycleLayer fm V.obj)
            (cofinalResidualCocycleLayer_isFundamental fm V.obj) i
            (Multiplicative.ofAdd
              ((nonposCoeffTransportTateMor A C W.obj V.obj
                  (leOfHom ((trivializingProperty A).ι.map f)) W.property i).hom
                (Multiplicative.toAdd z)))) := by
  classical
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
  haveI hDV : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
  haveI hDW : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (W.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm)
  intro z
  -- Abbreviation for `q̄` and the two doubly-fixed residual carriers is avoided:
  -- terms are written explicitly so the deflMor / factor / A-side-leg lemmas unify.
  -- STEP 1: expose both residual equivs as `nakayamaTatePontryaginEquiv`.
  rw [residualNakayamaTatePontryaginEquiv_eq, residualNakayamaTatePontryaginEquiv_eq]
  -- STEP 2: combined nonpos deflation + forward-morphism change-of-group core at `π = q̄`.
  rw [nakayamaTatePontryaginEquiv_deflMor_naturality
      (C := Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
      (c := cofinalResidualCocycleLayer fm W.obj)
      (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
      (cofinalNonposReducedQuot_surjective W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)))
      (isClassModule_fixedRep
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
        (Rep.quotientToInvariants C (W.obj : Subgroup G)) hDW)
      (cofinalResidualCocycleLayer_isFundamental fm W.obj)
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
      (cofinalResidualCocycleLayer fm V.obj)
      (isClassModule_fixedRep
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
      (cofinalResidualCocycleLayer_isFundamental fm V.obj)
      (residualCoeffReconMorphismC C W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
      (residualInflationForwardHgamma C fm W.obj V.obj ((trivializingProperty A).ι.map f))
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi z]
  -- STEP 3: factor `ψ_tate` (= `coeffTransportTateMor`) into the class-module MORPHISM
  -- transport followed by the A-module ISO transport, then move the A-module factor out.
  have hFac := coeffTransportTateMor_hom_factor A C W.obj V.obj
    (leOfHom ((trivializingProperty A).ι.map f)) W.property i inferInstance
    (Multiplicative.toAdd z)
  rw [show Multiplicative.ofAdd
        ((nonposCoeffTransportTateMor A C W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) W.property i).hom
          (Multiplicative.toAdd z))
      = Multiplicative.ofAdd
          ((coeffModuleTateHomMap
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
                ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
              (residualCoeffReconIsoA A W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property).symm i).hom
            (Multiplicative.toAdd (Multiplicative.ofAdd
              ((classModuleTateHomMapMor
                  (residualCoeffReconMorphismC C W.obj V.obj
                    (leOfHom ((trivializingProperty A).ι.map f)))
                  (Rep.res (cofinalNonposReducedQuot W.obj V.obj
                      (leOfHom ((trivializingProperty A).ι.map f)))
                    (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
                      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) i).hom
                (Multiplicative.toAdd z)))))
      from by rw [toAdd_ofAdd]; exact congrArg Multiplicative.ofAdd hFac,
    nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
      (cofinalResidualCocycleLayer fm V.obj)
      (isClassModule_fixedRep
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
      (cofinalResidualCocycleLayer_isFundamental fm V.obj)
      (residualCoeffReconIsoA A W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)) W.property).symm i
      (Multiplicative.ofAdd
        ((classModuleTateHomMapMor
            (residualCoeffReconMorphismC C W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.res (cofinalNonposReducedQuot W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
                ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) i).hom
          (Multiplicative.toAdd z)))]
  -- STEP 4: identify the outer A-side inflation dual with `cofinalNonposReducedATransition`.
  refine Eq.trans (DFunLike.congr_fun (cofinalNonposASideLeg A i hi f) _) ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine congrArg (cofinalNonposReducedATransition A i hi f) ?_
  rw [show cofinalNonposResACoeffIso A W.obj V.obj
          (leOfHom ((trivializingProperty A).ι.map f)) W.property
        = residualCoeffReconIsoA A W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) W.property
      from cofinalNonposResCoeffIso_eq_residualCoeffReconIso A W.obj V.obj _ W.property,
    pontryaginDualLayerCongr_symm, ← Functor.mapIso_symm, pontryaginDualLayerCongr_mapIso_apply]
  -- Both sides now agree up to the definitional unfolding `cofinalNonposReducedQuot = homReducedQuot`
  -- (the coeffModuleIso side carries the `homReducedQuot` form of `residualCoeffReconIsoA`, the
  -- deflMor side the `cofinalNonposReducedQuot` form of `π`).
  rfl

end CFT.ClassFormations
