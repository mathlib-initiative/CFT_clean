/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNNonposGenuineCoeffClause
import CFT.ClassFormations.NakayamaTateNonposGenuineASideClause
import CFT.ClassFormations.NakayamaTateNonposResidualCoeffIsoBridge
import CFT.ClassFormations.ResidualNTAsideTransport

/-!
# A-side transport reconciliation for the nonpos relative-NT factor glue (`i ≤ 0`)

Deliverable of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-8`: the single
remaining identity making the parent glue `-3-3`
(`cofinalNonposRelativeNTFactor_naturality`, `NakayamaTateNonposLayerNatural.lean`)
thin.  It bridges the **genuine A-input transport** `T^A_V`
(`cofinalNonposGenuineAInputTransport`, Hom-side, deg `i`) fed to the genuine
coefficient clause `-3-3-6`/deflation primitive `-3-3-5` to the **residual A-coeff
iso** `e` (dual side, deg `2-i`) appearing inside the A-side transition
`tau2 = cofinalNonposReducedATransition` via `-3-3-7`.

## Statement

For a morphism `f : V ⟶ W` of the trivializing subsystem (`hVW : V.obj ≤ W.obj`,
both trivialising `A`), with `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW`,
`A^W-par = Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W`, `A^V-par = Rep.quotientToInvariants (Rep.quotientToInvariants A V.obj) N_V`,
`C^V-par = Rep.quotientToInvariants (Rep.quotientToInvariants C V.obj) N_V`,
`T^A_V = cofinalNonposGenuineAInputTransport A C i V.obj W.obj hVW W.property`,
for all `y : Multiplicative Ĥ^i(ihom(A^V-par)(C^V-par))`:

  `cofinalNonposReducedATransition A i hi f
      (nakayamaTatePontryaginEquiv C^V-par c_V hD_V hδ_V A^V-par i y)`
  `= PontryaginDual.map (finiteHeartAInflationCMH q̄ A^W-par i hi)
      (nakayamaTatePontryaginEquiv C^V-par c_V hD_V hδ_V (res q̄ A^W-par) i (T^A_V y))`.

## Route (all pieces landed)

* (a) `T^A_V = coeffModuleTateHomMap C^V-par ψ_A i` for the A-slot iso
  `ψ_A = residualCoeffReconIsoA A W.obj V.obj hVW W.property : res q̄ A^W-par ≅ A^V-par`,
  since `T^A_V = (tateCohomologyFunctor i).mapIso (residualNonposHomCoeffReconGenuine …)`
  and `residualNonposHomCoeffReconGenuine = ihomPreIso ψ_A C^V-par`, whose `.hom` is
  definitionally `(MonoidalClosed.pre ψ_A.hom).app C^V-par` — the very morphism
  `coeffModuleTateHomMap` wraps.
* (b) `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality` (`ResidualNTAsideTransport`)
  at `C' = C^V-par`, `ψ = ψ_A`, `A₁ = res q̄ A^W-par`, `A₂ = A^V-par`, `x = y` moves the
  A-iso from the Hom side to the dual side
  `PontryaginDual.map (multiplicativeCtsHom ((tateCohomologyFunctor (2-i)).map ψ_A.hom)…)`.
* (c) That dual-side transport is identified with `e = pontryaginDualLayerCongr
  ((tateCohomologyFunctor (2-i)).mapIso (cofinalNonposResACoeffIso …))` from `tau2`
  via `-3-3-7`, using (c1) `pontryaginDualLayerCongr_mapIso_apply`
  (`NakayamaTateNonposResidualASideLeg`) and (c2) the A-iso identification
  `cofinalNonposResACoeffIso … = residualCoeffReconIsoA …`, itself the landed bridge
  `cofinalNonposResCoeffIso_eq_residualCoeffReconIso` (both A-isos are defeq abbrevs
  of the `k`-generic reconciliation isos it equates).

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); no new axioms;
carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`tn:nakayama-tate` (dual form, A-side coefficient functoriality),
`foundations:inf-res` (Prop. 1.29).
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

set_option maxRecDepth 4000 in
set_option synthInstance.maxHeartbeats 100000 in
-- The `Module.Free`/`Module.Finite` synthesis for the doubly-fixed residual carriers
-- `Rep.quotientToInvariants (Rep.quotientToInvariants A U) N_U` walks a deep instance chain; the default synthInstance
-- budget (20000) is insufficient for the two occurrences in the STATEMENT type (the proof
-- body reuses the cached `haveI`s), so it is raised here (a one-shot deep search, no loop).
set_option maxHeartbeats 800000 in
-- The doubly-fixed residual coefficient carriers (`Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W`
-- and its `Rep.res q̄` pullback) make the final `nakayamaTatePontryaginEquiv` /
-- `PontryaginDual.map` unifications heavy; no transport-API abbreviation shrinks these
-- residual carriers (ELABORATION.md), so the same 800000 budget the landed residual leg
-- (`-3-3-2`) and A-side clause (`-3-3-7`) modules use is required here.
/-- **A-side transport reconciliation** (`i ≤ 0`, deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-8`).  Bridges the genuine A-input
transport `T^A_V` (Hom-side, deg `i`) to the residual A-coeff iso inside `tau2`
(dual side, deg `2-i`), closing the parent nonpos relative-NT glue `-3-3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side transport reconciliation)
-- blueprint.tex tn:nakayama-tate (dual form, A-coefficient functoriality)
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem cofinalNonposASideTransportRecon (i : ℤ) (hi : i ≤ 0)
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
    haveI := neZero_twoSubToNat hi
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
    ∀ (y : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))))),
    cofinalNonposReducedATransition A i hi f
        (nakayamaTatePontryaginEquiv
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
          (cofinalResidualCocycleLayer fm V.obj)
          (isClassModule_fixedRep
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
            (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
          (cofinalResidualCocycleLayer_isFundamental fm V.obj)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) i y)
      = PontryaginDual.map
          (finiteHeartAInflationCMH
            (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi)
          (nakayamaTatePontryaginEquiv
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
            (cofinalResidualCocycleLayer fm V.obj)
            (isClassModule_fixedRep
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
              (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
            (cofinalResidualCocycleLayer_isFundamental fm V.obj)
            (Rep.res
              (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
                ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) i
            (AddEquiv.toMultiplicative
              (cofinalNonposGenuineAInputTransport A C i V.obj W.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property).toLinearEquiv.toAddEquiv
              y)) := by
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
  haveI := neZero_twoSubToNat hi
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
  intro y
  -- `hVW`, `q̄`, `ψ_A`, `C^V-par` abbreviations for readability.
  set hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G) :=
    leOfHom ((trivializingProperty A).ι.map f) with hVWdef
  -- The A-slot iso `ψ_A : res q̄ A^W-par ≅ A^V-par` underlying `T^A_V` (route (a)).
  haveI hfresW : Module.Finite ℤ (Rep.res
      (cofinalNonposReducedQuot W.obj V.obj hVW)
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) := hffW
  haveI hfrresW : Module.Free ℤ (Rep.res
      (cofinalNonposReducedQuot W.obj V.obj hVW)
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) := hfrW
  -- STEP (a)+(b): the RHS inner `nakayamaTatePontryaginEquiv` at `res q̄ A^W-par`, applied to
  -- `T^A_V y`, equals the dual-side A-transport applied to the `A^V-par` iso value.  `T^A_V y`
  -- is DEFINITIONALLY `Multiplicative.ofAdd ((coeffModuleTateHomMap C^V-par ψ_A i).hom (toAdd y))`
  -- (route (a): `T^A_V = (tateCohomologyFunctor i).mapIso (ihomPreIso ψ_A C^V-par)`, whose `.hom`
  -- is `(MonoidalClosed.pre ψ_A.hom).app C^V-par` — the morphism `coeffModuleTateHomMap` wraps),
  -- and `res (cofinalNonposReducedQuot …) = res (homReducedQuot …)` definitionally, so the
  -- A-module naturality lemma (route (b)) applies up to defeq via term mode.
  have hstep : nakayamaTatePontryaginEquiv
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
          ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
        (cofinalResidualCocycleLayer fm V.obj)
        (isClassModule_fixedRep
          ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
          (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
        (cofinalResidualCocycleLayer_isFundamental fm V.obj)
        (Rep.res (cofinalNonposReducedQuot W.obj V.obj hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) i
        (AddEquiv.toMultiplicative
          (cofinalNonposGenuineAInputTransport A C i V.obj W.obj hVW W.property).toLinearEquiv.toAddEquiv
          y)
      = PontryaginDual.map
          (multiplicativeCtsHom
            ((_root_.tateCohomologyFunctor (2 - i)).map
              (residualCoeffReconIsoA A W.obj V.obj hVW W.property).hom).hom.toAddMonoidHom)
          (nakayamaTatePontryaginEquiv
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
            (cofinalResidualCocycleLayer fm V.obj)
            (isClassModule_fixedRep
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
              (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
            (cofinalResidualCocycleLayer_isFundamental fm V.obj)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) i y) :=
    nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
      (cofinalResidualCocycleLayer fm V.obj)
      (isClassModule_fixedRep
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
      (cofinalResidualCocycleLayer_isFundamental fm V.obj)
      (residualCoeffReconIsoA A W.obj V.obj hVW W.property) i y
  rw [hstep]
  -- STEP (c): unfold `tau2` via `-3-3-7` and identify the two dual-side transports.
  rw [cofinalNonposGenuineASideClause A i hi f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine congrArg (PontryaginDual.map
    (finiteHeartAInflationCMH (cofinalNonposReducedQuot W.obj V.obj hVW)
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi)) ?_
  rw [pontryaginDualLayerCongr_mapIso_apply,
    show cofinalNonposResACoeffIso A W.obj V.obj hVW W.property
        = residualCoeffReconIsoA A W.obj V.obj hVW W.property
      from cofinalNonposResCoeffIso_eq_residualCoeffReconIso A W.obj V.obj hVW W.property]
  -- Both sides are now `PontryaginDual.map (multiplicativeCtsHom ((tateCohomologyFunctor (2-i)).map
  -- (residualCoeffReconIsoA …).hom)…)` of the same class; the only residual difference is the
  -- display namespace of the (identical) `tateCohomologyFunctor`.

end CFT.ClassFormations
