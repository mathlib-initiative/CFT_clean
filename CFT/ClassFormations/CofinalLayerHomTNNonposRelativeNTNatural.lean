/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNNonposGenuineCoeffClause
import CFT.ClassFormations.CofinalLayerHomTNNonposASideTransportRecon
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineNat
import CFT.ClassFormations.GenuineCoeffDescentReconcile
import CFT.ClassFormations.CofinalLayerHomTNPosRelativeNTNatural
import CFT.ClassFormations.CofinalNonposGenuineGammaRel

/-!
# Per-transition naturality of the cofinal relative Nakayama–Tate factor (`i ≤ 0`)

This module discharges the content-bearing `f2`-factor naturality square of the
cofinal `i ≤ 0` layer duality, `cofinalNonposRelativeNTFactor_naturality`
(deliverable `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).  The theorem was
formerly stated with a `sorry -- proof:` placeholder in
`NakayamaTateNonposLayerNatural.lean`; it is proved here, *below* the genuine
clause modules it consumes, and the assembly `cofinalNonposLayerNatIso`
(`NakayamaTateNonposLimitLeg.lean`) now imports this module for the name.

## Route (all prerequisite clauses landed)

Mirroring the pos-degree glue `cofinalHomSidePosLayerRelativeNTEquiv_naturality`
(`CofinalLayerHomTNPosRelativeNTNatural.lean`), but with the *genuine*
(`image(ψ)`-escaping) clauses instead of the ψ-capped ones — necessary because
`ψ = nonposCoeffTransportTateMor` is **not** surjective for `i ≤ -1` (parent notes,
Q8 refutation).

For `z := cofinalNonposReductionFactor A i hi V.obj V.property x` the goal is
`f2_W (tau1 f z) = tau2 f (f2_V z)`.  The chain is:

1. `cofinalNonposRelativeNTFactor_apply` (`hfacV`/`hfacW`, via
   `cofinalLayerNakayamaTatePontryaginEquiv_instIrrel` to reconcile the canonical
   quotient `Fintype`/`DecidableEq` with the clause-context `Fintype.ofFinite`/
   `Classical.decEq`), then `cofinalLayerNakayamaTatePontryaginEquiv_eq` +
   `MulEquiv.trans_apply` + `residualNakayamaTatePontryaginEquiv_eq` reduce `f2` to
   `nakayamaTatePontryaginEquiv ∘ eL`.
2. The **genuine coefficient clause** `-3-3-6`
   (`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul`) turns
   `eL_W (tau1 f z)` into `finiteHeartHomDeflationGenuineMul q̄ … φ … (T^A_V (eL_V z))`
   deflating the GENUINE fine class module `C^V` (no `image(ψ)` cap).
3. The **genuine deflation naturality** `-3-3-5`
   (`nakayamaTatePontryaginEquiv_deflationGenuine_naturality`, at
   `φ := cofinalNonposGenuineCoeffDescent`, `ψ := genuineCSlotCollapse`, `hφψ` via
   `genuineCoeffDescent_eq_genuinePhiOfPsi`) intertwines that deflation with the
   A-side inflation dual `PontryaginDual.map (finiteHeartAInflationCMH …)`.
   Upstream (commit 8369db17c) this lemma gained a NEW mandatory hypothesis
   `hgamma` — the degree-2 genuine fundamental-class inflation compatibility
   `RelativeInflation.tateInflation ∘ (compatible-pair transport of γ_W) = #ker q̄ • γ_V`
   — which is NOT derivable from `hγ`/`hδ`/`ψ` (fundamental class pinned only up to
   a unit) but holds with unit `1` for the CANONICAL reciprocity-derived
   `cofinalResidualCocycleLayer`.  It is currently supplied as
   `sorry -- proof: …-3-3-9`; the genuine-hgamma reconciliation is the residual
   obligation of the child `…-3-3-9` (route: bridge the
   `RelativeInflation.tateInflation ≫ tateCohomologyIsoOfCompatiblePair`
   `genuineCSlotCollapse` presentation to the landed `residualInflationHgamma` /
   `cofinalNonposResidualHgamma` / `reciprocityLayer_inflGammaRel`).
4. The **genuine A-side transport reconciliation** `-3-3-8`
   (`cofinalNonposASideTransportRecon`) turns the RHS `tau2 f (f2_V z)` into the
   same A-side inflation dual form; the two sides then coincide.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); no new axioms
beyond the single deferred `hgamma` `sorry -- proof: …-3-3-9` (step 3 above).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0),
`tn:nakayama-tate` (dual form), `foundations:inf-res` (Prop. 1.29).
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
  {C : Rep ℤ G} (fm : FormationModule C)

set_option maxRecDepth 4000 in
set_option synthInstance.maxHeartbeats 100000 in
-- The glue rewrites through the deeply nested residual double-fixed coefficient
-- carriers (`Rep.quotientToInvariants (Rep.quotientToInvariants A U.obj) N_U` and their `Rep.res q̄` pullbacks): the
-- `hfacV`/`hfacW` factorizations, the `_eq`/`trans_apply`/`residual_eq` unfoldings,
-- and the three genuine clause rewrites (`-3-3-6`/`-3-3-5`/`-3-3-8`) each unify heavy
-- Tate/`PontryaginDual` carriers.  No transport-API abbreviation shrinks these
-- residual carriers (ELABORATION.md), so the same `800000` budget the landed
-- residual leg (`-3-3-2`) and A-side clause (`-3-3-7`)/reconciliation (`-3-3-8`)
-- modules use is required here.
set_option maxHeartbeats 800000 in
/-- **Per-transition naturality of the cofinal relative Nakayama–Tate factor**
(`f2`, `i ≤ 0`; deliverable `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).  For a
morphism `f : V ⟶ W` of the trivializing subsystem, the content-bearing factor
`cofinalNonposRelativeNTFactor` intertwines the first intermediate transition
`tau1 f` (`cofinalNonposReducedHomTransition`) with the second `tau2 f`
(`cofinalNonposReducedATransition`).  This carries the genuine Nakayama–Tate
duality across the change of quotient `G/V.obj ↝ G/W.obj`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal relative-NT-factor naturality)
-- blueprint.tex tn:nakayama-tate (dual form) ; foundations:inf-res (Prop. 1.29)
theorem cofinalNonposRelativeNTFactor_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G)))) :
    cofinalNonposRelativeNTFactor A fm i hi W.obj W.property
        (cofinalNonposReducedHomTransition A i hi f
          (cofinalNonposReductionFactor A i hi V.obj V.property x))
      = cofinalNonposReducedATransition A i hi f
          (cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
            (cofinalNonposReductionFactor A i hi V.obj V.property x)) := by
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
  -- `hVW` (a `Prop`, proof-irrelevant), matching the clause/`-3-3-8` internal form.
  have hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G) :=
    leOfHom ((trivializingProperty A).ι.map f)
  set z := cofinalNonposReductionFactor A i hi V.obj V.property x with hz
  -- STEP 1: rewrite `f2_W`, `f2_V` to the canonical `cofinalLayerNakayamaTatePontryaginEquiv`
  -- factorization, reconciled to the clause-context instances via `_instIrrel`.
  have hfacW : cofinalNonposRelativeNTFactor A fm i hi W.obj W.property
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
          (Rep.quotientToInvariants A (W.obj : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm W.obj)
          (cofinalResidualCocycleLayer_isFundamental fm W.obj)
          (fun u a => by
            have hu1 : (u : G ⧸ (W.obj : Subgroup G)) = 1 := by
              obtain ⟨g, hg, hgu⟩ := u.2
              rw [← hgu]
              exact (QuotientGroup.eq_one_iff g).mpr hg
            rw [hu1]; simp) i := by
    rw [cofinalNonposRelativeNTFactor_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hfacV : cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
          (Rep.quotientToInvariants A (V.obj : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm V.obj)
          (cofinalResidualCocycleLayer_isFundamental fm V.obj)
          (fun u a => by
            have hu1 : (u : G ⧸ (V.obj : Subgroup G)) = 1 := by
              obtain ⟨g, hg, hgu⟩ := u.2
              rw [← hgu]
              exact (QuotientGroup.eq_one_iff g).mpr hg
            rw [hu1]; simp) i := by
    rw [cofinalNonposRelativeNTFactor_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  rw [hfacW, hfacV, cofinalLayerNakayamaTatePontryaginEquiv_eq,
    cofinalLayerNakayamaTatePontryaginEquiv_eq, MulEquiv.trans_apply,
    MulEquiv.trans_apply, residualNakayamaTatePontryaginEquiv_eq,
    residualNakayamaTatePontryaginEquiv_eq]
  -- Bridge `eL` to `cofinalNonposEL` (defeq: same `cofinalLayerCoeffEquiv`, htriv
  -- proof-irrelevant), on both the W-side (inside `tau1`) and the V-side.
  rw [show (cofinalLayerCoeffEquiv
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
        (Rep.quotientToInvariants A (W.obj : Subgroup G)) (Rep.quotientToInvariants C (W.obj : Subgroup G))
        (fun u a => by
          have hu1 : (u : G ⧸ (W.obj : Subgroup G)) = 1 := by
            obtain ⟨g, hg, hgu⟩ := u.2
            rw [← hgu]
            exact (QuotientGroup.eq_one_iff g).mpr hg
          rw [hu1]; simp) i)
        (cofinalNonposReducedHomTransition A i hi f z)
      = cofinalNonposEL A i W (cofinalNonposReducedHomTransition A i hi f z) from rfl]
  rw [cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul A C i hi f hVW z]
  -- STEP 3: apply the genuine deflation naturality on the LHS.
  rw [nakayamaTatePontryaginEquiv_deflationGenuine_naturality
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
    (cofinalResidualCocycleLayer fm W.obj)
    (cofinalNonposReducedQuot W.obj V.obj hVW)
    (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
    (isClassModule_fixedRep _ (Rep.quotientToInvariants C (W.obj : Subgroup G))
      (isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm)))
    (cofinalResidualCocycleLayer_isFundamental fm W.obj)
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
    (cofinalResidualCocycleLayer fm V.obj)
    (isClassModule_fixedRep _ (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
    (cofinalResidualCocycleLayer_isFundamental fm V.obj)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
    (cofinalNonposGenuineCoeffDescent A C V.obj W.obj hVW)
    (genuineCSlotCollapse C V.obj W.obj hVW)
    (genuineCoeffDescent_eq_genuinePhiOfPsi (cofinalNonposReducedQuot W.obj V.obj hVW)
      (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
      (genuineCSlotCollapse C V.obj W.obj hVW))
    -- `hgamma`: the degree-2 genuine fundamental-class inflation compatibility at `q̄`
    -- `RelativeInflation.tateInflation ∘ (compatible-pair transport of γ_W) = #ker q̄ • γ_V`
    -- (NEW mandatory hypothesis added upstream in `nakayamaTatePontryaginEquiv_`
    -- `deflationGenuine_naturality`, commit 8369db17c; it is NOT derivable from
    -- `hγ`/`hδ`/`ψ` because the fundamental class is pinned only up to a unit —
    -- but here both cocycles are the CANONICAL reciprocity-derived
    -- `cofinalResidualCocycleLayer`, so the relation holds with unit 1).  Deferred
    -- to the genuine-hgamma reconciliation task; see the module route note.
    -- Discharged (modulo the pure functoriality bridge `cofinalNonposGammaBridge`)
    -- by the reciprocity-canonical genuine ɣ-relation `cofinalNonposGenuineGammaRel`.
    (cofinalNonposGenuineGammaRel C fm V.obj W.obj hVW)
    i hi _]
  -- STEP 4: turn the RHS `tau2 f (f2_V z)` into the same A-side inflation dual form.
  rw [show (cofinalLayerCoeffEquiv
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants A (V.obj : Subgroup G)) (Rep.quotientToInvariants C (V.obj : Subgroup G))
        (fun u a => by
          have hu1 : (u : G ⧸ (V.obj : Subgroup G)) = 1 := by
            obtain ⟨g, hg, hgu⟩ := u.2
            rw [← hgu]
            exact (QuotientGroup.eq_one_iff g).mpr hg
          rw [hu1]; simp) i) z
      = cofinalNonposEL A i V z from rfl]
  rw [cofinalNonposASideTransportRecon A fm i hi f (cofinalNonposEL A i V z)]

end CFT.ClassFormations
