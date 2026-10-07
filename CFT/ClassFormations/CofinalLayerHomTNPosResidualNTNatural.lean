/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNPosResidualASideMatch
import CFT.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransportFactor
import CFT.ClassFormations.CofinalLayerHomTNPosResidualNTReconSpec
import CFT.ClassFormations.InflationForwardMorphismNTNat
import CFT.ClassFormations.ResidualNTAsideTransport
import CFT.ClassFormations.ResidualInflationHgamma
import CFT.ClassFormations.ResidualResClassInputs
import CFT.ClassFormations.ResidualNakayamaTatePontryagin

/-!
# Residual-clause deliverable lemma of the cofinal Hom-side positive-degree square

Deliverable of `class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-3-3`, the fully
assembled residual clause `-3-3` of the cofinal Hom-side positive-degree
naturality square (`i ≥ 2`).  It states the output-side (coordination-note
preferred) form consumed by the glue `-3-4`:

  `residual_K (Ttate (finiteHeartHomInflationMul qbar y))`
    `= cofinalHomSidePosLayerReducedATransition A i hi f (residual_U y)`

with `residual_• = residualNakayamaTatePontryaginEquiv` at the canonical residual
layer cocycle `cofinalResidualCocycleLayer fm •`, and
`Ttate = coeffTransportTateMor` (the **route-2 morphism** Tate-level coefficient
transport, carrying only `hAU` — no `IsFixedBy C U`), matching the coefficient
clause `-3-2-2`.

## Route 2 — change-of-group, no `IsFixedBy C U` (purely compositional)

The class module `C` is NOT trivialized on the cofinal subsystem (only `A^U = A`),
so `C^U ⊊ C^K` in general and the old iso reconciliation `residualCoeffReconIsoC`
(which needed `hfixC : IsFixedBy C U`) is false to build on.  This lemma therefore
carries only `hAU` and routes the C-side through the honest **forward morphism**
`residualCoeffReconMorphismC` (`-3-4-2-1`).

1. `residualNakayamaTatePontryaginEquiv_eq` rewrites both `residual_•` to
   `nakayamaTatePontryaginEquiv` over `Q_U`, `Q_K`.
2. `cofinalHomSidePosLayerResidualASideMatch` rewrites the A-side target
   transition to `pdlc.symm ∘ PontryaginDual.map (finiteHeartADeflationCMH qbar …)`.
3. Factor `Ttate = coeffTransportTateMor` (`coeffTransportTateMor_hom_factor`,
   `-3-4-2-2-2`) into the class-module **morphism** transport
   `classModuleTateHomMapMor (residualCoeffReconMorphismC …)` (over the `res qbar`
   A-module) followed by the A-module iso transport
   `coeffModuleTateHomMap (residualCoeffReconIsoA …).symm`; the A-module factor is
   moved out by `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality`.
4. The remaining class-module-morphism factor over `res qbar` is discharged by the
   route-2 change-of-group CORE primitive
   `nakayamaTatePontryaginEquiv_infMor_naturality` (`-3-4-2-1-1`): a COMBINED
   inflation + forward-morphism naturality that applies duality ONLY at the genuine
   class modules `C^U`, `C^K` (never at the non-class middle `res qbar C^U`), fed
   `homReducedQuot_surjective`, the two class-module/fundamental-class inputs at
   `C^U`/`C^K`, `φ = residualCoeffReconMorphismC`, and the COMBINED fundamental-class
   compatibility `hgamma = residualInflationForwardHgamma` (`(φ_* ∘ inf)(γ_U) =
   #ker qbar • γ_K`).  The morphism multiplicity `n = [U:K]` is ALREADY cancelled
   against `#ker qbar = [U:K]` inside the primitive, so the equality is on the nose.
   Because the A-side `pontryaginDualLayerCongr` dualiser is exactly the Pontryagin
   dual of `(tateCohomologyFunctor (2-i)).mapIso (residualCoeffReconIsoA …)`, the
   two sides coincide definitionally.

`ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.
-/

open CategoryTheory Rep Opposite CFT.ProfiniteCohomology
open CFT.TateNakayama (IsClassModule IsFundamentalClass tateClassOfCocycle)

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Invariants of a finite free `ℤ`-representation are free.**  `M^N` is finitely
generated (`module_finite_fixedRep`) and torsion-free (the scalar action is computed in
`M`), hence free.  Over `M.hV2`: Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` route is
over `AddCommGroup.toIntModule` (the default since Mathlib #44219), hence the `convert`s.
Extracted from the proof of `cofinalHomSidePosLayerResidualNTEquiv_naturality`. -/
private lemma module_free_fixedRep {Γ : Type} [Group Γ] (M : Rep ℤ Γ) [Module.Finite ℤ M]
    [Module.Free ℤ M] (N : Subgroup Γ) [N.Normal] :
    Module.Free ℤ (Rep.quotientToInvariants M N) := by
  have : Module.Finite ℤ (Rep.quotientToInvariants M N) := by
    convert module_finite_fixedRep M N using 2
  have hATF : IsAddTorsionFree ↑M :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ M) using 2; exact Subsingleton.elim _ _)
  have hTFM : Module.IsTorsionFree ℤ ↑M :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  have : Module.IsTorsionFree ℤ (Rep.quotientToInvariants M N) :=
    ⟨fun r hr x y h => Subtype.ext (hTFM.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  exact Module.free_of_finite_type_torsion_free'

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

set_option maxHeartbeats 400000 in
-- The fully explicit dependent terms (double-fixed residual coefficient modules, the reduced
-- quotient `q̄`, the two coefficient-reconciliation isos) make the final
-- `nakayamaTatePontryaginEquiv`/`PontryaginDual.map` unifications heavy. Measured on this text
-- (2026-10-02): fails at 150000 (`whnf` timeout), passes at the default 200000, so there is no
-- 25% headroom (TechDebt.md §12) and port-source's budget is kept.
omit [TotallyDisconnectedSpace G] in
/-- **Residual-clause deliverable** (`class-formations-…-3-3-3-3`).  The output-side
inflation/deflation-dual naturality of the residual Nakayama–Tate Pontryagin factor,
stated so the glue `-3-4` composes it after the coefficient clause `-3-2-2`. -/
-- blueprint.tex cf:nakayama-tate-profinite (residual clause of the cofinal Hom-side
--   positive-degree naturality square, `i ≥ 2`); tn:nakayama-tate (dual form)
-- Long proof (≈185 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  The logic is four rewrites (`hInflMor`, `hFac`, `hAside`, the
--   coefficient-iso naturality) and a closing `rfl`.  The bulk is (a) ≈30 lines of local instances
--   on the double quotients `(G ⧸ U) ⧸ U.map (mk' U)` that the statement's `letI`s inline and the
--   proof's explicit terms need again, and (b) ≈110 lines of fully explicit double-fixed
--   coefficient terms in `hInflMor` / `hFac` / `hAside` / the `show`: the unifier cannot recover
--   them (port-source's heartbeat note), so they cannot become `_`.
-- * Extract / fix a construction?  Extracted: `module_free_fixedRep` (the invariants-are-free
--   argument, −25 lines).  The remaining terms are single applications of landed lemmas
--   (`nakayamaTatePontryaginEquiv_infMor_naturality`, `coeffTransportTateMor_hom_factor`,
--   `cofinalHomSidePosLayerResidualASideMatch`); extracting them only moves the same term text
--   into new statements.  What would shorten it is a bundled "residual layer" structure carrying
--   the double-fixed modules and their instances — a construction change across the residual
--   modules, out of scope for a port.
-- * Suboptimal or circular?  No: a direct rewrite chain, no circular dependency.
theorem cofinalHomSidePosLayerResidualNTEquiv_naturality
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI hFU : Finite (G ⧸ (U.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
    haveI hFK : Finite (G ⧸ (K.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
    letI : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    letI : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Classical.decEq _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) := by
      -- `module_finite_fixedRep` is stated for `Rep k G`, hence over `AddCommGroup.toIntModule`
      convert module_finite_fixedRep A _ using 2
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (K.unop : Subgroup G)) := by
      -- `module_finite_fixedRep` is stated for `Rep k G`, hence over `AddCommGroup.toIntModule`
      convert module_finite_fixedRep A _ using 2
    -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
    -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
    -- since Mathlib #44219).
    haveI hATF : IsAddTorsionFree ↑A :=
      Module.isTorsionFree_int_iff_isAddTorsionFree.mp
        (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
    haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
      ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
        (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ
        (Rep.quotientToInvariants A
        (U.unop : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (K.unop : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ
        (Rep.quotientToInvariants A
        (K.unop : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    ∀ (y : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))))),
    residualNakayamaTatePontryaginEquiv
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))
        (Rep.quotientToInvariants A (K.unop : Subgroup G))
        (isClassModule_of_formationModule (formationModule_fixed (K.unop : Subgroup G) fm))
        (cofinalResidualCocycleLayer fm K.unop)
        (cofinalResidualCocycleLayer_isFundamental fm K.unop) i
        (Multiplicative.ofAdd
          ((coeffTransportTateMor A C U.unop K.unop (leOfHom f.unop) hAU i).hom
            (Multiplicative.toAdd
              (finiteHeartHomInflationMul
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                i hi y))))
      = cofinalHomSidePosLayerReducedATransition A i hi f
          (residualNakayamaTatePontryaginEquiv
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
            (Rep.quotientToInvariants A (U.unop : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm))
            (cofinalResidualCocycleLayer fm U.unop)
            (cofinalResidualCocycleLayer_isFundamental fm U.unop) i y) := by
  classical
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  have hFU : Finite (G ⧸ (U.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
  have hFK : Finite (G ⧸ (K.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
  let : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  have : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  let : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Classical.decEq _
  let : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Classical.decEq _
  have := module_free_fixedRep A (U.unop : Subgroup G)
  have := module_free_fixedRep A (K.unop : Subgroup G)
  have hfinAUN : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have hfinAKN : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) := inferInstance
  have : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) := inferInstance
  intro y
  -- Rewrite both residual equivs to `nakayamaTatePontryaginEquiv`.
  rw [residualNakayamaTatePontryaginEquiv_eq, residualNakayamaTatePontryaginEquiv_eq]
  -- Route-2 change-of-group CORE: the combined inflation + forward-morphism finite
  -- Nakayama–Tate Pontryagin naturality at `π = q̄`.  Duality is applied ONLY at the
  -- genuine class modules `C^U` (over `Q_U`) and `C^K` (over `Q_K`) — never at the
  -- non-class middle `res q̄ C^U` — and the morphism multiplicity `n = [U:K]` has
  -- ALREADY cancelled against the inflation tool's `#ker q̄ = [U:K]` inside the
  -- primitive (`invTop_infMor_eq`), so the equality is on the nose.  This replaces
  -- the old `inflation_naturality` + `classModuleIso_transport` pair, which needed
  -- the (false, for a genuine class module) hypothesis `IsClassModule (res q̄ C^U)`.
  have hInflMor := nakayamaTatePontryaginEquiv_infMor_naturality
    (C := Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
    (c := cofinalResidualCocycleLayer fm U.unop)
    (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
    (homReducedQuot_surjective U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
    (isClassModule_fixedRep ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
      (Rep.quotientToInvariants C (U.unop : Subgroup G))
      (isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm)))
    (cofinalResidualCocycleLayer_isFundamental fm U.unop)
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (K.unop : Subgroup G))
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))))
    (cofinalResidualCocycleLayer fm K.unop)
    (isClassModule_fixedRep ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))
      (Rep.quotientToInvariants C (K.unop : Subgroup G))
      (isClassModule_of_formationModule (formationModule_fixed (K.unop : Subgroup G) fm)))
    (cofinalResidualCocycleLayer_isFundamental fm K.unop)
    (residualCoeffReconMorphismC C U.unop K.unop (leOfHom f.unop))
    (residualInflationForwardHgamma C fm U.unop K.unop f.unop)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
    i hi y
  -- `Ttate` factorisation (class-module MORPHISM ∘ A-module ISO transport).
  have hFac := coeffTransportTateMor_hom_factor A C U.unop K.unop (leOfHom f.unop) hAU i hFK
    (Multiplicative.toAdd
        (finiteHeartHomInflationMul
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
        (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i hi y))
  -- A-side match on the target transition.
  have hAside :
      cofinalHomSidePosLayerReducedATransition A i hi f
          ((nakayamaTatePontryaginEquiv
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
          (cofinalResidualCocycleLayer fm U.unop)
          (isClassModule_fixedRep
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
          (Rep.quotientToInvariants C (U.unop : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm)))
          (cofinalResidualCocycleLayer_isFundamental fm U.unop)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i) y)
        = (pontryaginDualLayerCongr
            ((_root_.tateCohomologyFunctor (2 - i)).mapIso
            (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU))).symm
            (PontryaginDual.map (finiteHeartADeflationCMH
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (homReducedQuot_surjective U.unop K.unop U.unop K.unop (leOfHom f.unop)
            (leOfHom f.unop)) (Rep.quotientToInvariants
            (Rep.quotientToInvariants A (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i hi)
            ((nakayamaTatePontryaginEquiv
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            (cofinalResidualCocycleLayer fm U.unop)
            (isClassModule_fixedRep
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
            (Rep.quotientToInvariants C (U.unop : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm)))
            (cofinalResidualCocycleLayer_isFundamental fm U.unop)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i) y)) := by
    rw [cofinalHomSidePosLayerResidualASideMatch A i hi f hAU]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rfl
  -- Assemble the LHS: factor `Ttate`, apply the A-module iso naturality, then the
  -- combined inflation+forward-morphism naturality; both sides then coincide.
  rw [hAside,
    show Multiplicative.ofAdd
        ((coeffTransportTateMor A C U.unop K.unop (leOfHom f.unop) hAU i).hom
        (Multiplicative.toAdd
        (finiteHeartHomInflationMul
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
        (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i hi y)))
        = Multiplicative.ofAdd
            ((coeffModuleTateHomMap
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (K.unop : Subgroup G))
                ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))))
                (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU).symm i).hom
              (Multiplicative.toAdd
                  (Multiplicative.ofAdd
                  ((classModuleTateHomMapMor
                  (residualCoeffReconMorphismC C U.unop K.unop (leOfHom f.unop))
                  (Rep.res (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop)
                  (leOfHom f.unop)) (Rep.quotientToInvariants
                  (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))) i).hom
                  (Multiplicative.toAdd
                  (finiteHeartHomInflationMul
                  (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                  (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map
                  (QuotientGroup.mk' (U.unop : Subgroup G)))) i hi y))))))
      from by rw [toAdd_ofAdd]; exact congrArg Multiplicative.ofAdd hFac,
    nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (K.unop : Subgroup G))
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))))
        (cofinalResidualCocycleLayer fm K.unop)
        (isClassModule_fixedRep
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))
        (Rep.quotientToInvariants C (K.unop : Subgroup G))
        (isClassModule_of_formationModule (formationModule_fixed (K.unop : Subgroup G) fm)))
        (cofinalResidualCocycleLayer_isFundamental fm K.unop)
      (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU).symm i
          (Multiplicative.ofAdd
          ((classModuleTateHomMapMor (residualCoeffReconMorphismC C U.unop K.unop (leOfHom f.unop))
          (Rep.res (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))) i).hom
          (Multiplicative.toAdd
          (finiteHeartHomInflationMul
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
          (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) i hi y)))),
    hInflMor]
  -- Both sides are `PontryaginDual.map` of the same continuous hom on `nptRes z`.
  rfl

end CFT.ClassFormations
