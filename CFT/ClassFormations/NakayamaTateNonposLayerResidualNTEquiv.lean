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

/-- **Invariants of a finite free `ℤ`-representation are free.**  `M^N` is finitely
generated (`module_finite_fixedRep`) and torsion-free (the scalar action is computed in
`M`), hence free.  Over `M.hV2`: Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` route is
over `AddCommGroup.toIntModule`, hence the `convert`.  Extracted from the proof of
`cofinalNonposLayerResidualNTEquiv_naturality` (same argument as the private
`module_free_fixedRep` of `CofinalLayerHomTNPosResidualNTNatural`). -/
private lemma module_free_fixedRep_nonpos {Γ : Type} [Group Γ] (M : Rep ℤ Γ)
    [Module.Finite ℤ M] [Module.Free ℤ M] (N : Subgroup Γ) [N.Normal] :
    Module.Free ℤ (Rep.quotientToInvariants M N) := by
  have : Module.Finite ℤ (Rep.quotientToInvariants M N) := module_finite_fixedRep M N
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

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Rep-level coefficient bridge** (STEP 3 crux of
`cofinalNonposLayerResidualNTEquiv_naturality`): the coefficient transport
`cofinalNonposCoeffTransport` followed by the internal-hom map along the C-side residual
reconciliation equals the `MonoidalClosed.pre` precomposition along the A-side one
(bifunctoriality of `Rep.ihom` + naturality of `MonoidalClosed.pre`).  Extracted from the
proof of `cofinalNonposLayerResidualNTEquiv_naturality`. -/
lemma cofinalNonposCoeffTransport_hom_comp_ihom_map (A C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    (hfixA : IsFixedBy A (W : Subgroup G)) (hfixC : IsFixedBy C (W : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    (cofinalNonposCoeffTransport A C V W hVW hfixA hfixC).hom
        ≫ (Rep.ihom (Rep.res (cofinalNonposReducedQuot W V hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))).map
          (residualCoeffReconIsoC C W V hVW hfixC).hom
      = (MonoidalClosed.pre (residualCoeffReconIsoA A W V hVW hfixA).hom).app
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := by
  -- The `ihom`/`MonoidalClosed.pre` naturality rewrite below matches the `Rep.res q̄` carriers
  -- only with the BUMP A.1 `respectTransparency.types` relaxation (removing it: the `erw`
  -- finds no occurrence of the `pre.naturality` pattern).
  set_option backward.isDefEq.respectTransparency.types false in
  rw [cofinalNonposCoeffTransport]
  simp only [Iso.trans_hom, Functor.mapIso_hom, ihomPreIso, Iso.symm_hom, Category.assoc,
    cofinalNonposReducedQuot]
  erw [← (MonoidalClosed.pre (residualCoeffReconIsoA A W V hVW hfixA).hom).naturality
      (residualCoeffReconIsoC C W V hVW hfixC).hom]
  rw [show (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).map
        (residualCoeffReconIsoC C W V hVW hfixC).inv
      = (ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).map
        (residualCoeffReconIsoC C W V hVW hfixC).inv from rfl]
  erw [← CategoryTheory.Functor.map_comp_assoc]
  rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

set_option maxHeartbeats 800000 in
-- The `maxHeartbeats` bump is needed because the STEP-1 `residualNakayamaTatePontryaginEquiv_eq`
-- unfolding and the STEP-2 `nakayamaTatePontryaginEquiv_deflation_naturality` rewrite both
-- `whnf`-reduce the `@[implicit_reducible]` def `cofinalNonposReducedQuot` inside the `Rep.res q̄`
-- doubly-fixed coefficient objects; the transport API (TRANSPORT-API.md) does not cover this
-- change-of-quotient deflation intertwining.  Classified slow (not a loop): fails at 400000
-- (`whnf` timeout, measured 2026-10), passes at 800000.
omit [TotallyDisconnectedSpace G] in
-- Long proof (≈155 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  The logic is two `residualNakayamaTatePontryaginEquiv_eq`
--   rewrites, the deflation-naturality rewrite (STEP 2), the A-side leg (STEP 4) and the
--   endgame chain of (A), `hcrux`, (B).  The bulk is (a) ≈45 lines of local instances
--   (normality, `Fintype`, `DecidableEq` on the double quotients, `Module.Finite/Free` on the
--   fixed layers): the statement's term-mode `letI`/`haveI` inline their values, so `intro`
--   brings none of them back and the explicit terms below need them again; (b) ≈40 lines of
--   fully explicit residual terms in the STEP-2 `rw` and the `set`s, which the unifier cannot
--   recover (port-source's heartbeat note).
-- * Extract / fix a construction?  Extracted: `module_free_fixedRep_nonpos` (invariants of a
--   finite free module are free, −45 lines, replacing the inline Noetherian/torsion-free
--   argument) and `cofinalNonposCoeffTransport_hom_comp_ihom_map` (the Rep-level bridge
--   `hbridgeRep`, −30 lines; it carries the only `respectTransparency.types` relaxation,
--   previously on this whole theorem).  What would shorten the rest is a bundled "residual
--   layer" structure carrying the double-fixed modules and their instances — a construction
--   change across the residual modules, out of scope for a port.
-- * Suboptimal or circular?  No: a direct rewrite chain through landed lemmas, no circularity.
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
      convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
    haveI hfinAV : Module.Finite ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))) using 2
      first | rfl | exact Subsingleton.elim _ _
    haveI hfinAW : Module.Finite ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))) using 2
      first | rfl | exact Subsingleton.elim _ _
    -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
    -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
    -- since Mathlib #44219).
    haveI hATF : IsAddTorsionFree ↑A :=
      Module.isTorsionFree_int_iff_isAddTorsionFree.mp
        (by
          convert (inferInstance : Module.IsTorsionFree ℤ A) using 2
          exact Subsingleton.elim _ _)
    haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
      ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
        (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
      Module.free_of_finite_type_torsion_free'
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
      Module.free_of_finite_type_torsion_free'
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
              (leOfHom ((trivializingProperty A).ι.map f)) W.property
                hfixC).toLinearEquiv.toAddEquiv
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
  have hDV : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
  let : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  let : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  let : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (V.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
  have : Finite (G ⧸ (W.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
  let : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Classical.decEq _
  let : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Classical.decEq _
  have hfinAV : Module.Finite ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
    module_finite_fixedRep A _
  have hfinAW : Module.Finite ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
    module_finite_fixedRep A _
  have hfreeAV : Module.Free ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
    module_free_fixedRep_nonpos A _
  have hfreeAW : Module.Free ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
    module_free_fixedRep_nonpos A _
  have hffV : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have hffW : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have hfrV : Module.Free ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := inferInstance
  have hfrW : Module.Free ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := inferInstance
  rw [residualNakayamaTatePontryaginEquiv_eq, residualNakayamaTatePontryaginEquiv_eq]
  -- STEP 2: apply the nonpos deflation naturality tool at `π = q̄`.
  have hgamma := cofinalNonposResidualHgamma C fm W.obj V.obj
    (leOfHom ((trivializingProperty A).ι.map f)) hfixC
  have hC' := residualResClassModule C fm W.obj V.obj
    ((trivializingProperty A).ι.map f) hfixC
  have hγ' := residualResFundamentalClass C fm W.obj V.obj
    ((trivializingProperty A).ι.map f) hfixC
  -- Respell `hγ'` with `cofinalNonposResCCoeffIso` (the slot's spelling) through the API
  -- lemma, rather than letting the kernel unfold both reconciliation isos.
  have hbrC :
      cofinalNonposResCCoeffIso C W.obj V.obj
          (leOfHom ((trivializingProperty A).ι.map f)) hfixC
        = residualCoeffReconIsoC C W.obj V.obj
          (leOfHom ((trivializingProperty A).ι.map f)) hfixC :=
    cofinalNonposResCoeffIso_eq_residualCoeffReconIso C W.obj V.obj _ hfixC
  rw [← hbrC] at hγ'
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
  -- `cofinalNonposReducedATransition` applied to the V-native residual equiv:
  -- STEP 4 rewrites the outer dual via `cofinalNonposASideLeg`, STEP 3 is the
  -- coefficient transport bridge ((B) class-module and (A) module transports, with
  -- the crux Hom-side `hbridgeRep`).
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
    rw [hφdef, hψdef, hbr, hbrA]
    exact cofinalNonposCoeffTransport_hom_comp_ihom_map A C V.obj W.obj _ W.property hfixC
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
