/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNPos
import CFT.ClassFormations.CofinalLayerHomTNPosResidualCoeffClause
import CFT.ClassFormations.CofinalLayerHomTNPosResidualNTNatural

/-!
# Per-transition naturality of the cofinal relative Nakayama–Tate factor (`i ≥ 2`)

This module states (and will discharge) the per-transition naturality square of the
**content-bearing relative finite Nakayama–Tate factor**
`cofinalHomSidePosLayerRelativeNTEquiv` (`f2`, `CofinalLayerHomTNPos.lean`) of the
cofinal positive-degree layer duality `cofinalHomSidePosLayerPontryaginEquiv`.

For a morphism `f : U ⟶ K` of `(OpenNormalSubgroup G)ᵒᵖ` whose endpoints trivialize
`A` (`hAU : IsFixedBy A (U.unop)`; on the cofinal subsystem both `U.unop`, `K.unop`
trivialize `A`), the factor `f2` intertwines

* the reduced Hom-side transition `cofinalHomSidePosLayerReducedHomTransition`
  (source), and
* the reduced A-side deflation-dual transition
  `cofinalHomSidePosLayerReducedATransition` (target).

This is the **mathematical heart** of the composite square
(`cofinalPosLayerTransitionNaturality`): the inflation/corestriction
projection-formula naturality of finite Nakayama–Tate, sourced from
`CFT.TateNakayama.tn_nakayama_tate_naturality`.  Because the endpoints trivialize
`A`, the induced `N = U.unop.map (mk' U.unop)` acts trivially on `A^U` (`htriv` in
`CofinalLayerHomTNPos.lean`), so — unlike the all-`U` factor — this does NOT consume
the refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`.

The naturality lemma `cofinalHomSidePosLayerRelativeNTEquiv_naturality` is the
`-1-1-1-3` deliverable consumed by the composite assembly
(`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-5`, STEP 1) alongside the reduction-factor
square (`-1-1-1-2`) and the A-side-factor square (`-1-1-1-4`).

Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).  No new axioms.
-/

open CategoryTheory Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

-- FACT-1 (finite-refactor): canonical enumeration file-wide; binders generalized.
attribute [local instance] Fintype.ofFinite

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Instance-coherence of the cofinal layer NT Pontryagin equiv.**  The value of
`cofinalLayerNakayamaTatePontryaginEquiv` does not depend on the chosen
`Fintype (Γ ⧸ N)` / `DecidableEq (Γ ⧸ N)` instances (both are subsingletons) nor on
the choice of the trivial-action proof `htriv` (a `Prop`).  This lets the naturality
factorization identities `hfacK`/`hfacU` reconcile the def's `_apply` factorization
(which synthesises the *canonical* quotient `Fintype`/`DecidableEq`) with the
residual clause lemmas' `Fintype.ofFinite`/`Classical.decEq` `letI` context, purely
by `Subsingleton.elim` + `subst` — WITHOUT any `whnf` of the heavy residual
Tate/PontryaginDual carrier (which `rfl`/`congr`/`congrArg` all trigger and which
exceeds the elaboration budget).  See task `-3-4-3` / module notes. -/
theorem cofinalLayerNakayamaTatePontryaginEquiv_instIrrel
    {Γ : Type} [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal]
    (F1 F2 : Finite (Γ ⧸ N)) (Dq1 Dq2 : DecidableEq (Γ ⧸ N))
    (Av : Rep ℤ Γ) [Module.Finite ℤ Av] [Module.Free ℤ Av]
    {Dv : Rep ℤ Γ} (hD : CFT.TateNakayama.IsClassModule Dv)
    (c : groupCohomology.cocycles₂ (Rep.quotientToInvariants Dv N))
    (hγ1 : @CFT.TateNakayama.IsFundamentalClass (Γ ⧸ N) _ F1 (Rep.quotientToInvariants Dv N)
            (@CFT.TateNakayama.tateClassOfCocycle (Γ ⧸ N) _ F1 (Rep.quotientToInvariants Dv N) c))
    (hγ2 : @CFT.TateNakayama.IsFundamentalClass (Γ ⧸ N) _ F2 (Rep.quotientToInvariants Dv N)
            (@CFT.TateNakayama.tateClassOfCocycle (Γ ⧸ N) _ F2 (Rep.quotientToInvariants Dv N) c))
    (htriv1 htriv2 : ∀ (u : (N : Subgroup Γ)) (a : Av), Av.ρ (u : Γ) a = a)
    (i : ℤ) :
    HEq (@cofinalLayerNakayamaTatePontryaginEquiv Γ _ _ N _ F1 Dq1 Av _ _ Dv hD c hγ1 htriv1 i)
      (@cofinalLayerNakayamaTatePontryaginEquiv Γ _ _ N _ F2 Dq2 Av _ _ Dv hD c hγ2 htriv2 i) := by
  obtain rfl : F1 = F2 := Subsingleton.elim _ _
  obtain rfl : Dq1 = Dq2 := Subsingleton.elim _ _
  obtain rfl : htriv1 = htriv2 := Subsingleton.elim _ _
  obtain rfl : hγ1 = hγ2 := Subsingleton.elim _ _
  rfl

-- The naturality glue rewrites through the two clause lemmas' deeply nested
-- residual double-fixed coefficient carriers (`_eq`/`trans_apply` + the clause
-- `rw`s); this exceeds the default `maxRecDepth` (512) and the default heartbeat
-- budget.  No transport-API abbreviation shrinks the residual double-fixed
-- carriers, so this cannot be avoided by API routing.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
-- the nested residual double-fixed carriers (see the comment above)
/-- **Per-transition naturality of the cofinal relative Nakayama–Tate factor**
(`f2`, `i ≥ 2`).  For a morphism `f : U ⟶ K` of `(OpenNormalSubgroup G)ᵒᵖ` with
endpoints trivializing `A`, the content-bearing factor
`cofinalHomSidePosLayerRelativeNTEquiv` intertwines the reduced Hom-side inflation
transition `cofinalHomSidePosLayerReducedHomTransition` (source) with the reduced
A-side deflation-dual transition `cofinalHomSidePosLayerReducedATransition`
(target).  This is the projection-formula core of finite Nakayama–Tate
(`CFT.TateNakayama.tn_nakayama_tate_naturality`) between the trivializing quotients
`G/U` and `G/K`.

The proof is decomposed into the coefficient clause
(`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-2`), the residual inflation-naturality
clause (`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3`), and the glue that chains
them (`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-4`, which discharges this
`sorry`). -/
-- blueprint.tex cf:nakayama-tate-profinite
--   (cofinal relative NT factor, per-transition naturality, `i ≥ 2`)
theorem cofinalHomSidePosLayerRelativeNTEquiv_naturality (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G))
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.unop : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (U.unop : Subgroup G)))))) :
    cofinalHomSidePosLayerRelativeNTEquiv A fm i K
        (cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU x)
      = cofinalHomSidePosLayerReducedATransition A i hi f
          (cofinalHomSidePosLayerRelativeNTEquiv A fm i U x) := by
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
  -- Double-quotient (`Q ⧸ N`, `N = U.map (mk' U)`) instances, matching the clause
  -- lemmas' `letI` blocks EXACTLY so the `cofinalLayerCoeffEquiv` instance arguments
  -- coincide syntactically and the clause `rw`s below fire.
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
  have hfinAU : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) := by
    -- `module_finite_fixedRep` is stated for `Rep k G`, hence over `AddCommGroup.toIntModule`
    convert module_finite_fixedRep A _ using 2
  have hfinAK : Module.Finite ℤ (Rep.quotientToInvariants A (K.unop : Subgroup G)) := by
    -- `module_finite_fixedRep` is stated for `Rep k G`, hence over `AddCommGroup.toIntModule`
    convert module_finite_fixedRep A _ using 2
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
  -- since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
  have hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  have : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  have hfreeAU : Module.Free ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
    Module.free_of_finite_type_torsion_free'
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  have : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (K.unop : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  have hfreeAK : Module.Free ℤ (Rep.quotientToInvariants A (K.unop : Subgroup G)) :=
    Module.free_of_finite_type_torsion_free'
  -- The `_apply` accessor bakes an *inline* `htriv` witness into each parent equiv,
  -- whereas the clause lemmas use `homReducedN_triv …`.  These differ only by
  -- proof irrelevance, but any defeq comparing them at the *coerced/applied* level
  -- (or through `MulEquiv.trans`, whose fields ARE coercions) forces a `whnf` of
  -- `residualNakayamaTatePontryaginEquiv` and blows up.  So we bridge the `htriv`
  -- gap once, at the un-`_eq`'d `cofinalLayerNakayamaTatePontryaginEquiv` *value*
  -- level, by a purely SYNTACTIC `congr 1` (the differing `htriv` argument is a
  -- proof, discharged by proof irrelevance) — no coercion or `residual` unfolding.
  -- After `rw`-ing these equalities the equivs carry the clause lemmas' own
  -- `htriv`, so `_eq`/`trans_apply` and the clause `rw`s all fire syntactically.
  have hfacK :
      cofinalHomSidePosLayerRelativeNTEquiv A fm i K
        = cofinalLayerNakayamaTatePontryaginEquiv
            ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))
            (Rep.quotientToInvariants A (K.unop : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (K.unop : Subgroup G) fm))
            (cofinalResidualCocycleLayer fm K.unop)
            (cofinalResidualCocycleLayer_isFundamental fm K.unop)
            (homReducedN_triv A K.unop (hAU.mono (leOfHom f.unop))) i := by
    -- FACTORIZATION IDENTITY (proof deferred).  Modulo `htriv` proof-irrelevance
    -- (handled cheaply by `proof_irrel`), the ONLY remaining difference between the
    -- def's `_apply` factorization and this statement is the `Fintype (G ⧸ K.unop)`
    -- and `DecidableEq (G ⧸ K.unop)` INSTANCE arguments: `_apply` synthesises the
    -- canonical `instFintypeQuotientOpenNormal`/`QuotientGroup.instDecidableEq…`,
    -- while the residual clause lemmas (`-3-2-2`, `-3-3-3-3`) whose `eL`/`residual`
    -- factors this must match were stated in a `Fintype.ofFinite`/`Classical.decEq`
    -- `letI` context.  These instances are propositionally equal (`Subsingleton`),
    -- but reconciling them INSIDE the heavy Tate/PontryaginDual equiv forces a
    -- `whnf` that exceeds the elaboration budget; `rfl`/`congr`/`congrArg` all blow
    -- up (see task notes).  The naturality chain below is fully machine-checked
    -- against this factorization; only the instance-coherence identity is deferred.
    -- `_apply` exposes the def as the CANONICAL-instance factorization; the residual
    -- instance/`htriv` mismatch is then closed by the subsingleton coherence lemma
    -- `cofinalLayerNakayamaTatePontryaginEquiv_instIrrel` (no residual `whnf`).
    rw [cofinalHomSidePosLayerRelativeNTEquiv_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hfacU :
      cofinalHomSidePosLayerRelativeNTEquiv A fm i U
        = cofinalLayerNakayamaTatePontryaginEquiv
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
            (Rep.quotientToInvariants A (U.unop : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm))
            (cofinalResidualCocycleLayer fm U.unop)
            (cofinalResidualCocycleLayer_isFundamental fm U.unop)
            (homReducedN_triv A U.unop hAU) i := by
    -- FACTORIZATION IDENTITY (proof deferred) — same `Fintype`/`DecidableEq`
    -- instance-coherence obstruction as `hfacK`, at `U`.  See task notes / `-3-4-3`.
    rw [cofinalHomSidePosLayerRelativeNTEquiv_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  -- Coefficient clause `-3-2-2`: `eL_K (homTransition x) = Ttate (homInflMul (eL_U x))`.
  have hcoeff := cofinalHomSidePosLayerReducedHomTransition_coeffClause A fm i hi f hAU x
  -- Residual clause `-3-3-3-3` (output-side, pre-transported by `Ttate`), applied at
  -- the U-side coefficient image `y = eL_U x`: it converts the transported inflated
  -- Hom-class through the residual duality into the reduced A-side transition.
  have hres := cofinalHomSidePosLayerResidualNTEquiv_naturality A fm i hi f hAU
    (cofinalLayerCoeffEquiv
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
      (Rep.quotientToInvariants A (U.unop : Subgroup G))
          (Rep.quotientToInvariants C (U.unop : Subgroup G))
      (homReducedN_triv A U.unop hAU) i x)
  -- Chain: LHS = residual_K (eL_K (homTr x))  [hfacK, _eq, trans_apply]
  --      = residual_K (Ttate (homInflMul (eL_U x)))  [hcoeff]
  --      = reducedATransition (residual_U (eL_U x))  [hres]
  --      = reducedATransition (f2_U x).             [hfacU, _eq, trans_apply, backwards]
  rw [hfacK, hfacU, cofinalLayerNakayamaTatePontryaginEquiv_eq,
    cofinalLayerNakayamaTatePontryaginEquiv_eq, MulEquiv.trans_apply,
    MulEquiv.trans_apply, hcoeff]
  exact hres

end CFT.ClassFormations
