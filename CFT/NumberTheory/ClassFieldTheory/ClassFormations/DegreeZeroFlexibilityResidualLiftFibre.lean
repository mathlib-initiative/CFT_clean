/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilitySurjective

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the residual-lift coherent inverse system (deck-index fix)

Task `class-formations-residual-lift-fibre-coherence-fix` (redesign of the
residual-lift fibre system for `\label{cf:universal-norms-lc}`, degree-`0`
column).

## Why the earlier fixed-target-class fibre system was incoherent

An earlier scaffold fibred the residual lift over a **fixed** target class
`c ∈ A^G` via `fibreLiftSet c U`, gluing by the residual norm transition
`residualInvariantsTransition h = N_{U/V}`.  That system is mathematically
incoherent, off by the deck index `[U:V]`:

* the residual-invariants inverse system uses NORM transitions `N_{U/V}`;
* on a `G`-invariant underlying value `N_{U/V}` is multiplication by `[U:V]`
  (`layerNormTransition_coe_of_invariant`), and every `y ∈ (A(V))^{G/V}` has a
  `G`-invariant underlying value (`residualInvariantsToInvariants`);
* the comparison target `layerTateZero A U = A^G / N_{G/U}A^U` carries the
  IDENTITY-induced transition `tateZeroTransition = mapQ _ _ id`, so a fixed
  class `⟦c⟧` transports by the identity `⟦c⟧_V ↦ ⟦c⟧_U`.

Hence `φ_U (N_{U/V} y) = ⟦[U:V]•(y:A)⟧_U`, whereas coherence with a fixed `c`
would demand `⟦(y:A)⟧_U`; the comparison map `φ_U = residualToFullTateZero` is
NOT natural between the residual-invariants NORM system and the full-layer Tate
IDENTITY-projection system.  So `fibreLiftMap_mem` and the nonemptiness design of
`fibreLiftSet_nonempty` (both over a fixed `c`) were UNSOUND as scaffolded, and
`fibreLiftSet_nonempty` has since been DELETED (see the NOTE below).

## The coherent fix (option (a))

The correct target is **not** a fixed `c` but a *coherent* family
`z ∈ flexTateZeroLimit`, whose components live in the residual quotients
`layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))` and transport correctly under
`tateZeroSubTransition h = mapQ (residualInvariantsTransition h)` — the SAME norm
direction as the residual-invariants system.  This is exactly the already-working
`flexTateZeroFibreFunctor` (`DegreeZeroFlexibilityFibreSystem.lean`) and its König
assembly `flexTateZeroDiag_surjective` (`DegreeZeroFlexibilitySurjective.lean`).

Accordingly the residual lift is produced here by `residualLiftExists`, fibred
over a coherent `z ∈ flexTateZeroLimit` (via `flexTateZeroFibreSet z U`) and
discharged by reusing `flexTateZeroDiag_surjective` — **no `sorry`**.

**WARNING (scope, not crux-free).** `residualLiftExists` lifts a *coherent*
`z ∈ flexTateZeroLimit`; it does NOT by itself discharge obstruction (II),
which asks for a lift of an arbitrary FIXED `c ∈ A^G`.  The only currently
available bridge `c ↦ z` is `flexTateZeroLimitEquiv` /
`flexTateZeroLimitQuotEquiv` (`DegreeZeroFlexibilityCompare.lean`), and that
equivalence is built from `residualQuotToUniversal`, which is itself
`sorry -- proof: class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2` — the ancestor
obligation this subtree exists to discharge.  So the fixed-`c` recovery through
that route is CIRCULAR and must not be used to claim obstruction (II) solved.
The per-layer surjectivity of `φ_U = residualToFullTateZero` (equivalently
nonemptiness of a fixed-`c` fibre `fibreLiftSet c U`) is **FALSE** for
level-compact `A` — NOT open: `φ_U` surjective ⟺ `β = residualToFullTateZeroBeta U = 0`,
and `β ≠ 0` in general (counterexample `G = ℤ/4`; see the NOTE below and the
notes of task ...-2-3-2-1-2-2-1-2-1).  Do NOT reintroduce it.  The genuine
(true) remaining content of obstruction (II) is right-exactness at the LIMIT
`varprojlim_U`, tracked by the open task ...-2-3-2-1-2-5.

## Retained unconditional ingredients

The numerator-level ingredients `continuous_residualInvariantsToInvariants` and
`fibreLiftSet_isClosed` are unconditionally faithful (they concern the
well-defined *set* `fibreLiftSet c U ⊆ (A(U))^{G/U}` and its topology, not the
incoherent gluing) and are retained for downstream use.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)

/-! ## Retained numerator-level ingredients (unconditionally faithful) -/

/-- **Continuity of the residual inclusion** `residualInvariantsToInvariants U :
(A(U))^{G/U} → A^G` from the residual-invariants topology
`flexResidualInvariantsTopology` to the compact `invariantsTopology` on `A^G`.
Both topologies are induced from underlying coefficient layers, and the map is on
underlying values the composite of the two `Subtype.val` inclusions
`(A(U))^{G/U} ↪ A(U) ↪ A^U`; the value lands `G`-invariantly, so it factors
through the continuous closed embedding `incl : A^⊤ ↪ A^U` (`sigmaMap A 1`),
whose inducing property transfers continuity into `A^U` back to continuity into
`A^⊤ ≅ A^G` (`invariantsTopology`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual lift, residual inclusion continuous)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: continuity into `A^G` is pulled back along the closed
--   embedding `A^⊤ ↪ A^U` (`IsInducing.continuous_iff`), which needs its continuity,
--   injectivity and the compact/T2 instances, plus five topology `let`s.
-- * General lemma to extract, or a construction to fix?  None beyond Mathlib's
--   `Continuous.isClosedEmbedding`; the composite identity `hcomp` now goes through the API
--   lemma `residualInvariantsToInvariants_coe`.
-- * Strategy suboptimal or circular?  Neither.
theorem continuous_residualInvariantsToInvariants (U : OpenNormalSubgroup G) :
    @Continuous _ _ (flexResidualInvariantsTopology hlc F U) (invariantsTopology hlc)
      ⇑(F.residualInvariantsToInvariants U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  let tCoeff : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  let tAmbU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  let tTop : TopologicalSpace ↥(invSub A (⊤ : OpenSubgroup G)) :=
    hlc.topology (⊤ : OpenSubgroup G)
  -- `invariantsTopology` is induced by `invariantsEquivTop`; reduce to `A^⊤`.
  refine continuous_induced_rng.mpr ?_
  -- the continuous closed embedding `incl : A^⊤ ↪ A^U`, action of `1`
  have hincl : ∀ v : G, v ∈ U.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ (⊤ : OpenSubgroup G) := fun v _ => Subgroup.mem_top _
  set incl : invSub A (⊤ : OpenSubgroup G) →ₗ[k] invSub A U.toOpenSubgroup :=
    sigmaMap A (1 : G) hincl with hincl_def
  have hincl_cont : @Continuous _ _ tTop tAmbU incl :=
    hlc.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hincl
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (Subtype.val) hab
    simpa [hincl_def, sigmaMap_apply] using this
  have : @T2Space _ tAmbU := hlc.t2Space U.toOpenSubgroup
  have : @CompactSpace _ tTop := hlc.compactSpace (⊤ : OpenSubgroup G)
  have hincl_emb : @Topology.IsInducing _ _ tTop tAmbU incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding.toIsInducing
  -- reduce continuity into `A^⊤` to continuity into `A^U`
  rw [hincl_emb.continuous_iff]
  -- the composite `incl ∘ invariantsEquivTop ∘ resid` is `Subtype.val ∘ Subtype.val`
  have hcomp : (⇑incl ∘ (⇑(invariantsEquivTop A) ∘ ⇑(F.residualInvariantsToInvariants U)))
      = (Subtype.val : ↥(F.residualRep U) → Rep.quotientToInvariants A U.toSubgroup)
          ∘ (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U)) := by
    funext y
    apply Subtype.ext
    simp only [Function.comp_apply, hincl_def, sigmaMap_apply, map_one, Module.End.one_apply,
      invariantsEquivTop, LinearEquiv.coe_ofEq_apply, residualInvariantsToInvariants_coe]
  change @Continuous _ _ tI tAmbU
    (⇑incl ∘ (⇑(invariantsEquivTop A) ∘ ⇑(F.residualInvariantsToInvariants U)))
  rw [hcomp]
  have hval1 : @Continuous _ _ tI tCoeff
      (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U)) :=
    @continuous_induced_dom _ _ _ tCoeff
  have hval2 : @Continuous _ _ tCoeff tAmbU
      (Subtype.val : ↥(F.residualRep U) → Rep.quotientToInvariants A U.toSubgroup) :=
    @continuous_induced_dom _ _ _ tAmbU
  exact hval2.comp hval1

/-- **Fibre closedness.** Each residual-lift fibre `fibreLiftSet c U` is closed for
the residual-invariants level-compact topology `flexResidualInvariantsTopology`.
It is the preimage, under the continuous residual inclusion
`residualInvariantsToInvariants` (`continuous_residualInvariantsToInvariants`), of
the closed coset `{z | z - c ∈ N_{G/U}A^U}` — the translate by `c` of the closed
denominator `(normImage A U).comap (invariants A.ρ).subtype`
(`tateZeroDenom_isClosed`), closed because `A^G` is a topological additive group
(`invariants_topologicalAddGroup`).  (This concerns only the well-defined *set*
`fibreLiftSet c U`; it is independent of the incoherent fixed-`c` gluing.) -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual lift, fibre closed)
theorem fibreLiftSet_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (c : invariants A.ρ) (U : OpenNormalSubgroup G) :
    @IsClosed _ (flexResidualInvariantsTopology hlc F U) (F.fibreLiftSet c U) := by
  -- `hcl` is part of `port-source`'s statement but unused by the proof (TechDebt.md Part II §21:
  -- binder names are statement text, so it is kept and consumed here).
  have _ := hcl
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  let tInv : TopologicalSpace (invariants A.ρ) := invariantsTopology hlc
  have : @IsTopologicalAddGroup _ tInv _ := invariants_topologicalAddGroup hlc
  -- the closed denominator `N_{G/U}A^U`, translated by `c`
  have hdenom : @IsClosed _ tInv
      (SetLike.coe ((normImage A U).comap (invariants A.ρ).subtype)) :=
    tateZeroDenom_isClosed hlc U
  have hsub : @Continuous _ _ tInv tInv (fun z : invariants A.ρ => z - c) :=
    continuous_sub_right c
  have hcoset : @IsClosed _ tInv
      {z : invariants A.ρ | z - c ∈ (normImage A U).comap (invariants A.ρ).subtype} :=
    hdenom.preimage hsub
  -- `fibreLiftSet c U` is the preimage of the coset under the residual inclusion
  have hset : F.fibreLiftSet c U
      = ⇑(F.residualInvariantsToInvariants U) ⁻¹'
        {z : invariants A.ρ | z - c ∈ (normImage A U).comap (invariants A.ρ).subtype} := by
    ext y
    rw [F.mem_fibreLiftSet, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hset]
  exact hcoset.preimage (F.continuous_residualInvariantsToInvariants hlc U)

-- blueprint.tex cf:universal-norms-lc (degree-0 residual lift, per-layer fibre nonempty)
-- NOTE (negative result, task ...-2-3-2-1-2-2-1-2-1): the fixed-`c` per-layer
-- fibre-nonemptiness statement
--   `fibreLiftSet_nonempty (c : A^G) (U) : (F.fibreLiftSet c U).Nonempty`
-- was DELETED here.  Via `mem_fibreLiftSet` it is provably equivalent to the
-- per-layer surjectivity of `φ_U = residualToFullTateZero U`, i.e. to the
-- (now deleted) `residualToFullTateZero_surjective`, which is FALSE for
-- level-compact `A`: `φ_U` surjective ⟺ `β = residualToFullTateZeroBeta U = 0`,
-- and `β ≠ 0` in general (counterexample `G = ℤ/4`, `U` index 2, `A` = trivial
-- `ℤ/2` ⇒ `A(U) = 0`, `Q = ℤ/2`, `Ĥ⁰(Γ,Q) = ℤ/2`, `β⟦1⟧ ≠ 0`; see the notes of
-- task ...-2-3-2-1-2-2-1-2).  Do NOT reintroduce it as a hypothesis or a
-- `sorry`d lemma — it is false.  The genuine (true) content is right-exactness
-- at the LIMIT `varprojlim_U`, tracked by the open task ...-2-3-2-1-2-5.

/-! ## The coherent residual lift via the coherent-`z` fibre system

The redesigned residual lift is fibred over a coherent target family
`z ∈ flexTateZeroLimit` (fibre `flexTateZeroFibreSet z U`), which transports under
the SAME norm direction as the residual-invariants system, so the fibre system is
coherent.  Its König gluing is already fully machine-checked as
`flexTateZeroDiag_surjective`; the statement below packages that output in the
per-fibre form. -/

/-- **Existence of a coherent residual lift of a coherent target family.**  For a
coherent `z ∈ flexTateZeroLimit`, there is a coherent residual-invariants family
`x ∈ residualInvariantsLimit` whose `U`-component lies in the (coherent) fibre
`flexTateZeroFibreSet z U` for every `U`.  This is the deck-index-corrected
replacement for the earlier incoherent fixed-`c` `residualLiftExists`: instead of
fibring over a fixed class `c ∈ A^G` (which fails coherence off by `[U:V]`), we
fibre over the coherent family `z`, whose components transport by the same norm
transitions as the residual-invariants system.  Machine-checked via
`flexTateZeroDiag_surjective` — no `sorry`.

NOTE: this lifts a *coherent* `z`, NOT an arbitrary fixed `c ∈ A^G`.  The only
available `c ↦ z` bridge (`flexTateZeroLimitEquiv` in
`DegreeZeroFlexibilityCompare.lean`) is built from `residualQuotToUniversal`,
still `sorry -- proof: class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2`; using it
here would be circular, so obstruction (II) (fixed-`c` fibre nonemptiness /
per-layer `φ_U` surjectivity) is NOT discharged by this lemma. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual lift, coherent lift, deck-index fix)
theorem residualLiftExists
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (z : F.flexTateZeroLimit) :
    ∃ x : F.residualInvariantsLimit,
      ∀ U : OpenNormalSubgroup G,
        x.val (OrderDual.toDual U) ∈ F.flexTateZeroFibreSet z U := by
  -- the coherent-`z` fibre system's König output: a preimage of `z` under
  -- the componentwise-`mk` comparison `flexTateZeroDiag`
  obtain ⟨x, hx⟩ := F.flexTateZeroDiag_surjective hlc hcl z
  -- membership in the coherent fibre is exactly `mk (x_U) = z_U`
  refine ⟨x, fun U => (F.mem_flexTateZeroFibreSet).mpr ?_⟩
  simp only [flexTateZeroTargetComp]
  have hval := congrFun (congrArg Subtype.val hx) (OrderDual.toDual U)
  rw [flexTateZeroDiag_val_apply] at hval
  exact hval

end FlexibleFamily

end ClassFieldTheory
