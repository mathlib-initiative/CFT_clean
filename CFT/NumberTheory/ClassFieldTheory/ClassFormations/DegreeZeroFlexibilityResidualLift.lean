/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityCompareAlg


/-!
# Part 9: the residual-lift numerator inclusion `(A(U))^{G/U} ↪ A^G`

Task `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-1` (the residual-lifting map
crux of `\label{cf:universal-norms-lc}`, degree-`0` column).

The end goal of this task chain is the limit-level lifting map

  `residualLiftDiag (hA : IsLevelCompact A) :`
  `    invariants A.ρ →+ (F.residualInvariantsLimit ⧸ F.residualDenomLimit)`.

That map has **no closed layerwise formula** (all four layerwise/top-projection
routes are recorded dead in the parent task's notes) and must be assembled at the
limit level via a fresh fibre inverse system fibred over a fixed target class
`c ∈ A^G`, mirroring `flexTateZeroFibreFunctor`
(`DegreeZeroFlexibilityFibreSystem.lean`).  The **fibre-set condition** to be
pinned there compares a residual-invariant representative `y ∈ (A(U))^{G/U}`
against the target class `c` inside the full-layer degree-`0` group
`layerTateZero A U = A^G / N_{G/U}A^U`.

This module supplies the *numerator-level* building block that this comparison
needs and that is **unconditionally faithful** (no well-definedness / nonemptiness
crux): the natural inclusion of the residual invariants into `A^G`,

  `residualInvariantsToInvariants F U : (F.residualRep U).ρ.invariants →ₗ[k]
    invariants A.ρ`,

together with the fact that it carries the residual norm submodule
`N_{G/U}(A(U)) = normSubmodule (F.residualRep U)` into the full-layer norm image
`N_{G/U}A^U = normImage A U` (pulled back to `A^G`).  It is the general-`U`
generalisation of the `⊤`-component projection `residualInvariantsLimitTop`
(`DegreeZeroFlexibilityCompareAlg.lean`).

## Main definitions / results

* `FlexibleFamily.residualInvariantsToInvariants F U` — the inclusion
  `(A(U))^{G/U} = A(U) ∩ A^G ↪ A^G`; a residual-invariant element is already
  `G`-invariant (it is `U`-fixed and `G/U`-invariant).
* `FlexibleFamily.residualInvariantsToInvariants_coe` — its underlying value is
  the ambient coercion `y ↦ (y : A)`.
* `FlexibleFamily.residualInvariantsToInvariants_mem_normImage` — a residual-norm
  element `N_{G/U}(A(U))` is carried into the full-layer norm image
  `N_{G/U}A^U = normImage A U`.

## Remaining crux (deferred, same task)

Defining `residualLiftDiag` itself, and proving its well-definedness, still
requires: (I) the limit-level well-definedness lemma (the difference of two
coherent lifts of `c` lies in `residualDenomLimit`, which is *not* a layerwise
fact — see parent notes obstruction (I)); and (II) nonemptiness of the lifting
fibres for large `U`.  Those are recorded in the task's `notes:` and are the open
part of this task.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- **The residual-invariants inclusion into `A^G`** at layer `U`:
`(A(U))^{G/U} = A(U) ∩ A^G ↪ A^G`.  A residual-invariant element `y` is `U`-fixed
(it lives in `A^U = Rep.quotientToInvariants A U`) and `G/U`-invariant, hence `G`-invariant.
General-`U` generalisation of the `⊤`-component projection
`residualInvariantsLimitTop`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `(A(U))^{G/U} ↪ A^G`)
@[implicit_reducible]
noncomputable def residualInvariantsToInvariants (U : OpenNormalSubgroup G) :
    (F.residualRep U).ρ.invariants →ₗ[k] invariants A.ρ :=
  LinearMap.codRestrict (invariants A.ρ)
    { toFun := fun y => ((y.val.val : Rep.quotientToInvariants A U.toSubgroup) : A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun y => by
      rw [Representation.mem_invariants]
      intro g
      -- `y` is `G/U`-invariant, so `(residualRep U).ρ ⟦g⟧ y = y`.
      have hinv := (Representation.mem_invariants (F.residualRep U).ρ y.val).mp y.property
        (QuotientGroup.mk g)
      have hv := congrArg
        (fun z : F.residualRep U => ((z.val : Rep.quotientToInvariants A U.toSubgroup) : A)) hinv
      simp only at hv
      rw [F.residualRep_ρ_coe, fixedRep_ρ_mk_coe] at hv
      exact hv)

@[simp]
theorem residualInvariantsToInvariants_coe (U : OpenNormalSubgroup G)
    (y : (F.residualRep U).ρ.invariants) :
    ((F.residualInvariantsToInvariants U y : invariants A.ρ) : A)
      = ((y.val.val : Rep.quotientToInvariants A U.toSubgroup) : A) :=
  rfl

/-- **The residual inclusion carries the residual norm submodule into the
full-layer norm image.**  A residual-norm element `N_{G/U}(A(U)) =
normSubmodule (F.residualRep U)` maps under `residualInvariantsToInvariants` into
`(normImage A U).comap (invariants A.ρ).subtype`, i.e. its ambient value is a
full-layer norm `N_{G/U}A^U = normImage A U`.  On a norm generator
`N_{G/U}(w)` (`w ∈ A(U)`) the underlying value is `layerNorm A U (w : A^U)`
(`residualRep_norm_coe`), manifestly in `range (layerNorm A U)`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `N_{G/U}(A(U)) ⊆ N_{G/U}A^U`)
theorem residualInvariantsToInvariants_mem_normImage (U : OpenNormalSubgroup G) :
    (normSubmodule (F.residualRep U)).map (F.residualInvariantsToInvariants U)
      ≤ (normImage A U).comap (invariants A.ρ).subtype := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨w, rfl⟩ := hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, normImage, Submodule.mem_map]
  refine ⟨layerNorm A U (w.val : Rep.quotientToInvariants A U.toSubgroup),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [Submodule.subtype_apply, residualInvariantsToInvariants_coe,
    residualTateNormToInvariants_coe, residualRep_norm_coe]

/-- **The residual-to-full comparison map** `φ_U`
`layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))  →  layerTateZero A U =
A^G / N_{G/U}A^U`, induced on quotients by the numerator inclusion
`residualInvariantsToInvariants` (which carries the residual norm submodule into
the full-layer norm image by `residualInvariantsToInvariants_mem_normImage`).

This is the natural comparison that links a layer-`U` residual class to a class of
`c ∈ A^G`; it is the machine-checked, unconditionally-faithful ingredient of the
fibre-set condition `fibreLiftSet c U` needed for the (still-open) crux
`residualLiftDiag`.  Well-definedness / nonemptiness of the fibres (obstructions
(I),(II) in the task notes) are *not* needed to state `φ_U` itself. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `φ_U : Θ⁰(G/U,A(U)) → Θ⁰(G/U,A^U)`)
noncomputable def residualToFullTateZero (U : OpenNormalSubgroup G) :
    F.layerTateZeroSub U →ₗ[k] layerTateZero A U :=
  Submodule.mapQ (ContinuousCohomology.normSubmodule (F.residualRep U))
    ((normImage A U).comap (invariants A.ρ).subtype)
    (F.residualInvariantsToInvariants U)
    (Submodule.map_le_iff_le_comap.mp (F.residualInvariantsToInvariants_mem_normImage U))

/-- Underlying formula for `φ_U` on a class: `φ_U ⟦y⟧ = ⟦(y : A)⟧`. -/
@[simp]
theorem residualToFullTateZero_mk (U : OpenNormalSubgroup G)
    (y : (F.residualRep U).ρ.invariants) :
    F.residualToFullTateZero U (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (F.residualInvariantsToInvariants U y) :=
  Submodule.mapQ_apply _ _ _ y

/-- **The residual-lift fibre set at layer `U`** over a target class `c ∈ A^G`:
the residual-invariant representatives `y ∈ (A(U))^{G/U}` whose comparison class
`φ_U ⟦y⟧` equals the class of `c` in `layerTateZero A U = A^G / N_{G/U}A^U`.  This
is the per-`U` fibre condition that the (still-open) crux `residualLiftDiag` will
glue into a coherent family via a König/fibre inverse system, mirroring
`flexTateZeroFibreFunctor` but fibred over the *target class* `c` rather than over
a `z ∈ flexTateZeroLimit`.  The set is unconditionally faithful (it is *stated*
without resolving obstructions (I),(II)); those obstructions concern whether the
family of these sets is coherent/nonempty and are the open part of the task. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, residual-lift fibre over c)
def fibreLiftSet (c : invariants A.ρ) (U : OpenNormalSubgroup G) :
    Set ((F.residualRep U).ρ.invariants) :=
  {y | F.residualToFullTateZero U (Submodule.Quotient.mk y) = Submodule.Quotient.mk c}

/-- Membership in `fibreLiftSet`: `y` lifts `c` at layer `U` iff the ambient
difference `(y : A) - c` is a full-layer norm `N_{G/U}A^U`. -/
theorem mem_fibreLiftSet {c : invariants A.ρ} {U : OpenNormalSubgroup G}
    {y : (F.residualRep U).ρ.invariants} :
    y ∈ F.fibreLiftSet c U ↔
      F.residualInvariantsToInvariants U y - c
        ∈ (normImage A U).comap (invariants A.ρ).subtype := by
  rw [fibreLiftSet, Set.mem_ofPred_eq, residualToFullTateZero_mk,
    Submodule.Quotient.eq]

-- **Obstruction (I): limit-level well-definedness of the residual lift** is
-- `residualDenomLimit_of_residualToFullTateZero_eq_zero`, proved in
-- `CFT/ClassFormations/DegreeZeroFlexibilityResidualLiftWellDefFibre.lean` (it
-- consumes the ambient norm-witness König fibre apparatus defined there, so it
-- lives downstream of this file to respect the import direction).
-- blueprint.tex cf:universal-norms-lc (degree-0 column, residual-lift well-definedness (I))

/-- **The residual quotient `G/U`-module** `Q = A^U/A(U)`.  The flexible submodule
`A(U) = F.sub U ⊆ A^U = Rep.quotientToInvariants A U` is `G/U`-invariant (`F.sub_le_comap`), so the
`G/U`-action on `A^U` descends to the quotient module `A^U/A(U)` via
`Representation.quotient`.  Third term of the short exact sequence of
`Γ = G/U`-modules `0 → A(U) → A^U → Q → 0`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `Q = A^U/A(U)`)
-- `@[implicit_reducible]`: `Rep.of` Mathlib's `Representation.quotient` of the known
-- `A^U` by the known `F.sub U`, a transparent wrapper.
@[implicit_reducible]
noncomputable def residualQuotRep (U : OpenNormalSubgroup G) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.of (Representation.quotient (Rep.quotientToInvariants A U.toSubgroup).ρ (F.sub U)
    (F.sub_le_comap U))

/-- The residual quotient action on a class `⟦x⟧` (`x ∈ A^U`) is `⟦ρ_{A^U} g x⟧`;
the quotient projection `A^U ↠ Q` is `Γ`-equivariant. -/
@[simp]
theorem residualQuotRep_ρ_mk (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup)
    (x : Rep.quotientToInvariants A U.toSubgroup) :
    (F.residualQuotRep U).ρ g (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk ((Rep.quotientToInvariants A U.toSubgroup).ρ g x) :=
  rfl

/-- The `k`-linear inclusion `A^G = invariants A.ρ ↪ A^U = Rep.quotientToInvariants A U`: a
`G`-invariant vector is in particular `U`-invariant. -/
noncomputable def invariantsToFixed (A : Rep k G) (U : OpenNormalSubgroup G) :
    invariants A.ρ →ₗ[k] Rep.quotientToInvariants A U.toSubgroup :=
  (invariants A.ρ).subtype.codRestrict (invariants (A.ρ.comp U.toSubgroup.subtype))
    (fun c => by
      rw [mem_invariants]
      intro s
      exact (mem_invariants A.ρ c.val).mp c.property (s : G))

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem invariantsToFixed_coe (U : OpenNormalSubgroup G) (c : invariants A.ρ) :
    ((invariantsToFixed A U c : Rep.quotientToInvariants A U.toSubgroup) : A) = (c : A) :=
  rfl

/-- **The degree-`0` numerator projection `A^G → Q^Γ`.**  A class `c ∈ A^G`,
viewed in `A^U` (`invariantsToFixed`) and projected to `Q = A^U/A(U)`, is
`Γ`-invariant because `c` is `G`-invariant.  This is the numerator of the
boundary map `β` induced by `A^U ↠ Q`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, numerator `A^G → Q^Γ`)
noncomputable def residualQuotInvariantsMap (U : OpenNormalSubgroup G) :
    invariants A.ρ →ₗ[k] (F.residualQuotRep U).ρ.invariants :=
  LinearMap.codRestrict _
    ({ toFun := fun c =>
         (Submodule.Quotient.mk (invariantsToFixed A U c) : F.residualQuotRep U)
       map_add' := fun c d => by rw [map_add]; rfl
       map_smul' := fun r c => by rw [map_smul]; rfl } :
      invariants A.ρ →ₗ[k] F.residualQuotRep U)
    (fun c => by
      rw [mem_invariants]
      intro g
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
      change (F.residualQuotRep U).ρ (QuotientGroup.mk g')
          (Submodule.Quotient.mk (invariantsToFixed A U c)) = _
      rw [residualQuotRep_ρ_mk]
      congr 1
      apply Subtype.ext
      rw [fixedRep_ρ_mk_coe, invariantsToFixed_coe]
      exact (mem_invariants A.ρ c.val).mp c.property g')

@[simp]
theorem residualQuotInvariantsMap_coe (U : OpenNormalSubgroup G) (c : invariants A.ρ) :
    (F.residualQuotInvariantsMap U c : F.residualQuotRep U)
      = Submodule.Quotient.mk (invariantsToFixed A U c) :=
  rfl

/-- **The finite-group norm commutes with the quotient projection `A^U ↠ Q`.**
Because `A^U ↠ Q` is `Γ`-equivariant, `N_Γ ⟨w⟧ = ⟨N_Γ w⟧`. -/
theorem residualQuotRep_norm_mk (U : OpenNormalSubgroup G)
    (w : Rep.quotientToInvariants A U.toSubgroup) :
    Representation.norm (F.residualQuotRep U).ρ (Submodule.Quotient.mk w)
      = Submodule.Quotient.mk
          (Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ w) := by
  rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
  conv_rhs => rw [← Submodule.mkQ_apply, Representation.norm, LinearMap.coe_sum,
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Submodule.mkQ_apply]
  exact residualQuotRep_ρ_mk F U g w

/-- **The numerator projection carries the full-layer norm image into the norm
submodule of `Q`.**  For `c = N_{G/U}A^U` a full-layer norm, its image in `Q^Γ`
is `N_Γ` of the class `⟦w⟧ ∈ Q`, because the quotient projection `A^U ↠ Q` is
`Γ`-equivariant and hence commutes with the finite-group norm `N_Γ`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `N_{G/U}A^U ↦ N_Γ Q`)
theorem residualQuotInvariantsMap_normImage_le (U : OpenNormalSubgroup G) :
    ((normImage A U).comap (invariants A.ρ).subtype).map (F.residualQuotInvariantsMap U)
      ≤ ContinuousCohomology.normSubmodule (F.residualQuotRep U) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply, normImage,
    Submodule.mem_map] at hc
  obtain ⟨v, hv, hvc⟩ := hc
  obtain ⟨w, rfl⟩ := hv
  -- The numerator projection of `N_{G/U}(w)` is `N_Γ ⟦w⟧`.
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  apply Subtype.ext
  change Representation.norm (F.residualQuotRep U).ρ (Submodule.Quotient.mk w)
    = (F.residualQuotInvariantsMap U c : F.residualQuotRep U)
  rw [residualQuotRep_norm_mk, residualQuotInvariantsMap_coe]
  -- `⟦N_Γ w⟧ = ⟦c⟧` since `N_Γ w = layerNorm A U w` has value `c` (`hvc`).
  congr 1
  apply Subtype.ext
  rw [invariantsToFixed_coe, ← hvc]
  rfl

/-- **The degree-`0` boundary/projection map** `β : layerTateZero A U → Ĥ⁰(Γ,Q)`
induced by the quotient projection `A^U ↠ Q`, where
`Ĥ⁰(Γ,Q) = Q^Γ / N_Γ Q = (residualQuotRep U).ρ.invariants ⧸ normSubmodule (residualQuotRep U)`
is the finite-group degree-`0` Tate group of `Q` (`\label{foundations:tate-def}`).
Second map of the degree-`0` Tate exact segment
`Ĥ⁰(Γ,A(U)) --φ_U--> Ĥ⁰(Γ,A^U) --β--> Ĥ⁰(Γ,Q)`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, boundary `β`)
noncomputable def residualToFullTateZeroBeta (U : OpenNormalSubgroup G) :
    layerTateZero A U →ₗ[k]
      (F.residualQuotRep U).ρ.invariants
        ⧸ ContinuousCohomology.normSubmodule (F.residualQuotRep U) :=
  Submodule.mapQ ((normImage A U).comap (invariants A.ρ).subtype)
    (ContinuousCohomology.normSubmodule (F.residualQuotRep U))
    (F.residualQuotInvariantsMap U)
    (Submodule.map_le_iff_le_comap.mp (F.residualQuotInvariantsMap_normImage_le U))

/-- `β` on a class: `β ⟦c⟧ = ⟦⟦c⟧_Q⟧` (`c ∈ A^G`). -/
@[simp]
theorem residualToFullTateZeroBeta_mk (U : OpenNormalSubgroup G) (c : invariants A.ρ) :
    F.residualToFullTateZeroBeta U (Submodule.Quotient.mk c)
      = Submodule.Quotient.mk (F.residualQuotInvariantsMap U c) :=
  Submodule.mapQ_apply _ _ _ c

/-- **Degree-`0` Tate exactness of the flexibility SES at the middle term.**
For the short exact sequence of `Γ = G/U`-modules `0 → A(U) → A^U → Q → 0`, the
finite-group Tate segment `Ĥ⁰(Γ,A(U)) --φ_U--> Ĥ⁰(Γ,A^U) --β--> Ĥ⁰(Γ,Q)` is exact
at the middle: the range of the residual-to-full comparison map `φ_U =
residualToFullTateZero U` equals the kernel of the boundary `β =
residualToFullTateZeroBeta U`.

This exact segment is the *correct* unconditionally-faithful piece of the
degree-`0` column.  It is retained; but note that `φ_U` is **NOT** surjective in
general: by this segment `φ_U` surjective ⟺ `β = 0`, and `β ≠ 0` for level-compact
`A` (explicit counterexample `G = ℤ/4`, `U` index 2, `A =` trivial `ℤ/2`; see task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-1-2-2-1-2-1`).  The genuine
degree-`0` content of `cf:universal-norms-lc` is right-exactness only at the
*limit* (over all `U`), NOT per-layer surjectivity of `φ_U`.  Proof of this
segment deferred (finite-group Tate LES exactness applied to the concrete
quotient models; cf. `tateConnectingLayerShortComplex_exact`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, exactness `range φ_U = ker β`)
-- Length (~75 lines): two inclusions; the easy one is 20 lines, the hard one (`ker β ⊆ range
-- φ_U`) is an element-level diagram chase — lift the norm from `Q = A^U/A(U)` to `A^U`, correct
-- by an element of `A(U)`, check `Γ`-invariance. Necessary at this level: the general lemma it
-- instantiates is exactness of the finite-group Tate long exact sequence at `Ĥ⁰` on concrete
-- quotient models, which neither Mathlib nor this repository provides in that form (the
-- docstring records it as deferred). Not circular: it uses only `residualQuotRep_norm_mk` and
-- the coercion API lemmas above.
theorem residualToFullTateZero_range_eq_ker_beta (U : OpenNormalSubgroup G) :
    LinearMap.range (F.residualToFullTateZero U)
      = LinearMap.ker (F.residualToFullTateZeroBeta U) := by
  apply le_antisymm
  · -- `range φ_U ⊆ ker β`: elementary, `β ∘ φ_U = 0` because `(y : A) ∈ A(U)`
    -- projects to `0` in `Q = A^U/A(U)`.
    rw [LinearMap.range_le_ker_iff]
    ext y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      residualToFullTateZero_mk, residualToFullTateZeroBeta_mk]
    -- The numerator `residualQuotInvariantsMap U (φ y)` is already `0` in `Q^Γ`.
    have hv : invariantsToFixed A U (F.residualInvariantsToInvariants U y) ∈ F.sub U := by
      have hveq : invariantsToFixed A U (F.residualInvariantsToInvariants U y) = y.val.val := by
        apply Subtype.ext
        rw [invariantsToFixed_coe, residualInvariantsToInvariants_coe]
      rw [hveq]
      exact y.val.property
    have h0 : F.residualQuotInvariantsMap U (F.residualInvariantsToInvariants U y) = 0 := by
      apply Subtype.ext
      rw [residualQuotInvariantsMap_coe, ZeroMemClass.coe_zero]
      exact (Submodule.Quotient.mk_eq_zero (F.sub U)).mpr hv
    rw [h0, Submodule.Quotient.mk_zero]
  · -- `ker β ⊆ range φ_U`: the exactness content.
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker, residualToFullTateZeroBeta_mk,
      Submodule.Quotient.mk_eq_zero] at hz
    -- `hz : residualQuotInvariantsMap U c ∈ N_Γ Q = range (tateNormToInvariants Q)`.
    obtain ⟨q, hq⟩ := hz
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    -- Take `.1` of `hq` in `Q` and rewrite `N_Γ ⟦w⟧ = ⟦N_Γ w⟧ = ⟦layerNorm w⟧`.
    have hq1 : Submodule.Quotient.mk
          (Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ w)
        = (Submodule.Quotient.mk (invariantsToFixed A U c) : F.residualQuotRep U) := by
      have hval := congrArg (Subtype.val) hq
      rw [residualQuotInvariantsMap_coe] at hval
      rw [← hval, ← residualQuotRep_norm_mk]
      rfl
    -- Hence `v := invariantsToFixed A U c - layerNorm A U w` lies in `A(U) = F.sub U`.
    set v : Rep.quotientToInvariants A U.toSubgroup :=
      invariantsToFixed A U c - Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ w
      with hvdef
    have hvsub : v ∈ F.sub U := by
      rw [hvdef]
      have := (Submodule.Quotient.eq (F.sub U)).mp hq1.symm
      exact this
    -- `v` is `Γ`-invariant: `c` is `G`-invariant and the norm is `Γ`-invariant.
    have hvinv : ∀ g : G ⧸ U.toSubgroup,
        (Rep.quotientToInvariants A U.toSubgroup).ρ g v = v := by
      intro g
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
      rw [hvdef, map_sub]
      congr 1
      · apply Subtype.ext
        rw [fixedRep_ρ_mk_coe, invariantsToFixed_coe]
        exact (mem_invariants A.ρ c.val).mp c.property g'
      · exact Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ
          (QuotientGroup.mk g') w
    -- Package `v` as a residual-invariant `y ∈ (A(U))^{Γ}`.
    refine ⟨Submodule.Quotient.mk ⟨⟨v, hvsub⟩, ?_⟩, ?_⟩
    · rw [mem_invariants]
      intro g
      apply Subtype.ext
      rw [F.residualRep_ρ_coe]
      exact hvinv g
    · rw [residualToFullTateZero_mk]
      -- `φ_U ⟦y⟧ = ⟦(v : A)⟧ = ⟦c⟧` in `A^G / N_{G/U}A^U` since `(v:A)-(c:A) = -N w`.
      rw [Submodule.Quotient.eq]
      rw [Submodule.mem_comap, Submodule.subtype_apply, normImage, Submodule.mem_map]
      refine ⟨Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ (-w),
        LinearMap.mem_range_self _ _, ?_⟩
      have hvA : (v : A)
          = (c : A) - (Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ w : A) := by
        rw [hvdef, AddSubgroupClass.coe_sub, invariantsToFixed_coe]
      rw [Submodule.subtype_apply, AddSubgroupClass.coe_sub,
        residualInvariantsToInvariants_coe, map_neg, NegMemClass.coe_neg]
      change -(Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ w : A)
        = (v : A) - (c : A)
      rw [hvA]
      abel

-- `OrderDual` seam (upstream): `x.val (toDual W)` lives in the layer at `ofDual (toDual W)`,
-- which is `W` only after unfolding `OrderDual.ofDual` (`Equiv.refl`); the `rwa` with
-- `residualInvariantsToInvariants_coe` needs it.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Every ambient component of a residual-*denominator* family is a universal
norm.**  For `x ∈ residualDenomLimit` and any `U`, the ambient `A`-value of the
`U`-component lies in `universalNorms A = N_G A`.

This SHARPENS (and corrects) the recorded route-(b) analysis of task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2`, which claimed the single-
component map `[x] ↦ [x_U]` is *ill defined* on the quotient by
`residualDenomLimit` because `x_U ∈ N_{G/U}A(U) ⊄ N_G A`.  That argument used only
the single-component membership and ignored coherence: for any `W ≤ U` the
deck-index relation `residualInvariantsLimit_transition_index_smul` gives the
ambient identity `x_U = [U:W] • x_W`, and a denominator family has `x_W`'s
ambient value in `normImage W = N_{G/W}A^W`
(`residualInvariantsToInvariants_mem_normImage`).  A submodule is closed under
`ℕ`-scaling, so `x_U ∈ normImage W` for every `W ≤ U`; taking `W = U ⊓ V` and
`normImage_mono` gives `x_U ∈ normImage V` for every `V`, i.e. `x_U ∈ N_G A`.

Consequently the component map `[x] ↦ [x_U]` IS well defined mod
`residualDenomLimit` (denominator families map to `0`).  It still fails to be the
comparison isomorphism, but for the *other* recorded reasons — the value depends
on the chosen `U` through the deck index (`[x_U] = [U:V]•[x_V]`), and a single
component is not surjective onto `A^G/N_G A` — NOT because of ill-definedness. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual denominator components ∈ N_G C)
theorem residualDenomLimit_coe_mem_universalNorms
    (x : F.residualInvariantsLimit) (hx : x ∈ F.residualDenomLimit)
    (U : OpenNormalSubgroup G) :
    ((x.val (OrderDual.toDual U)).val.val : A) ∈ universalNorms A := by
  rw [mem_universalNorms]
  intro V
  have hWU : U ⊓ V ≤ U := inf_le_left
  have hWV : U ⊓ V ≤ V := inf_le_right
  -- ambient `x_U = [U : U⊓V] • x_{U⊓V}` by the deck-index transition
  have hsmul := F.residualInvariantsLimit_transition_index_smul x hWU
  -- a denominator family's `(U⊓V)`-component is a residual norm
  have hden : x.val (OrderDual.toDual (U ⊓ V))
      ∈ ContinuousCohomology.normSubmodule (F.residualRep (U ⊓ V)) :=
    (F.mem_residualDenomLimit).mp hx (OrderDual.toDual (U ⊓ V))
  -- hence its ambient value lies in `normImage (U⊓V) = N_{G/(U⊓V)}A^{U⊓V}`
  have hmemW : ((x.val (OrderDual.toDual (U ⊓ V))).val.val : A) ∈ normImage A (U ⊓ V) := by
    have hmap := F.residualInvariantsToInvariants_mem_normImage (U ⊓ V)
      (Submodule.mem_map_of_mem hden)
    rwa [Submodule.mem_comap, Submodule.subtype_apply,
      F.residualInvariantsToInvariants_coe] at hmap
  rw [hsmul]
  exact normImage_mono hWV (nsmul_mem hmemW _)

-- NOTE (architectural fix, task `...-2-3-2-1-2-2-1-2-1`): the per-layer claim
-- `residualToFullTateZero_surjective` (φ_U surjective for level-compact A) was
-- REMOVED as FALSE.  By `residualToFullTateZero_range_eq_ker_beta`, φ_U is
-- surjective ⟺ β = 0, and β ≠ 0 in general (counterexample G = ℤ/4, U index 2,
-- A = trivial ℤ/2 — β⟦1⟧ ≠ 0 in Ĥ⁰(Γ,Q) = ℤ/2).  The genuine degree-`0`
-- content of `cf:universal-norms-lc` is right-exactness of
-- `A^G → Th⁰(G) = A^G/UN_G(A)` only at the LIMIT over all U; it is NOT a
-- per-layer φ_U surjectivity.  Do not reintroduce this as a hypothesis or a
-- sorry'd lemma.  See blueprint.tex `cf:universal-norms-limit` /
-- `cf:universal-norms-lc`.

end FlexibleFamily

end ClassFieldTheory
