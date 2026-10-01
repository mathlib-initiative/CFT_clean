/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Triviality.Criterion
import CFT.Foundations.FiniteRepZeroModelTate

/-!
# General bridges: positive-degree ordinary vanishing ⇒ Tate-triviality

This module packages the reusable *criterion bridges* that translate ordinary
positive-degree group-cohomology vanishing (over all subgroups) into
`CFT.TateTrivial`, for a finite group.  It is the `fixedRep`-free extraction of
the `hCT_XN`/`hTate` glue block of
`finite_tateCohomology_fixedRep_of_cohomologicallyTrivial`
(`CFT/ClassFormations/RelativeTNCohTrivialLayer.lean`).

## Base bridge (ℤ coefficients, universe 0)

`tateTrivial_of_groupCohomology_vanishing_intZero`: for a finite group `Γ` in
universe 0 with `ℤ` coefficients, if `Hⁿ(H, A|_H) = 0` for every subgroup
`H ≤ Γ` and every `n > 0`, then `A` is Tate-trivial.

The route is:

1. Equip `Γ` with the discrete topology, so every subgroup is closed
   (`isClosed_discrete`) and open (`isOpen_discrete`).
2. Assemble `CFT.CohomologicallyTrivial A` via `CFT.cohomologicallyTrivial_iff`:
   the discreteness conjunct is `fun a => isOpen_discrete _`; for a closed
   subgroup `H` and `n > 0`, translate the continuous predicate to ordinary
   cohomology with
   `ProfiniteCohomology.isZero_continuousCohomology_discreteModel_iff` and
   discharge with the hypothesis.
3. Apply `CFT.cohomologicallyTrivial_iff_tateTrivial` (the ℤ / `{G : Type}`
   two-degree criterion of `CFT/Triviality/Criterion.lean`) to obtain
   `CFT.TateTrivial A` (all subgroups, all `n : ℤ`).
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT

universe u

/-- **ℤ / universe-0 base bridge.**  For a finite group `Γ` in universe 0 with
`ℤ` coefficients: if the ordinary group cohomology `Hⁿ(H, A|_H)` vanishes for
every subgroup `H ≤ Γ` and every positive degree `n`, then `A` is Tate-trivial
(`Ĥⁿ(H, A|_H) = 0` for every subgroup `H` and every `n : ℤ`).

This is the finite-group core; the coefficient-reduction and universe-descent
bridges reduce to it.  It is the `fixedRep`-free extraction of the
`hCT_XN`/`hTate` block of
`CFT.ClassFormations.finite_tateCohomology_fixedRep_of_cohomologicallyTrivial`. -/
-- blueprint.tex triviality:def (remark), triviality:two-degree (Prop. 4.4)
theorem tateTrivial_of_groupCohomology_vanishing_intZero
    {Γ : Type} [Group Γ] [Finite Γ] (A : Rep ℤ Γ)
    (h : ∀ (H : Subgroup Γ) (n : ℕ), 0 < n →
      Limits.IsZero (groupCohomology (Rep.res H.subtype A) n)) :
    CFT.TateTrivial A := by
  -- Discrete topology on the finite group `Γ`.
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : IsTopologicalGroup Γ := inferInstance
  -- `A` is cohomologically trivial: unfold the continuous predicate, translate
  -- to ordinary cohomology on each (finite) subgroup, and discharge with `h`.
  have hCT : CFT.CohomologicallyTrivial A := by
    rw [CFT.cohomologicallyTrivial_iff]
    refine ⟨fun a => isOpen_discrete _, fun H _hHclosed n hn => ?_⟩
    let : Fintype ↥H := Fintype.ofFinite _
    rw [ProfiniteCohomology.isZero_continuousCohomology_discreteModel_iff]
    exact h H n hn
  -- Two-degree criterion: cohomological triviality upgrades to Tate-triviality
  -- (all subgroups, all degrees).
  exact (CFT.cohomologicallyTrivial_iff_tateTrivial A).mp hCT

/-- **General bridge** (arbitrary commutative coefficient ring `k`, any universe
`u`).  For a finite group `Γ` and a `G`-module `A : Rep k Γ` whose carrier is
small (`[Small.{0} A.V]`, auto-satisfied at every Type-0 instantiation): if the
ordinary group cohomology `Hⁿ(H, A|_H)` vanishes for every subgroup `H ≤ Γ` and
every positive degree `n`, then `A` is Tate-trivial.

The route descends to the ℤ / universe-0 base bridge
`tateTrivial_of_groupCohomology_vanishing_intZero` through the Type-0 `ℤ`-model
`A₀ = CFT.Foundations.ModelRep A : Rep ℤ (Shrink.{0} Γ)` of `-1-1-3-2`:

1. Transfer the positive-degree ordinary vanishing hypothesis to `A₀` via the
   two-way group-cohomology `IsZero` transfer
   `Foundations.isZero_groupCohomology_model_iff`, using the subgroup order-iso
   `Foundations.modelSubgroupOrderIso` (`H ↦ H.map e`) to hit every subgroup of
   the model group.
2. Apply the base bridge to `A₀` to obtain `TateTrivial A₀`.
3. Transfer `TateTrivial` back to `A` via the two-way Tate-cohomology `IsZero`
   transfer `Foundations.isZero_tateCohomology_model_iff`, over all subgroups
   and all degrees `n : ℤ`. -/
-- blueprint.tex triviality:def (remark), triviality:two-degree (Prop. 4.4)
theorem tateTrivial_of_groupCohomology_vanishing
    {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ]
    (A : Rep k Γ) [Small.{0} A.V]
    (h : ∀ (H : Subgroup Γ) (n : ℕ), 0 < n →
      Limits.IsZero (groupCohomology (Rep.res H.subtype A) n)) :
    CFT.TateTrivial A := by
  -- The model-group machinery (`modelSubgroupOrderIso`, `ModelRep`) still
  -- requires a `Fintype Γ` enumeration; obtain it from `[Finite Γ]`
  -- (proof-irrelevant, so no instance diamond).
  let : Fintype Γ := Fintype.ofFinite Γ
  -- Step 1: transfer the positive-degree ordinary vanishing to the Type-0
  -- ℤ-model `A₀`.  Every subgroup `H₀ ≤ Shrink.{0} Γ` is `modelSubgroup H` for
  -- `H = modelSubgroupOrderIso.symm H₀`, so the group-cohomology transfer iff
  -- applies.
  have h₀ : ∀ (H₀ : Subgroup (Shrink.{0} Γ)) (n : ℕ), 0 < n →
      IsZero (groupCohomology (Rep.res H₀.subtype (Foundations.ModelRep A)) n) := by
    intro H₀ n hn
    obtain ⟨H, rfl⟩ : ∃ H : Subgroup Γ, Foundations.modelSubgroup H = H₀ :=
      ⟨(Foundations.modelSubgroupOrderIso (Γ := Γ)).symm H₀,
        by rw [← Foundations.modelSubgroupOrderIso_apply, OrderIso.apply_symm_apply]⟩
    exact (Foundations.isZero_groupCohomology_model_iff A H n).mp (h H n hn)
  -- Step 2: the ℤ / universe-0 base bridge yields Tate-triviality of `A₀`.
  have hTate₀ : CFT.TateTrivial (Foundations.ModelRep A) :=
    tateTrivial_of_groupCohomology_vanishing_intZero (Foundations.ModelRep A) h₀
  -- Step 3: transfer `TateTrivial` back to `A` across all subgroups and degrees.
  intro H n
  exact (Foundations.isZero_tateCohomology_model_iff A H n).mpr
    (hTate₀ (Foundations.modelSubgroup H) n)

end CFT
