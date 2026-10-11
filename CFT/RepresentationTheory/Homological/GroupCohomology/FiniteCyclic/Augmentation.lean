/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The augmentation ideal of a finite cyclic group

For a finite cyclic group `G` with a fixed generator `σ`, the augmentation ideal
`I_G = ker(ε : ℤ[G] → ℤ)` of the group ring is the principal ideal `(σ - 1)ℤ[G]`,
and applying it to any `G`-module `A` recovers the augmentation submodule
`I_G A = (σ - 1)A`.

## Main results

* `groupCohomology.augmentation` — the ring augmentation `ε : ℤ[G] → ℤ`,
  `ε (∑ aᵢ σⁱ) = ∑ aᵢ`.
* `groupCohomology.augmentationIdeal` — the augmentation ideal `I_G = ker ε`.
* `groupCohomology.augmentationIdeal_eq_span` — blueprint `cyclic:augmentation-ideal`:
  `I_G = (σ - 1)ℤ[G]` for `G` finite cyclic with generator `σ`.
* `groupCohomology.augmentationIdeal_smul_top` — blueprint `cyclic:augmentation`:
  `I_G A = (σ - 1)A` for every `G`-module `A`.

## Reuse

`skeleton.md` tags `cyclic:augmentation` as `build`: Mathlib has no group-ring
augmentation ideal, so we introduce it here as a thin layer over
`MonoidAlgebra.lift` (the augmentation is the algebra map sending every group
element to `1`).
-/

@[expose] public section

open scoped Pointwise

namespace groupCohomology

universe u

variable (G : Type u) [CommGroup G]

/-- Blueprint `sec:cyclic`: the ring augmentation `ε : ℤ[G] → ℤ`,
`ε (∑ aᵢ σⁱ) = ∑ aᵢ`, realized as the algebra map sending every group element to
`1`. -/
noncomputable def augmentation : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ G 1

-- `augmentation` is a transparent wrapper (its body is exactly `MonoidAlgebra.lift ℤ ℤ G 1`), so it
-- unfolds at `.implicit` transparency: this removes the defeq seam in `augmentation_single`
-- (PORT_STANDARD.md rule 3; ledger entry `groupCohomology.augmentation`, verdict `tagged`).
-- Written as an `attribute` line rather than `@[implicit_reducible]` so that the declaration's
-- signature stays byte-identical to `port-source` (the gate's rule-5 signature diff).
attribute [implicit_reducible] augmentation

@[simp]
theorem augmentation_single (g : G) (a : ℤ) :
    augmentation G (MonoidAlgebra.single g a) = a := by
  simp [augmentation, MonoidAlgebra.lift_single]

/-- Blueprint `sec:cyclic`: the augmentation ideal `I_G = ker(ε : ℤ[G] → ℤ)`. -/
noncomputable def augmentationIdeal : Ideal (MonoidAlgebra ℤ G) :=
  RingHom.ker (augmentation G).toRingHom

theorem mem_augmentationIdeal {x : MonoidAlgebra ℤ G} :
    x ∈ augmentationIdeal G ↔ augmentation G x = 0 := by
  rw [augmentationIdeal, RingHom.mem_ker]; rfl

variable {G}

/-- The generator `σ - 1 ∈ ℤ[G]` lies in the augmentation ideal. -/
theorem single_sub_one_mem_augmentationIdeal (σ : G) :
    (MonoidAlgebra.single σ (1 : ℤ) - 1) ∈ augmentationIdeal G := by
  rw [mem_augmentationIdeal]
  simp [MonoidAlgebra.one_def]

/-- For every `g` in the (finite) group and generator `σ`, the difference
`g - 1` lies in the principal ideal `(σ - 1)ℤ[G]`.  This is the factorization
`σⁱ - 1 = (σ - 1)(σⁱ⁻¹ + ⋯ + 1)` from blueprint `cyclic:augmentation`. -/
theorem single_sub_one_mem_span [Finite G] {σ : G}
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (g : G) :
    (MonoidAlgebra.single g (1 : ℤ) - 1) ∈
      Ideal.span {MonoidAlgebra.single σ (1 : ℤ) - 1} := by
  -- `g = σ ^ n` for some natural `n`, using finiteness.
  obtain ⟨n, hn⟩ : g ∈ Submonoid.powers σ :=
    (mem_powers_iff_mem_zpowers).2 (hσ g)
  obtain ⟨n, rfl⟩ := hn
  -- Work with `s := σ` as an element of the group ring.
  set s : MonoidAlgebra ℤ G := MonoidAlgebra.single σ (1 : ℤ) with hs
  have hpow : MonoidAlgebra.single (σ ^ n) (1 : ℤ) = s ^ n := by
    rw [hs, ← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, map_pow]
  rw [hpow]
  -- `sⁿ - 1 = (∑ i < n, sⁱ) * (s - 1)`.
  have hgeom : (∑ i ∈ Finset.range n, s ^ i) * (s - 1) = s ^ n - 1 :=
    geom_sum_mul s n
  rw [← hgeom]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- Blueprint `cyclic:augmentation-ideal` (remark): for `G` finite cyclic with
generator `σ`, the augmentation ideal equals the principal ideal `(σ - 1)ℤ[G]`. -/
theorem augmentationIdeal_eq_span [Finite G] {σ : G}
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    augmentationIdeal G = Ideal.span {MonoidAlgebra.single σ (1 : ℤ) - 1} := by
  apply le_antisymm
  · -- `ker ε ⊆ (σ - 1)ℤ[G]`.
    intro x hx
    rw [mem_augmentationIdeal] at hx
    -- Prove `x - (ε x) • 1 ∈ span` for all `x` by induction, then use `ε x = 0`.
    have key : ∀ y : MonoidAlgebra ℤ G,
        y - (augmentation G y) • (1 : MonoidAlgebra ℤ G) ∈
          Ideal.span {MonoidAlgebra.single σ (1 : ℤ) - 1} := by
      intro y
      induction y using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, augmentation_single]
        simpa [MonoidAlgebra.one_def] using single_sub_one_mem_span hσ g
      | add p q hp hq =>
        have : (p + q) - (augmentation G (p + q)) • (1 : MonoidAlgebra ℤ G)
            = (p - (augmentation G p) • (1 : MonoidAlgebra ℤ G))
              + (q - (augmentation G q) • (1 : MonoidAlgebra ℤ G)) := by
          simp [map_add, add_smul]; ring
        rw [this]
        exact Ideal.add_mem _ hp hq
      | smul r p hp =>
        have hmem := Submodule.smul_of_tower_mem
          (Ideal.span {MonoidAlgebra.single σ (1 : ℤ) - 1}) r hp
        have heq : r • (p - (augmentation G p) • (1 : MonoidAlgebra ℤ G))
            = (r • p) - (augmentation G (r • p)) • (1 : MonoidAlgebra ℤ G) := by
          rw [map_smul, smul_assoc]; exact smul_sub r p _
        rwa [heq] at hmem
    have := key x
    rwa [hx, zero_smul, sub_zero] at this
  · -- `(σ - 1)ℤ[G] ⊆ ker ε`.
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact single_sub_one_mem_augmentationIdeal σ

variable (A : Type u) [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]

/-- Blueprint `cyclic:augmentation` (lemma): for `G` finite cyclic with generator
`σ` and every `G`-module `A`, the augmentation submodule `I_G A` equals
`(σ - 1)A`. -/
theorem augmentationIdeal_smul_top [Finite G] {σ : G}
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (augmentationIdeal G) • (⊤ : Submodule (MonoidAlgebra ℤ G) A)
      = (MonoidAlgebra.single σ (1 : ℤ) - 1) • (⊤ : Submodule (MonoidAlgebra ℤ G) A) := by
  rw [augmentationIdeal_eq_span hσ, Submodule.ideal_span_singleton_smul]

end groupCohomology
