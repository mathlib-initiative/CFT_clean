/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic


/-!
# Triviality: general-`k`, any-universe Tate 2-out-of-3 (sub-object case)

This module provides the reusable, universe-polymorphic, general-coefficient
port of the Tate two-out-of-three sub-object lemma
`groupCohomology.tateTrivial_of_shortExact_mid_right` (which lives in
`CFT/Triviality/HomTensor.lean` only over `Rep ℤ G` with `G` in universe 0).

For a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k Γ` (with `Γ`
finite, `k` a general commutative ring, both in an arbitrary universe `u`), if
`S.X₂` and `S.X₃` are Tate-trivial then so is `S.X₁`.

The proof is the same as the `ℤ`/universe-0 version: it uses only
Mathlib's `Rep.shortExact_res` (restriction of an SES to a subgroup,
`foundations:change-compat`) and `TateCohomology.exact₁` (exactness of the
Tate long exact sequence, `foundations:tate-les`), both of which are already
stated over a general `{k G : Type u} [CommRing k] [Group G]` (with `[Finite G]`
for `TateCohomology.exact₁`).  So this is a near-mechanical copy under generalized
variables.
-/

@[expose] public section

open CategoryTheory Limits

namespace groupCohomology

open TateCohomology

universe u

-- The source carried a file-level `attribute [local instance] Fintype.ofFinite` (Route-P idiom);
-- the port standard (rule 1) forbids file-level attributes, and it is not needed here: the single
-- place an enumeration of a subgroup is wanted supplies it with a local `have`.

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ]

/-- **Tate-trivial 2-out-of-3 (sub-object case), general `k` / any universe**:
for a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k Γ` (`Γ` finite,
`k` any commutative ring, both in an arbitrary universe), if `S.X₂` and `S.X₃`
are Tate-trivial then so is `S.X₁`.

This is the universe-polymorphic, general-coefficient port of
`groupCohomology.tateTrivial_of_shortExact_mid_right`.  Over each subgroup `H`, `Ĥⁿ(H, S.X₁)`
sits between `Ĥⁿ⁻¹(H, S.X₃) = 0` and `Ĥⁿ(H, S.X₂) = 0` (exactness at
`Ĥⁿ(H, S.X₁)`, `TateCohomology.exact₁` in degree `n - 1`), hence vanishes. -/
-- blueprint.tex foundations:tate-les
-- blueprint.tex triviality:hom-tensor (LES sandwich)
theorem tateTrivial_of_shortExact_mid_right_general {S : ShortComplex (Rep k Γ)}
    (hS : S.ShortExact) (h₂ : groupCohomology.TateTrivial S.X₂)
    (h₃ : groupCohomology.TateTrivial S.X₃) :
    groupCohomology.TateTrivial S.X₁ := by
  intro H n
  let : Fintype H := Fintype.ofFinite H
  have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hS
  -- Write `n = m + 1` so the middle term of `exact₁ hSH m` is `Ĥⁿ(H, S.X₁)`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  -- Exactness at `Ĥᵐ⁺¹(H, S.X₁)`: `Ĥᵐ(H, S.X₃) →δ Ĥᵐ⁺¹(H, S.X₁) → Ĥᵐ⁺¹(H, S.X₂)`.
  have hex := TateCohomology.exact₁ hSH m
  refine hex.isZero_X₂ ?_ ?_
  · exact (h₃ H m).eq_zero_of_src _
  · exact (h₂ H (m + 1)).eq_zero_of_tgt _

end groupCohomology
