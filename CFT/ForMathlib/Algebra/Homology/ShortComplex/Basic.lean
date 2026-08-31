/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# For Mathlib: the columns of a short complex of short complexes

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/Algebra/Homology/ShortComplex/Basic.lean` (or a small new file next to it).

A `𝒮 : ShortComplex (ShortComplex C)` is a `3 × 3` commutative diagram; its rows are
`𝒮.X₁, 𝒮.X₂, 𝒮.X₃` and its columns can be extracted as `𝒮.map ShortComplex.πₖ`.  The
mapped spelling is hostile to element-level work: `(𝒮.map π₁).X₃` and `𝒮.X₃.X₁` are
definitionally equal **only at default transparency**, so every `rw`/`simp`/instance
search near a mapped column fails to key-match the grid spelling (this forced a
`set_option backward.isDefEq.respectTransparency false` on the `3 × 3` connecting-map
computation downstream).

The fix is to provide the columns as *literal* `mk`s: as `abbrev`s, their projections
are **reducibly** the grid objects (`(𝒮.col₁).X₃ ≡ 𝒮.X₃.X₁` by `with_reducible rfl`),
while `𝒮.map πₖ = 𝒮.colₖ` still holds by plain `rfl` — so statements can stay in the
mapped spelling and proofs can cross over by `exact`.  Any future nine-lemma / `3 × 3`
formalization needs exactly this scaffolding.

**Delete this file when the bump containing the PR lands.**
-/

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
variable (𝒮 : ShortComplex (ShortComplex C))

/-- The first column of a `3 × 3` diagram (a short complex of short complexes), as a
literal `mk` so that its projections are reducibly the grid objects.  Reducibility is
load-bearing: with a plain `def`, `(𝒮.col₁).X₃ = 𝒮.X₃.X₁` stops being
`with_reducible rfl`. -/
abbrev col₁ : ShortComplex C :=
  ShortComplex.mk 𝒮.f.τ₁ 𝒮.g.τ₁ (by rw [← comp_τ₁, 𝒮.zero, zero_τ₁])

/-- The second column of a `3 × 3` diagram; see `col₁`. -/
abbrev col₂ : ShortComplex C :=
  ShortComplex.mk 𝒮.f.τ₂ 𝒮.g.τ₂ (by rw [← comp_τ₂, 𝒮.zero, zero_τ₂])

/-- The third column of a `3 × 3` diagram; see `col₁`. -/
abbrev col₃ : ShortComplex C :=
  ShortComplex.mk 𝒮.f.τ₃ 𝒮.g.τ₃ (by rw [← comp_τ₃, 𝒮.zero, zero_τ₃])

theorem map_π₁_eq_col₁ : 𝒮.map π₁ = 𝒮.col₁ := rfl

theorem map_π₂_eq_col₂ : 𝒮.map π₂ = 𝒮.col₂ := rfl

theorem map_π₃_eq_col₃ : 𝒮.map π₃ = 𝒮.col₃ := rfl

end CategoryTheory.ShortComplex
