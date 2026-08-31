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

A `S : ShortComplex (ShortComplex C)` is a `3 × 3` commutative diagram; its rows are
`S.X₁, S.X₂, S.X₃` and its columns can be extracted as `S.map ShortComplex.πₖ`.  The
mapped spelling is hostile to element-level work: `(S.map π₁).X₃` and `S.X₃.X₁` are
definitionally equal **only at default transparency**, so every `rw`/`simp`/instance
search near a mapped column fails to key-match the grid spelling (this forced a
`set_option backward.isDefEq.respectTransparency false` on the `3 × 3` connecting-map
computation downstream).

The fix is to provide the columns as *literal* `mk`s: as `abbrev`s, their projections
are **reducibly** the grid objects (`(S.col₁).X₃ ≡ S.X₃.X₁` by `with_reducible rfl`),
while `S.map πₖ = S.colₖ` still holds by plain `rfl` — so statements can stay in the
mapped spelling and proofs can cross over by `exact`.  Any future nine-lemma / `3 × 3`
development phrased over `ShortComplex (ShortComplex C)` needs exactly this
scaffolding (Mathlib's row-based `SnakeInput` avoids the nested type, but supports
only single-connecting-map statements).

**Delete this file when the bump containing the PR lands.**
-/

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
variable (S : ShortComplex (ShortComplex C))

/-- The first column of a `3 × 3` diagram (a short complex of short complexes), as a
literal `mk` so that its projections are reducibly the grid objects.  Reducibility is
load-bearing: with a plain `def`, `(S.col₁).X₃ = S.X₃.X₁` stops being
`with_reducible rfl`. -/
abbrev col₁ : ShortComplex C :=
  ShortComplex.mk S.f.τ₁ S.g.τ₁ (by rw [← comp_τ₁, S.zero, zero_τ₁])

/-- The second column of a `3 × 3` diagram; see `col₁`. -/
abbrev col₂ : ShortComplex C :=
  ShortComplex.mk S.f.τ₂ S.g.τ₂ (by rw [← comp_τ₂, S.zero, zero_τ₂])

/-- The third column of a `3 × 3` diagram; see `col₁`. -/
abbrev col₃ : ShortComplex C :=
  ShortComplex.mk S.f.τ₃ S.g.τ₃ (by rw [← comp_τ₃, S.zero, zero_τ₃])

theorem map_π₁ : S.map π₁ = S.col₁ := rfl

theorem map_π₂ : S.map π₂ = S.col₂ := rfl

theorem map_π₃ : S.map π₃ = S.col₃ := rfl

end CategoryTheory.ShortComplex
