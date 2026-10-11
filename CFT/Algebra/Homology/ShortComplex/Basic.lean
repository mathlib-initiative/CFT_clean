/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# For Mathlib: transposing a short complex of short complexes

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/Algebra/Homology/ShortComplex/Basic.lean` (or a small new file next to it).

A `S : ShortComplex (ShortComplex C)` is a `3 × 3` commutative diagram.  Its **rows**
are the inner short complexes `S.X₁, S.X₂, S.X₃`, and its **columns** are only
expressible as `S.map ShortComplex.πₖ` — an asymmetry that makes the two directions
behave differently in proofs, and makes the mapped spelling hostile to element-level
work: `(S.map π₁).X₃` and `S.X₃.X₁` are definitionally equal **only at default
transparency**, so `rw`/`simp`/instance search near a mapped column fails to key-match
the grid spelling.

`transpose` fixes both at once by reflecting the diagram across its diagonal.  It is
built from literal `mk`s, so its components are **reducibly** the grid objects
(`S.transpose.X₁.X₂ ≡ S.X₂.X₁` by `with_reducible rfl`), and it is a definitional
involution (`S.transpose.transpose = S` by `rfl`).  Consequently a `3 × 3` diagram with
exact rows and columns is exactly the pair of hypotheses `S.ShortExact` and
`S.transpose.ShortExact`, from which the individual rows and columns are recovered by
`ShortExact.row₁/₂/₃` and `ShortExact.col₁/₂/₃` — one mechanism, applied in both
directions, in place of six separate hypotheses.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]

section transpose

variable (S : ShortComplex (ShortComplex C))

/-- Transpose a short complex of short complexes, exchanging its rows and columns.

Built from literal `mk`s, so the components are *reducibly* the objects of the
underlying `3 × 3` grid: `S.transpose.X₁.X₂` reduces to `S.X₂.X₁`. -/
abbrev transpose : ShortComplex (ShortComplex C) where
  X₁ := ShortComplex.mk S.f.τ₁ S.g.τ₁ (by rw [← comp_τ₁, S.zero, zero_τ₁])
  X₂ := ShortComplex.mk S.f.τ₂ S.g.τ₂ (by rw [← comp_τ₂, S.zero, zero_τ₂])
  X₃ := ShortComplex.mk S.f.τ₃ S.g.τ₃ (by rw [← comp_τ₃, S.zero, zero_τ₃])
  f := { τ₁ := S.X₁.f, τ₂ := S.X₂.f, τ₃ := S.X₃.f
         comm₁₂ := S.f.comm₁₂.symm, comm₂₃ := S.g.comm₁₂.symm }
  g := { τ₁ := S.X₁.g, τ₂ := S.X₂.g, τ₃ := S.X₃.g
         comm₁₂ := S.f.comm₂₃.symm, comm₂₃ := S.g.comm₂₃.symm }
  zero := by ext1 <;> simp

/-- Transposition is a definitional involution. -/
theorem transpose_transpose : S.transpose.transpose = S := rfl

/-- The `k`-th column of `S` is the `k`-th row of its transpose. -/
theorem map_π₁ : S.map π₁ = S.transpose.X₁ := rfl

theorem map_π₂ : S.map π₂ = S.transpose.X₂ := rfl

theorem map_π₃ : S.map π₃ = S.transpose.X₃ := rfl

end transpose

section exact

variable [HasFiniteLimits C] [HasFiniteColimits C]
  {S : ShortComplex (ShortComplex C)}

/-- The first row of a `3 × 3` diagram whose transpose is short exact. -/
theorem ShortExact.row₁ (hS : S.transpose.ShortExact) : S.X₁.ShortExact :=
  hS.map_of_exact π₁

/-- The second row of a `3 × 3` diagram whose transpose is short exact. -/
theorem ShortExact.row₂ (hS : S.transpose.ShortExact) : S.X₂.ShortExact :=
  hS.map_of_exact π₂

/-- The third row of a `3 × 3` diagram whose transpose is short exact. -/
theorem ShortExact.row₃ (hS : S.transpose.ShortExact) : S.X₃.ShortExact :=
  hS.map_of_exact π₃

/-- The first column of a short exact `3 × 3` diagram, as a row of the transpose. -/
theorem ShortExact.col₁ (hS : S.ShortExact) : S.transpose.X₁.ShortExact :=
  hS.map_of_exact π₁

/-- The second column of a short exact `3 × 3` diagram; see `col₁`. -/
theorem ShortExact.col₂ (hS : S.ShortExact) : S.transpose.X₂.ShortExact :=
  hS.map_of_exact π₂

/-- The third column of a short exact `3 × 3` diagram; see `col₁`. -/
theorem ShortExact.col₃ (hS : S.ShortExact) : S.transpose.X₃.ShortExact :=
  hS.map_of_exact π₃

end exact

end CategoryTheory.ShortComplex
