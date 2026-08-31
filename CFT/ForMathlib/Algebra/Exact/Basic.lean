/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Exact.Basic

/-!
# For Mathlib: an exact pair of maps is exact on functions into it

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/Algebra/Exact/Basic.lean`, next to `Function.Surjective.comp_left`-style lemmas.

`Function.Surjective.comp_left` lets one lift a family `w : ι → C` through a surjection
pointwise; this is its companion for an exact pair: post-composition with an exact pair
`f, g` is again an exact pair on `ι`-indexed families.  Its `.1` direction — a family
valued in `ker g` lifts pointwise through `f` — is the atom of every element-level
diagram chase (each `f`-inversion step of a snake/`3 × 3` argument).

**Delete this file when the bump containing the PR lands.**
-/

namespace Function.Exact

/-- Post-composition with an exact pair is an exact pair on families: for
`w : ι → B`, `g ∘ w = 0` iff `w` lifts pointwise through `f`. The forward
direction is choice: each `w i` lies in `ker g = range f`. -/
theorem comp_left {A B C ι : Type*} [Zero C] {f : A → B} {g : B → C}
    (h : Function.Exact f g) : Function.Exact (f ∘ · : (ι → A) → ι → B) (g ∘ ·) := by
  intro w
  constructor
  · intro hw
    choose x hx using fun i => (h (w i)).1 (congr_fun hw i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (h (f (x i))).2 ⟨x i, rfl⟩

end Function.Exact
