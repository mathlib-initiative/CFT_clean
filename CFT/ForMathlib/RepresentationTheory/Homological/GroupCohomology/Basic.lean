/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# For Mathlib: element-level cocycle plumbing in every degree

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`, next to
`iCocycles_mk`.

Mathlib's element-level cohomology API stops at low degree (`H1π_eq_zero_iff`,
`H2π_eq_zero_iff`); computing with connecting maps in degree `n` needs the same two
facts uniformly: `cocyclesMk` is additive, and the class of a coboundary vanishes.

**Delete this file when the bump containing the PR lands.**
-/

universe u

open CategoryTheory

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G} {n : ℕ}

/-- `d ∘ d = 0` for the inhomogeneous-cochain differential, applied to a cochain. -/
theorem d_comp_d_apply (A : Rep k G) (n : ℕ) (w : (Fin n → G) → A) :
    (inhomogeneousCochains A).d (n + 1) (n + 2)
      ((inhomogeneousCochains A).d n (n + 1) w) = 0 := by
  have := congr($((inhomogeneousCochains A).d_comp_d n (n + 1) (n + 2)) w)
  simpa [ModuleCat.comp_apply] using this

/-- `cocyclesMk` is additive in the cocycle. -/
theorem cocyclesMk_add {a b : (Fin n → G) → A}
    (ha : inhomogeneousCochains.d A n a = 0) (hb : inhomogeneousCochains.d A n b = 0)
    (hab : inhomogeneousCochains.d A n (a + b) = 0) :
    cocyclesMk a ha + cocyclesMk b hb = cocyclesMk (a + b) hab :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance <| by
    rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]

/-- The cohomology class of a coboundary vanishes, in every degree: the concrete form of
`toCycles ≫ homologyπ = 0` on an explicit cochain.  (Mathlib has this only through the
low-degree `H1π_eq_zero_iff` / `H2π_eq_zero_iff`.) -/
theorem π_cocyclesMk_d (p : (Fin n → G) → A)
    (h : inhomogeneousCochains.d A (n + 1) (inhomogeneousCochains.d A n p) = 0) :
    π A (n + 1) (cocyclesMk (inhomogeneousCochains.d A n p) h) = 0 := by
  have key : cocyclesMk (inhomogeneousCochains.d A n p) h = toCocycles A n (n + 1) p :=
    (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance <| by
      rw [iCocycles_mk]
      have := congr($((inhomogeneousCochains A).toCycles_i n (n + 1)) p)
      rw [ModuleCat.comp_apply] at this
      rw [this, inhomogeneousCochains.d_def]
  rw [key]
  exact congr($((inhomogeneousCochains A).toCycles_comp_homologyπ n (n + 1)) p)

end groupCohomology
