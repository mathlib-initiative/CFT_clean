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
theorem d_comp_d_apply (w : (Fin n → G) → A) :
    (inhomogeneousCochains A).d (n + 1) (n + 2)
      ((inhomogeneousCochains A).d n (n + 1) w) = 0 := by
  have := congr($((inhomogeneousCochains A).d_comp_d n (n + 1) (n + 2)) w)
  simpa [ModuleCat.comp_apply] using this

/-- `cocyclesMk` is additive in the cocycle. -/
theorem cocyclesMk_add {a b : (Fin n → G) → A}
    (ha : inhomogeneousCochains.d A n a = 0) (hb : inhomogeneousCochains.d A n b = 0)
    (hab : inhomogeneousCochains.d A n (a + b) = 0) :
    cocyclesMk (a + b) hab = cocyclesMk a ha + cocyclesMk b hb :=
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

/-- The underlying cochain of a cocycle is a cocycle. -/
theorem d_iCocycles (z : cocycles A n) : inhomogeneousCochains.d A n (iCocycles A n z) = 0 := by
  rw [← inhomogeneousCochains.d_def]
  exact congr($((inhomogeneousCochains A).iCycles_d n (n + 1)) z)

/-- Every cocycle is `cocyclesMk` of its underlying cochain. -/
theorem cocyclesMk_iCocycles (z : cocycles A n) :
    cocyclesMk (iCocycles A n z) (d_iCocycles z) = z :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance (by rw [iCocycles_mk])

/-- The class of a coboundary vanishes, in additive form: if `u + t = d p` then
`[u] + [t] = 0`.  This is the shape in which a sign chase between two cocycle
representatives is consumed. -/
theorem π_add_eq_zero_of_add_eq_d {u t : (Fin (n + 1) → G) → A}
    (hu : inhomogeneousCochains.d A (n + 1) u = 0) (ht : inhomogeneousCochains.d A (n + 1) t = 0)
    {p : (Fin n → G) → A} (hp : u + t = (inhomogeneousCochains A).d n (n + 1) p) :
    π A (n + 1) (cocyclesMk u hu) + π A (n + 1) (cocyclesMk t ht) = 0 := by
  have hd : inhomogeneousCochains.d A (n + 1) (inhomogeneousCochains.d A n p) = 0 := by
    rw [← inhomogeneousCochains.d_def, ← inhomogeneousCochains.d_def]; exact d_comp_d_apply p
  have hut : inhomogeneousCochains.d A (n + 1) (u + t) = 0 := by
    rw [hp, ← inhomogeneousCochains.d_def]; exact d_comp_d_apply p
  have hclass : cocyclesMk (u + t) hut = cocyclesMk (inhomogeneousCochains.d A n p) hd :=
    (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
      (by rw [iCocycles_mk, iCocycles_mk, hp, inhomogeneousCochains.d_def])
  rw [← map_add, ← cocyclesMk_add hu ht hut, hclass]
  exact π_cocyclesMk_d p hd

end groupCohomology

open groupCohomology in
/-- To prove a statement about every class in `Hⁿ(G, A)`, it suffices to prove it for the
class of an explicit cocycle `cocyclesMk f hf`: `groupCohomology_induction_on`, with the
cocycle presented by its underlying cochain. -/
@[elab_as_elim]
theorem groupCohomology_induction_on_cocyclesMk {k G : Type u} [CommRing k] [Group G]
    {A : Rep k G} {n : ℕ} {C : groupCohomology A n → Prop} (x : groupCohomology A n)
    (h : ∀ (f : (Fin n → G) → A) (hf : inhomogeneousCochains.d A n f = 0),
      C (π A n (cocyclesMk f hf))) : C x := by
  induction x using groupCohomology_induction_on with
  | h z => rw [← cocyclesMk_iCocycles z]; exact h _ _
