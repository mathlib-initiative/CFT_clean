/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# For Mathlib: element-level cocycle plumbing in every degree

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`, in three spots:
`d_comp_d_apply`, `cocyclesMk_add`, `d_iCocycles` and `cocyclesMk_iCocycles` next to
`iCocycles_mk`; `π_cocyclesMk_d`, `π_cocyclesMk_eq_zero_of_eq_d` and
`π_add_eq_zero_of_add_eq_d` after `groupCohomology.π` (which Mathlib defines only after
`end groupCohomology`); and the root-level `groupCohomology_induction_on_cocyclesMk` directly
after `groupCohomology_induction_on`, whose name it mirrors (unlike Mathlib's, it needs no
`set_option backward.isDefEq.respectTransparency false`).

Mathlib's element-level cohomology API stops at low degree (`H1π_eq_zero_iff`,
`H2π_eq_zero_iff`); computing with connecting maps in degree `n` needs, uniformly:
`cocyclesMk` is additive; every cocycle is `cocyclesMk` of its underlying cochain (so
`groupCohomology_induction_on` can be run on explicit cochains); and the class of a
coboundary vanishes, also in the additive form `u + t = d p → [u] + [t] = 0`.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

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

/-- Every cocycle is `cocyclesMk` of its underlying cochain.  (Not `@[simp]`, like
`iCocycles_mk`: the left-hand side is not in simp-normal form.) -/
theorem cocyclesMk_iCocycles (z : cocycles A n) :
    cocyclesMk (iCocycles A n z) (d_iCocycles z) = z :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance (by rw [iCocycles_mk])

/-- The class of a coboundary vanishes, in every degree: if `f = d p` then `[f] = 0`. -/
theorem π_cocyclesMk_eq_zero_of_eq_d {f : (Fin (n + 1) → G) → A}
    (hf : inhomogeneousCochains.d A (n + 1) f = 0) {p : (Fin n → G) → A}
    (hp : f = inhomogeneousCochains.d A n p) : π A (n + 1) (cocyclesMk f hf) = 0 := by
  subst hp
  exact π_cocyclesMk_d p hf

/-- The class of a coboundary vanishes, in additive form: if `u + t = d p` then
`[u] + [t] = 0`.  This is the shape in which a sign chase between two cocycle
representatives is consumed. -/
theorem π_add_eq_zero_of_add_eq_d {u t : (Fin (n + 1) → G) → A}
    (hu : inhomogeneousCochains.d A (n + 1) u = 0) (ht : inhomogeneousCochains.d A (n + 1) t = 0)
    {p : (Fin n → G) → A} (hp : u + t = (inhomogeneousCochains A).d n (n + 1) p) :
    π A (n + 1) (cocyclesMk u hu) + π A (n + 1) (cocyclesMk t ht) = 0 := by
  rw [← map_add, ← cocyclesMk_add hu ht
    (by rw [hp, ← inhomogeneousCochains.d_def]; exact d_comp_d_apply p)]
  exact π_cocyclesMk_eq_zero_of_eq_d _ (by rw [hp, inhomogeneousCochains.d_def])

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
