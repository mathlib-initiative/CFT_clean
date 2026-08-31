/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ForMathlib.Algebra.Exact.Basic
import CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# For Mathlib: `groupCohomology.δ` on explicit representatives, in every degree

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean`,
directly after `δ_apply`.

Mathlib's `δ_apply` *consumes* the cochain witnesses `y` (a lift of the cocycle through
`g`) and `x` (with `f ∘ x = d y`); only degrees `0` and `1` get the packaged
`δ₀_apply` / `δ₁_apply`.  These lemmas complete the ladder: `δ_apply_of_comp_eq`
*produces* `x` (together with its cocycle property, so iterated connecting maps chain
without re-proving it) from a **chosen** lift `y` — the form needed whenever two
computations must share one lift, as in the `3 × 3` anticommutativity — and
`exists_δ_apply` is the fully existential corollary.

Also here: the applied form of `cochainsMap_id_f_hom_eq_compLeft` and the pointwise
chain-map property of the inhomogeneous differential, which every element-level δ
computation re-derives.

**Delete this file when the bump containing the PR lands.**
-/

universe u

open CategoryTheory ShortComplex

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The functorial cochain map of `φ` acts on a cochain by post-composition: the applied
form of `cochainsMap_id_f_hom_eq_compLeft`. -/
theorem cochainsMap_id_f_apply {A B : Rep k G} (φ : A ⟶ B) (i : ℕ)
    (w : (Fin i → G) → A) :
    (cochainsMap (MonoidHom.id G) φ).f i w = φ.hom ∘ w :=
  congr($(cochainsMap_id_f_hom_eq_compLeft φ i) w)

/-- The inhomogeneous-cochain differential commutes with post-composition by a morphism
of representations: the pointwise chain-map property of `cochainsMap`. -/
theorem d_comp_left {A B : Rep k G} (φ : A ⟶ B) {n : ℕ} (w : (Fin n → G) → A) :
    (inhomogeneousCochains B).d n (n + 1) (φ.hom ∘ w)
      = φ.hom ∘ (inhomogeneousCochains A).d n (n + 1) w := by
  simpa [LinearMap.compLeft] using
    congr($((cochainsMap (MonoidHom.id G) φ).comm n (n + 1)) w)

/-- `groupCohomology.δ` on an explicit representative, from a **chosen** lift.

For a short exact sequence `0 → X₁ →f X₂ →g X₃ → 0`, an `n`-cocycle `z` on `X₃`, and a
chosen cochain lift `y` with `g ∘ y = z`, there is `x : Gⁿ⁺¹ → X₁` with `f ∘ x = d y`
which is itself a cocycle, and `δ [z] = [x]`.  All-degree, witness-producing form of
`δ_apply`; factoring the choice of `y` out is what lets two computations share one
lift. -/
theorem δ_apply_of_comp_eq {X : ShortComplex (Rep k G)} (hX : X.ShortExact) {n : ℕ}
    {z : (Fin n → G) → X.X₃} (hz : inhomogeneousCochains.d X.X₃ n z = 0)
    {y : (Fin n → G) → X.X₂} (hy : X.g.hom ∘ y = z) :
    ∃ (x : (Fin (n + 1) → G) → X.X₁)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y)
      (_hx0 : inhomogeneousCochains.d X.X₁ (n + 1) x = 0),
      groupCohomology.δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) := by
  classical
  have hz' : (inhomogeneousCochains X.X₃).d n (n + 1) z = 0 := by
    rw [inhomogeneousCochains.d_def]; exact hz
  have hExact : Function.Exact X.f.hom X.g.hom :=
    (ShortExact.moduleCat_exact_iff_function_exact _).1
      (hX.exact.map (forget₂ (Rep k G) (ModuleCat k)))
  have hgy : (cochainsMap (MonoidHom.id G) X.g).f n y = z :=
    (cochainsMap_id_f_apply X.g n y).trans hy
  have hgdY : X.g.hom ∘ (inhomogeneousCochains X.X₂).d n (n + 1) y = 0 := by
    rw [← d_comp_left X.g y, hy]; exact hz'
  obtain ⟨x, hx⟩ := (hExact.comp_left ((inhomogeneousCochains X.X₂).d n (n + 1) y)).1 hgdY
  have hx' : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y := hx
  have hfinj : Function.Injective X.f.hom := (Rep.mono_iff_injective X.f).1 hX.mono_f
  have h9 : X.f.hom ∘ (inhomogeneousCochains X.X₁).d (n + 1) (n + 1 + 1) x = 0 := by
    rw [← d_comp_left X.f x, hx']
    exact d_comp_d_apply X.X₂ n y
  have hx0 : inhomogeneousCochains.d X.X₁ (n + 1) x = 0 := by
    rw [← inhomogeneousCochains.d_def]
    funext i
    have hi := congr_fun h9 i
    simp only [Function.comp_apply, Pi.zero_apply] at hi
    exact hfinj (hi.trans (map_zero _).symm)
  exact ⟨x, hx', hx0, δ_apply hX rfl z hz' y hgy x hx'⟩

/-- `groupCohomology.δ` on an explicit representative: fully existential form.  The
witnesses `y` and `x` of `δ_apply` always exist. -/
theorem exists_δ_apply {X : ShortComplex (Rep k G)} (hX : X.ShortExact) {n : ℕ}
    (z : (Fin n → G) → X.X₃) (hz : inhomogeneousCochains.d X.X₃ n z = 0) :
    ∃ (y : (Fin n → G) → X.X₂) (x : (Fin (n + 1) → G) → X.X₁)
      (_hy : X.g.hom ∘ y = z)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y),
      groupCohomology.δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) := by
  obtain ⟨y, hy⟩ := ((Rep.epi_iff_surjective X.g).1 hX.epi_g).comp_left z
  obtain ⟨x, hx, _, h⟩ := δ_apply_of_comp_eq hX hz hy
  exact ⟨y, x, hy, hx, h⟩

end groupCohomology
