/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.Algebra.Homology.ConcreteCategory
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# For Mathlib: `groupCohomology.δ` on explicit representatives, in every degree

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean`,
directly after `δ_apply`.

Mathlib's `δ_apply` *consumes* the cochain witnesses `y` (a lift of the cocycle through
`g`) and `x` (with `f ∘ x = d y`); only degrees `0` and `1` get the packaged
`δ₀_apply` / `δ₁_apply`.  These lemmas complete the ladder in the same two-tier shape
Mathlib's own file uses (general concrete-category fact, thin `groupCohomology`
restatement): `exists_δ_apply_of_comp_eq` *produces* `x` from a **chosen** lift `y` — the form
needed whenever two computations must share one lift, as in the `3 × 3`
anticommutativity — as a wrapper over the staged
`ShortComplex.ShortExact.exists_δ_apply_of_g_eq`, and `exists_δ_apply` is the fully
existential corollary.  `x`'s cocycle property is not an extra conjunct: it is
recoverable by name via `d_eq_zero_of_comp_eq_d`, the extracted form of the obligation
`cocyclesMkOfCompEqD` proves internally (in the Mathlib PR, `cocyclesMkOfCompEqD` would
be redefined through it); `iCocycles_cocyclesMkOfCompEqD` is its missing projection
lemma.  `exists_δ_δ_apply` chains two connecting maps on one chosen lift, returning the whole
two-step staircase; its second sequence is given as `ShortComplex.mk f g _` with
`g : Y₂ ⟶ X.X₁`, so that `δ hX ≫ δ hY` typechecks on the nose.

Also here: the applied forms of `cochainsMap_id_f_hom_eq_compLeft` and of
`(cochainsMap (MonoidHom.id G) φ).comm`, which every element-level δ computation
re-derives.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

universe u

open CategoryTheory ShortComplex

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The functorial cochain map of `φ` acts on a cochain by post-composition: the applied
form of `cochainsMap_id_f_hom_eq_compLeft`. -/
theorem cochainsMap_id_f_apply {A B : Rep k G} (φ : A ⟶ B) (i : ℕ)
    (w : (Fin i → G) → A) :
    ((cochainsMap (MonoidHom.id G) φ).f i).hom w = φ.hom ∘ w :=
  congr($(cochainsMap_id_f_hom_eq_compLeft φ i) w)

/-- The inhomogeneous-cochain differential commutes with post-composition by a morphism
of representations: the applied form of `(cochainsMap (MonoidHom.id G) φ).comm`. -/
theorem cochainsMap_id_comm_apply {A B : Rep k G} (φ : A ⟶ B) {n : ℕ} (w : (Fin n → G) → A) :
    ((inhomogeneousCochains B).d n (n + 1)).hom (φ.hom ∘ w)
      = φ.hom ∘ ((inhomogeneousCochains A).d n (n + 1)).hom w := by
  simpa [LinearMap.compLeft] using congr($((cochainsMap (MonoidHom.id G) φ).comm n (n + 1)) w)

variable {X : ShortComplex (Rep k G)}

/-- A cochain `x` with `f ∘ x = d y` is a cocycle: the named form of the obligation
proved anonymously inside `cocyclesMkOfCompEqD`, so that consumers chaining connecting
maps can recover the cocycle property of the witness by name. -/
theorem d_eq_zero_of_comp_eq_d (hX : X.ShortExact) {i j : ℕ} {y : (Fin i → G) → X.X₂}
    {x : (Fin j → G) → X.X₁} (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d i j y) :
    (inhomogeneousCochains.d X.X₁ j).hom x = 0 := by
  have := ((map_cochainsFunctor_shortExact hX).d_eq_zero_of_f_eq_d_apply i j y x (by simpa) (j + 1))
  simp only [ModuleCat.forget₂_obj, ModuleCat.forget₂_map, ConcreteCategory.hom_ofHom,
    AddMonoidHom.coe_ofClass] at this
  conv_lhs at this => enter [1, 1]; rw! [X.map_X₁ (cochainsFunctor k G)]
  -- Bare `simpa`, not `simpa using this`: the latter also normalises `this`, which leaves the
  -- two sides at different `Eq` type indices (`(X.map (cochainsFunctor k G)).X₁.X (j + 1)` vs
  -- `(Fin (j + 1) → G) → X.X₁`) — a mismatch the pretty-printer hides.
  simpa

/-- The underlying cochain of `cocyclesMkOfCompEqD hX hx` is `x`: the projection lemma
for the constructor that `δ_apply` is stated through.  (Not `@[simp]`, matching its
parent `iCocycles_mk`; the left-hand side is not in simp-normal form.) -/
theorem iCocycles_cocyclesMkOfCompEqD (hX : X.ShortExact) {i j : ℕ}
    {y : (Fin i → G) → X.X₂} {x : (Fin j → G) → X.X₁}
    (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d i j y) :
    iCocycles X.X₁ j (cocyclesMkOfCompEqD hX hx) = x :=
  iCocycles_mk _ _

/-- `groupCohomology.δ` on an explicit representative, from a **chosen** lift.

For a short exact sequence `0 → X₁ →f X₂ →g X₃ → 0`, an `n`-cocycle `z` on `X₃`, and a
chosen cochain lift `y` with `g ∘ y = z`, there is `x : Gⁿ⁺¹ → X₁` with `f ∘ x = d y`
and `δ [z] = [x]`.  All-degree, witness-producing form of `δ_apply`; factoring the
choice of `y` out is what lets two computations share one lift.  `x` is a cocycle by
`d_eq_zero_of_comp_eq_d hX hx`. -/
theorem exists_δ_apply_of_comp_eq (hX : X.ShortExact) {n : ℕ}
    {z : (Fin n → G) → X.X₃} (hz : inhomogeneousCochains.d X.X₃ n z = 0)
    {y : (Fin n → G) → X.X₂} (hy : X.g.hom ∘ y = z) :
    ∃ (x : (Fin (n + 1) → G) → X.X₁)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y),
      δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) := by
  have hz' : (inhomogeneousCochains X.X₃).d n (n + 1) z = 0 := by
    rw [inhomogeneousCochains.d_def]; exact hz
  exact (map_cochainsFunctor_shortExact hX).exists_δ_apply_of_g_eq n (n + 1) rfl z hz' y
    ((cochainsMap_id_f_apply X.g n y).trans hy) (n + 2) (by simp)

/-- `groupCohomology.δ` on an explicit representative: fully existential form.  The
witnesses `y` and `x` of `δ_apply` always exist. -/
theorem exists_δ_apply (hX : X.ShortExact) {n : ℕ}
    (z : (Fin n → G) → X.X₃) (hz : inhomogeneousCochains.d X.X₃ n z = 0) :
    ∃ (y : (Fin n → G) → X.X₂) (x : (Fin (n + 1) → G) → X.X₁)
      (_hy : X.g.hom ∘ y = z)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y),
      δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) := by
  obtain ⟨y, hy⟩ := ((Rep.epi_iff_surjective X.g).1 hX.epi_g).comp_left z
  obtain ⟨x, hx, h⟩ := exists_δ_apply_of_comp_eq hX hz hy
  exact ⟨y, x, hy, hx, h⟩

/-- Two consecutive connecting maps on a chosen representative.

For short exact sequences `X` and `Y` with `Y.X₃ = X.X₁` — spelled by giving `Y` as
`ShortComplex.mk f g _` with `g : Y₂ ⟶ X.X₁`, so that the composite `δ hX ≫ δ hY`
typechecks on the nose — an `n`-cocycle `z` on `X.X₃` and a chosen lift `y` of it through
`X.g` determine the whole two-step staircase: `w` with `X.f ∘ w = d y`, a lift `c` of `w`
through `g`, and `u` with `f ∘ u = d c`; and `(δ ≫ δ) [z] = [u]`.  Two such staircases
from one common lift are what a `3 × 3` anticommutativity argument compares. -/
theorem exists_δ_δ_apply (hX : X.ShortExact)
    {Y₁ Y₂ : Rep k G} {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ X.X₁} {hfg : f ≫ g = 0}
    (hY : (ShortComplex.mk f g hfg).ShortExact) {n : ℕ}
    {z : (Fin n → G) → X.X₃} (hz : inhomogeneousCochains.d X.X₃ n z = 0)
    {y : (Fin n → G) → X.X₂} (hy : X.g.hom ∘ y = z) :
    ∃ (w : (Fin (n + 1) → G) → X.X₁) (c : (Fin (n + 1) → G) → Y₂)
      (u : (Fin (n + 2) → G) → Y₁)
      (_hw : X.f.hom ∘ w = (inhomogeneousCochains X.X₂).d n (n + 1) y)
      (_hc : g.hom ∘ c = w)
      (hu : f.hom ∘ u = (inhomogeneousCochains Y₂).d (n + 1) (n + 2) c),
      (δ hX n (n + 1) rfl ≫ δ hY (n + 1) (n + 2) rfl).hom (π X.X₃ n (cocyclesMk z hz))
        = π Y₁ (n + 2) (cocyclesMkOfCompEqD hY hu) := by
  obtain ⟨w, hw, step₁⟩ := exists_δ_apply_of_comp_eq hX hz hy
  obtain ⟨c, hc⟩ := ((Rep.epi_iff_surjective _).1 hY.epi_g).comp_left w
  obtain ⟨u, hu, step₂⟩ := exists_δ_apply_of_comp_eq hY (d_eq_zero_of_comp_eq_d hX hw) hc
  exact ⟨w, c, u, hw, hc, hu, by rw [ModuleCat.comp_apply, step₁, step₂]⟩

end groupCohomology
