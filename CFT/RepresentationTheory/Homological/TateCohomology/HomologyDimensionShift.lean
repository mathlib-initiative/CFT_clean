/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
/-
Whole-group homology dimension shift: the coefficient-preserving iterated
connecting map of the shiftDown short exact sequence and its base-degree
injectivity.
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Whole-group homology dimension shift `δ^p` over `G`

This is the group-*homology* dual of the whole-group cohomology dimension shift
`TateCohomology.shiftUpIter_δ_G` / `shiftUpIter_δ_G_surjective`
(`DimensionShift.lean`).

The cohomology template uses the shift-up SES `0 → A → Ind_G A → A₁ → 0`, whose
cohomology connecting map `δ : Hⁿ(G, A₁) → Hⁿ⁺¹(G, A)` *raises* degree and is
**epi** at the base degree `n = 0` — because `H¹(G, Ind_G A) = 0`
(`isZero_groupCohomology_ind_top`, positive-degree acyclicity).

The homology dual uses the shift-down SES
    `shiftDownShortComplex A : 0 → shiftDown A → Ind_G A → A → 0`
(`TateCohomology.shiftDownShortComplex`).  Mathlib's `groupHomology.δ` for this
SES *lowers* degree,
    `δ : Hₙ₊₁(G, A) ⟶ Hₙ(G, shiftDown A)`.
Its variance at the boundary is **dual** to cohomology: the positive-degree
acyclicity `isZero_groupHomology_ind_top` (`Hₘ₊₁(G, Ind_G A) = 0`) makes `δ`
**mono** for *every* `n` (`groupHomology.mono_δ_of_isZero`, whose hypothesis is
`IsZero (Hₙ₊₁(G, X₂))`), and an **iso** for `n ≥ 1` (`isIso_δ_of_isZero`).

It is genuinely **not epi** at the base degree `n = 0`: epi would require
`H₀(G, Ind_G A) = 0` (`groupHomology.epi_δ_of_isZero` at `n = 0`), which is *false*
— `H₀(G, Ind_G A) = (Ind_G A)_G ≠ 0`.  This is the honest homology correction of
the parent task's "epi at base degree" phrasing: the coefficient-preserving source
`δ` in homology is **mono** at base degree, so the all-degree reduction of the
homology Mackey identity closes by `cancel_mono` of this (still
coefficient-preserving, no non-exact functor `F`) source `δ` — the exact dual of
the cohomology `cancel_epi`.  See the module's `shiftDownIter_δ_G_mono`.

## Main declarations

* `shiftDown_δ_G_mono` — the single-step connecting map `δ : Hₙ₊₁(G, A) →
  Hₙ(G, shiftDown A)` is mono for every `n`.
* `shiftDown_δ_G_iso` — it is an iso for `n ≥ 1`.
* `shiftDownIter_δ_G` — the `p`-fold iterated coefficient-preserving connecting map
  `Hₙ₊ₚ(G, A) ⟶ Hₙ(G, shiftDownIter A p)`.
* `shiftDownIter_δ_G_iso` — iso for `n ≥ 1`.
* `shiftDownIter_δ_G_mono` — mono at the base degree `n = 0` (the `cancel_mono`
  engine for the homology Mackey reduction).

-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); foundations:dim-shift;
--   profinite-cohom:functor-limit (b)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory Limits

namespace TateCohomology

section HomologyDeltaShift

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Single-step homology dimension shift, mono.** For every `n` the homology
connecting map `δ : Hₙ₊₁(G, A) → Hₙ(G, shiftDown A)` of the defining shift-down
SES `0 → shiftDown A → Ind_G A → A → 0` is a *monomorphism*, because
`Hₙ₊₁(G, Ind_G A) = 0` (`isZero_groupHomology_ind_top`, positive-degree
homology-acyclicity of induced modules).  This is the homology dual of the
cohomology surjectivity `shiftUp_δ_G_surjective`; the variance flips (mono, not
epi) because the homology `δ` lowers degree.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDown_δ_G_mono (A : Rep.{u} k G) (n : ℕ) :
    Mono (groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl) :=
  groupHomology.mono_δ_of_isZero (shiftDownShortComplex_shortExact A) n
    (isZero_groupHomology_ind_top A n)

/-- **Single-step homology dimension shift, iso.** For `n ≥ 1` the connecting map
`δ : Hₙ₊₁(G, A) → Hₙ(G, shiftDown A)` is an isomorphism, from
`Hₙ₊₁(G, Ind_G A) = Hₙ(G, Ind_G A) = 0` (`isZero_groupHomology_ind_top`).  Homology
dual of `shiftUp_δ_G_iso`.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDown_δ_G_iso (A : Rep.{u} k G) (n : ℕ) (hn : 0 < n) :
    IsIso (groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact groupHomology.isIso_δ_of_isZero (shiftDownShortComplex_shortExact A) (m + 1)
    (isZero_groupHomology_ind_top A (m + 1)) (isZero_groupHomology_ind_top A m)

/-- **Iterated whole-group homology dimension shift** `δ^p : Hₙ₊ₚ(G, A) →
Hₙ(G, A₋ₚ)`, `A₋ₚ = shiftDownIter A p`.  Homology dual of `shiftUpIter_δ_G`, built
by recursion on `p`: `δ^0` is the identity (up to `n + 0 = n`), and `δ^{p+1}`
composes the iterate `δ^p : Hₙ₊₁₊ₚ(G, A) → Hₙ₊₁(G, A₋ₚ)` (degree bookkeeping
`n + (p+1) = (n+1) + p`) with the single-step connecting map
`Hₙ₊₁(G, A₋ₚ) →[δ] Hₙ(G, shiftDown A₋ₚ) = Hₙ(G, A₋₍ₚ₊₁₎)`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter_δ_G (A : Rep.{u} k G) :
    (n p : ℕ) → (groupHomology A (n + p) ⟶ groupHomology (shiftDownIter A p) n)
  | n, 0 => eqToHom (by rw [shiftDownIter_zero, Nat.add_zero])
  | n, (p + 1) =>
      eqToHom (show groupHomology A (n + (p + 1)) = groupHomology A ((n + 1) + p) by
          congr 1; omega) ≫
        shiftDownIter_δ_G A (n + 1) p ≫
          groupHomology.δ (shiftDownShortComplex_shortExact (shiftDownIter A p)) (n + 1) n rfl

/-- **Iterated homology dimension shift, iso.** For `n ≥ 1`, `δ^p : Hₙ₊ₚ(G, A) →
Hₙ(G, A₋ₚ)` is an isomorphism (homology dual of `shiftUpIter_δ_G_iso`): every
single step lives at a degree `≥ n ≥ 1`, where `shiftDown_δ_G_iso` applies.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftDownIter_δ_G_iso (A : Rep.{u} k G) (n p : ℕ) (hn : 0 < n) :
    IsIso (shiftDownIter_δ_G A n p) := by
  induction p generalizing n with
  | zero => rw [shiftDownIter_δ_G]; infer_instance
  | succ p ih =>
    rw [shiftDownIter_δ_G]
    have h1 : IsIso (shiftDownIter_δ_G A (n + 1) p) := ih (n + 1) (Nat.succ_pos n)
    have h2 : IsIso (groupHomology.δ (shiftDownShortComplex_shortExact (shiftDownIter A p))
        (n + 1) n rfl) := shiftDown_δ_G_iso _ n hn
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h1 h2)

/-- **Iterated homology dimension shift, base-degree mono.** At the base degree
`n = 0`, `δ^p : Hₚ(G, A) → H₀(G, A₋ₚ)` is a *monomorphism* (homology dual of the
cohomology surjectivity `shiftUpIter_δ_G_surjective`): the innermost single step is
at degree `0`, where `shiftDown_δ_G_mono` gives mono, and every outer step is at a
degree `≥ 1`, where `shiftDownIter_δ_G_iso` gives iso.  This mono — genuinely mono,
not epi, because `H₀(G, Ind_G A) ≠ 0` — is the coefficient-preserving `cancel_mono`
engine for the all-degree reduction of the homology Mackey identity, the exact dual
of the cohomology `cancel_epi` of `shiftUpIter_δ_G`.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDownIter_δ_G_mono (A : Rep.{u} k G) (p : ℕ) :
    Mono (shiftDownIter_δ_G A 0 p) := by
  induction p with
  | zero => rw [shiftDownIter_δ_G]; infer_instance
  | succ p _ =>
    rw [shiftDownIter_δ_G]
    have h1 : IsIso (shiftDownIter_δ_G A (0 + 1) p) :=
      shiftDownIter_δ_G_iso A 1 p Nat.one_pos
    have h2 : Mono (groupHomology.δ (shiftDownShortComplex_shortExact (shiftDownIter A p))
        (0 + 1) 0 rfl) := shiftDown_δ_G_mono _ 0
    have hrec : Mono (shiftDownIter_δ_G A (0 + 1) p) := inferInstance
    exact mono_comp' inferInstance (mono_comp' hrec h2)

end HomologyDeltaShift

end TateCohomology
