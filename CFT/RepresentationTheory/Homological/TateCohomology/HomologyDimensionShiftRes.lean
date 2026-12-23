/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
/-
Restricted whole-group homology dimension shift: the coefficient-preserving
iterated connecting map of the *restriction to a subgroup* of the shiftDown short
exact sequence, and its base-degree injectivity.
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Restricted homology dimension shift `δ^p` over a subgroup `H ≤ G`

This is the group-*homology* dual of the **restricted** cohomology dimension
shift `TateCohomology.shiftUpIter_δ` (`DimensionShift.lean`), the tool consumed by
the Mackey/double-coset reduction (the cohomology template
`res_cor_eq_sum_dcTerm` uses `shiftUpIter_δ A V`, *not* the whole-group
`shiftUpIter_δ_G`).

`TateCohomology.shiftDownIter_δ_G` (`HomologyDimensionShift.lean`) is the
whole-group homology shift `Hₙ₊ₚ(G, A) → Hₙ(G, A₋ₚ)`; it is the dual of the
whole-group `shiftUpIter_δ_G` and is the tool for the *endomorphism* identity
`cor ∘ res = [G:H]`.  The Mackey/double-coset identity
`corHomology A H n ≫ resHomology A U n : Hₙ(H, A|_H) → Hₙ(U, A|_U)` runs between
two *different* subgroups, so it needs the **restricted** shift over each subgroup:
the connecting map of the shiftDown SES *restricted to `H`*, coefficients
`Rep.res H.subtype (shiftDownIter A p)` — the exact homology dual of
`shiftUpIter_δ A H`, whose coefficients are `Rep.res H.subtype (shiftUpIter A p)`.

The variance at the boundary is the same as in `HomologyDimensionShift.lean`: the
positive-degree acyclicity `isZero_groupHomology_ind` (`Hₘ₊₁(H, Ind_G A) = 0`)
makes the (degree-lowering) homology `δ` **mono** at the base degree — hence the
Mackey reduction closes by `cancel_mono` of the restricted source `δ`.

## Main declarations

* `shiftDownShortComplex_res_shortExact` — restriction of the shiftDown SES to `H`
  is short exact.
* `shiftDown_δ_res_mono` / `shiftDown_δ_res_iso` — the single-step restricted
  connecting map `δ : Hₙ₊₁(H, A|_H) → Hₙ(H, (shiftDown A)|_H)` is mono for every
  `n`, iso for `n ≥ 1`.
* `shiftDownIter_δ_res` — the `p`-fold iterated restricted connecting map
  `Hₙ₊ₚ(H, A|_H) ⟶ Hₙ(H, (shiftDownIter A p)|_H)`.
* `shiftDownIter_δ_res_iso` — iso for `n ≥ 1`.
* `shiftDownIter_δ_res_mono` — mono at the base degree `n = 0`.

-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); foundations:dim-shift;
--   foundations:cor-res (Cor. 1.21)
-/

@[expose] public section

open CategoryTheory Limits

namespace TateCohomology

section HomologyDeltaShiftRes

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Restriction of the shiftDown SES to a subgroup is short exact.** Homology
analogue of `shiftUpShortComplex_res_shortExact`: `Rep.resFunctor H.subtype` is
exact, so it maps the whole-group SES `0 → shiftDown A → Ind_G A → A → 0` to a
short exact sequence of `Rep k ↥H`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftDownShortComplex_res_shortExact (A : Rep k G) (H : Subgroup G) :
    ((shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
  (shiftDownShortComplex_shortExact A).map_of_exact _

/-- **Single-step restricted homology dimension shift, mono.** For every `n` the
homology connecting map `δ : Hₙ₊₁(H, A|_H) → Hₙ(H, (shiftDown A)|_H)` of the
restriction to `H` of the shiftDown SES is a monomorphism, because
`Hₙ₊₁(H, (Ind_G A)|_H) = 0` (`isZero_groupHomology_ind`, positive-degree
homology-acyclicity of the restricted induced module).  Homology dual of
`shiftUp_δ_surjective`; the variance flips (mono, not epi) because the homology
`δ` lowers degree.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDown_δ_res_mono (A : Rep.{u} k G) (H : Subgroup G) (n : ℕ) :
    Mono (groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl) :=
  groupHomology.mono_δ_of_isZero (shiftDownShortComplex_res_shortExact A H) n
    (isZero_groupHomology_ind A H (n + 1) (Nat.succ_pos n))

/-- **Single-step restricted homology dimension shift, iso.** For `n ≥ 1` the
restricted connecting map `δ : Hₙ₊₁(H, A|_H) → Hₙ(H, (shiftDown A)|_H)` is an
isomorphism, from `Hₙ₊₁(H, (Ind_G A)|_H) = Hₙ(H, (Ind_G A)|_H) = 0`
(`isZero_groupHomology_ind`).  Homology dual of `shiftUp_δ_iso`.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDown_δ_res_iso (A : Rep.{u} k G) (H : Subgroup G) (n : ℕ) (hn : 0 < n) :
    IsIso (groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact groupHomology.isIso_δ_of_isZero (shiftDownShortComplex_res_shortExact A H) (m + 1)
    (isZero_groupHomology_ind A H (m + 2) (by omega))
    (isZero_groupHomology_ind A H (m + 1) (by omega))

/-- **Iterated restricted homology dimension shift** `δ^p : Hₙ₊ₚ(H, A|_H) →
Hₙ(H, (A₋ₚ)|_H)`, `A₋ₚ = shiftDownIter A p`.  Homology dual of `shiftUpIter_δ`,
built by recursion on `p`: `δ^0` is the identity (up to `n + 0 = n`), and
`δ^{p+1}` composes the iterate `δ^p : H₍ₙ₊₁₎₊ₚ(H, A|_H) → Hₙ₊₁(H, (A₋ₚ)|_H)`
(degree bookkeeping `n + (p+1) = (n+1) + p`) with the single-step restricted
connecting map `Hₙ₊₁(H, (A₋ₚ)|_H) →[δ] Hₙ(H, ((shiftDown A₋ₚ))|_H)`, followed by the explicit
transport `eqToHom` along `shiftDownIter_succ` to `Hₙ(H, (A₋₍ₚ₊₁₎)|_H)` (so that
neither the definition nor its consumers have to unfold the recursive `shiftDownIter`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter_δ_res (A : Rep.{u} k G) (H : Subgroup G) :
    (n p : ℕ) → (groupHomology ((Rep.resFunctor H.subtype).obj A) (n + p) ⟶
      groupHomology ((Rep.resFunctor H.subtype).obj (shiftDownIter A p)) n)
  | n, 0 => eqToHom (by rw [shiftDownIter_zero, Nat.add_zero])
  | n, (p + 1) =>
      eqToHom (show groupHomology ((Rep.resFunctor H.subtype).obj A) (n + (p + 1)) =
            groupHomology ((Rep.resFunctor H.subtype).obj A) ((n + 1) + p) by congr 1; omega) ≫
        shiftDownIter_δ_res A H (n + 1) p ≫
          groupHomology.δ
            (shiftDownShortComplex_res_shortExact (shiftDownIter A p) H) (n + 1) n rfl ≫
            eqToHom (congrArg (fun B => groupHomology ((Rep.resFunctor H.subtype).obj B) n)
              (shiftDownIter_succ A p).symm)

/-- **Iterated restricted homology dimension shift, iso.** For `n ≥ 1`,
`δ^p : Hₙ₊ₚ(H, A|_H) → Hₙ(H, (A₋ₚ)|_H)` is an isomorphism: every single step lives
at a degree `≥ n ≥ 1`, where `shiftDown_δ_res_iso` applies.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftDownIter_δ_res_iso (A : Rep.{u} k G) (H : Subgroup G) (n p : ℕ) (hn : 0 < n) :
    IsIso (shiftDownIter_δ_res A H n p) := by
  induction p generalizing n with
  | zero => rw [shiftDownIter_δ_res]; infer_instance
  | succ p ih =>
    rw [shiftDownIter_δ_res]
    have h1 : IsIso (shiftDownIter_δ_res A H (n + 1) p) := ih (n + 1) (Nat.succ_pos n)
    have h2 : IsIso (groupHomology.δ
        (shiftDownShortComplex_res_shortExact (shiftDownIter A p) H) (n + 1) n rfl) :=
      shiftDown_δ_res_iso _ H n hn
    infer_instance

/-- **Iterated restricted homology dimension shift, base-degree mono.** At the base
degree `n = 0`, `δ^p : Hₚ(H, A|_H) → H₀(H, (A₋ₚ)|_H)` is a monomorphism (homology
dual of `shiftUpIter_δ_surjective`): the innermost single step is at degree `0`,
where `shiftDown_δ_res_mono` gives mono, and every outer step is at a degree `≥ 1`,
where `shiftDownIter_δ_res_iso` gives iso.  This mono is the coefficient-preserving
`cancel_mono` engine for the all-degree reduction of the homology Mackey identity.
-- blueprint.tex foundations:dim-shift (Prop.); foundations:ind-acyclic (Prop. 1.10) -/
lemma shiftDownIter_δ_res_mono (A : Rep.{u} k G) (H : Subgroup G) (p : ℕ) :
    Mono (shiftDownIter_δ_res A H 0 p) := by
  induction p with
  | zero => rw [shiftDownIter_δ_res]; infer_instance
  | succ p _ =>
    rw [shiftDownIter_δ_res]
    have h1 : IsIso (shiftDownIter_δ_res A H (0 + 1) p) :=
      shiftDownIter_δ_res_iso A H 1 p Nat.one_pos
    have h2 : Mono (groupHomology.δ
        (shiftDownShortComplex_res_shortExact (shiftDownIter A p) H) (0 + 1) 0 rfl) :=
      shiftDown_δ_res_mono _ H 0
    infer_instance

end HomologyDeltaShiftRes

end TateCohomology
