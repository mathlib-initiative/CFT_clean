/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingUnbounded

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA''Pos


/-!
# Degree-`0` and positive-range exactness at `Θⁿ(G,A'')` for the unbounded
general-`k` level-compact Tate LES (`\label{cf:tate-les-lc}`(ii))

Task `class-formations-6-5-5-4-2-1-4-1-1-2-2`.  Under exactly the hypotheses of
`tateLES_twoSided_unbounded` (general `CommRing k`, `UNSurjHyp`, and short
exactness `hSE`; **no** `IsDiscrete A`, **no** specialisation to `ℤ`), and with
the unbounded connecting family `δ := tateδUnbounded …` and its composite-zero
certificate `hz2 := tateLESMapj_comp_tateδUnbounded …`
(`TateLESConnectingUnbounded.lean`), this module proves the `(b2⁰,⁺)` deliverable:

* exactness at `Θⁿ(G,A'')` for `n ≥ 0`
  (`tateδUnbounded_exact_at_A''_nonneg`).

## Reduction

The non-negative range splits along the case structure of the connecting family
`tateδUnbounded` itself, whose two branches at `n ≥ 0` use *different* machinery:

* `n = 0` — the degree-`0` seam node `Θ⁰(G,A) →ʲ Θ⁰(G,A'') →ᵟ⁰ Θ¹(G,A')`, where
  `δ = tateδ0Gen` (up to `eqToHom` reindexing on `Θ¹(A')`); exactness reproves
  the `IsDiscrete`-flavoured model `tateδ0_exact_at_A''` against the general seam
  `tateδ0Gen`, i.e. the general-`k` node `tateδ0Gen_exact_at_A''`
  (`TateDeltaZeroConcreteGen.lean`).  Proved in
  `tateδUnbounded_exact_at_A''_zero`.
* `n ≥ 1` — the positive range, where `tateProfinite _ n` is the continuous
  cohomology of the discrete module and `δ = tateδPosGen`; exactness is the
  finiteness-free continuous-cochain quotient-node LES exactness, already proved
  in `tateLES_exact_at_A''_pos` (`TateLESExactA''Pos.lean`).  Transported to the
  `tateδUnbounded` family via `tateδUnbounded_pos`.

The assembly `tateδUnbounded_exact_at_A''_nonneg` performs the (genuine,
machinery-splitting) case analysis and is itself `sorry`-free.

-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ(G,A''), n ≥ 0, general k)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)
  (hSE : (ShortComplex.mk i j hij).ShortExact)

/-- **Degree-`0` seam exactness at `Θ⁰(G,A'')`, general `k`** (deliverable
`(b2⁰)`; `\label{cf:tate-les-lc}`(ii)).  The seam short complex
`Θ⁰(G,A) →ʲ Θ⁰(G,A'') →ᵟ⁰ Θ¹(G,A')` for the unbounded connecting family
`tateδUnbounded … 0` (which is `tateδ0Gen` up to `eqToHom` reindexing on
`Θ¹(A')`) is exact at `Θ⁰(G,A'')`.

This is the general-`k` port of the `IsDiscrete A`-flavoured model
`tateδ0_exact_at_A''` (`TateDeltaZeroConcrete.lean`), stated directly against the
unbounded family so that the assembly below is a plain case split. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ⁰(G,A''), degree 0, general k)
theorem tateδUnbounded_exact_at_A''_zero :
    (ShortComplex.mk
        (tateLESMapj A A'' j 0)
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0)
        (tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
          0)).Exact := by
  -- `tateδUnbounded … 0` unfolds (via `dif_neg`/`dif_pos rfl`, `eqToHom_refl`) to the
  -- general degree-`0` seam `tateδ0Gen …` post-composed with the degree cast
  -- `Θ¹(A') = Θ⁰⁺¹(A')`.
  have hδ0 : tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0
      = tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
        ≫ eqToHom (show tateProfinite A' 1 = tateProfinite A' (0 + 1) by norm_num) := by
    rw [tateδUnbounded, dite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1), dite_eq_left rfl]
    simp only [eqToHom_refl, Category.id_comp]
  -- Transport the general-`k` seam exactness across the short-complex iso built from the
  -- degree cast on `Θ¹(A')` (the `δ`-target node); the `j`-source/`A''` nodes are refl.
  refine ShortComplex.exact_of_iso ?_
    (tateδ0Gen_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h hSE)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (eqToIso (show tateProfinite A' 1 = tateProfinite A' (0 + 1) by norm_num))
    ?_ ?_
  · -- j-square: `tateLESMapj … 0 ≫ 𝟙 = 𝟙 ≫ tateLESMapj … 0`.
    simp
  · -- δ-square: `tateδ0Gen … ≫ eqToHom = 𝟙 ≫ tateδUnbounded … 0`.
    dsimp only [Iso.refl_hom, eqToIso.hom]
    rw [Category.id_comp, hδ0]

/-- **Positive-range exactness at `Θⁿ(G,A'')`, general `k`** (deliverable
`(b2⁺)`; `\label{cf:tate-les-lc}`(ii)).  For `n ≥ 1`, the short complex
`Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` for the unbounded connecting family
`tateδUnbounded … n` (which is `tateδPosGen` in this range) is exact at
`Θⁿ(G,A'')`.

In the positive range `tateProfinite _ n` is the continuous cohomology of the
discrete module and `δ = tateδPosGen`, so exactness is the finiteness-free
continuous-cochain quotient-node LES exactness `tateLES_exact_at_A''_pos`
(`TateLESExactA''Pos.lean`), transported to the `tateδUnbounded` family via
`tateδUnbounded_pos`. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ(G,A''), n ≥ 1, general k)
theorem tateδUnbounded_exact_at_A''_pos (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk
        (tateLESMapj A A'' j n)
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  -- Fix the (mathematically vacuous) discrete topology on `k` the positive
  -- machinery lives under; the Tate objects/maps are topology-free.
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  -- In the positive range `tateδUnbounded … n = tateδPosGen … n hn`.
  have hδ : tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      = tateδPosGen i j hij hA' hA hA'' hSE n hn :=
    tateδUnbounded_pos i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  -- Positive-range exactness against `tateδPosGen`.
  have hexactPos := tateLES_exact_at_A''_pos i j hij hA' hA hA'' hSE n hn
  -- Convert the `tateδPosGen` complex to the `tateδUnbounded` complex (identity on objects).
  have e :
      (ShortComplex.mk (tateLESMapj A A'' j n)
          (tateδPosGen i j hij hA' hA hA'' hSE n hn)
          (tateLESMapj_comp_tateδPosGen i j hij hA' hA hA'' hSE n hn)) ≅
        (ShortComplex.mk
          (tateLESMapj A A'' j n)
          (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
          (tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; exact hδ)
  exact ShortComplex.exact_of_iso e hexactPos

/-- **`(b2⁰,⁺)`: exactness at `Θⁿ(G,A'')` for `n ≥ 0`** of the unbounded
general-`k` level-compact Tate LES (`\label{cf:tate-les-lc}`(ii)).  For every
`n ≥ 0`, the short complex `Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` for the
connecting family `δ := tateδUnbounded …` (composite-zero
`hz2 := tateLESMapj_comp_tateδUnbounded …`) is exact at `Θⁿ(G,A'')`.

The proof case-splits on `n = 0` versus `n ≥ 1` — the two branches of
`tateδUnbounded` in the non-negative range use genuinely different machinery (the
degree-`0` seam node versus the positive continuous-cochain range), supplied by
`tateδUnbounded_exact_at_A''_zero` and `tateδUnbounded_exact_at_A''_pos`
respectively.  This assembly is `sorry`-free. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ(G,A''), n ≥ 0, general k)
theorem tateδUnbounded_exact_at_A''_nonneg (n : ℤ) (hn : 0 ≤ n) :
    (ShortComplex.mk
        (tateLESMapj A A'' j n)
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  rcases eq_or_lt_of_le hn with h0 | hpos
  · -- `n = 0`: the degree-`0` seam node.
    subst h0
    exact tateδUnbounded_exact_at_A''_zero i j hij hexact hmono hA' hA hA'' hi hj h hSE
  · -- `n ≥ 1`: the positive continuous-cochain range.
    exact tateδUnbounded_exact_at_A''_pos i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      (by omega)

end ClassFieldTheory
