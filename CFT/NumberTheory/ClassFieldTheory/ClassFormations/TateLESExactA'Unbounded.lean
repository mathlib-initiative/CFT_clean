/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingUnbounded


/-!
# Degree-`0` and positive-range exactness at `Θⁿ⁺¹(G,A')` for the unbounded
general-`k` level-compact Tate LES (`\label{cf:tate-les-lc}`(ii))

Task `class-formations-6-5-5-4-2-1-4-1-1-2-3`.  Under exactly the hypotheses of
`tateLES_twoSided_unbounded` (general `CommRing k`, `UNSurjHyp`, and short
exactness `hSE`; **no** `IsDiscrete A`, **no** specialisation to `ℤ`), and with
the unbounded connecting family `δ := tateδUnbounded …` and its composite-zero
certificate `hz3 := tateδUnbounded_comp_tateLESMapι …`
(`TateLESConnectingUnbounded.lean`), this module proves the `(b3⁰,⁺)` deliverable:

* exactness at `Θⁿ⁺¹(G,A')` for `n ≥ 0`
  (`tateδUnbounded_exact_at_A'_nonneg`).

## Reduction

The non-negative range splits along the case structure of the connecting family
`tateδUnbounded` itself, whose two branches at `n ≥ 0` use *different* machinery:

* `n = 0` — the degree-`0` seam node `Θ⁰(G,A'') →ᵟ⁰ Θ¹(G,A')`, where
  `δ = tateδ0Gen` (up to `eqToHom` reindexing); exactness reproves the
  `IsDiscrete`-flavoured model `tateδ0_exact_at_A'`
  (`class-formations-6-5-5-4-2-1-4-1-2-5`) against the general seam
  `tateδ0Gen`.  Deferred to child `…-3-1`
  (`tateδUnbounded_exact_at_A'_zero`).
* `n ≥ 1` — the positive range, where `tateProfinite _ n` is the filtered colimit
  of the finite-layer group cohomology and `δ = tateδPosGen`; exactness comes
  from the Mathlib group-cohomology LES at each layer plus exactness of filtered
  colimits.  Proved in `tateδUnbounded_exact_at_A'_pos` (child `…-3-2`) by
  transporting the continuous-cochain LES connecting-node exactness
  (`ShortComplex.ShortExact.homology_exact₁` of
  `map_forgottenContCochainComplex_shortExact`) across the endpoint bridges
  `tateProfiniteForgottenContIso`.

The assembly `tateδUnbounded_exact_at_A'_nonneg` performs the (genuine, machinery-
splitting) case analysis and is itself `sorry`-free.

-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ⁺¹(G,A'), n ≥ 0, general k)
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

/-- **Degree-`0` seam exactness at `Θ¹(G,A')`, general `k`** (deliverable
`(b3⁰)`; `\label{cf:tate-les-lc}`(ii)).  The seam short complex
`Θ⁰(G,A'') →ᵟ⁰ Θ¹(G,A') →ⁱ Θ¹(G,A)` for the unbounded connecting family
`tateδUnbounded … 0` (which is `tateδ0Gen` up to `eqToHom` reindexing) is exact
at `Θ¹(G,A')`.

This is the general-`k` port of the `IsDiscrete A`-flavoured model
`tateδ0_exact_at_A'` (`TateDeltaZeroConcrete.lean`), stated directly against the
unbounded family so that the assembly below is a plain case split. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ¹(G,A'), degree 0, general k)
theorem tateδUnbounded_exact_at_A'_zero :
    (ShortComplex.mk
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0)
        (tateLESMapι A' A i (0 + 1))
        (tateδUnbounded_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
          0)).Exact := by
  -- `tateδUnbounded … 0` unfolds (via `dif_neg`/`dif_pos rfl`, `eqToHom_refl`) to the
  -- general degree-`0` seam `tateδ0Gen …` post-composed with the degree cast
  -- `Θ¹(A') = Θ⁰⁺¹(A')`.
  have hδ0 : tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0
      = tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
        ≫ eqToHom (show tateProfinite A' 1 = tateProfinite A' (0 + 1) by norm_num) := by
    rw [tateδUnbounded, dite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1), dite_eq_left rfl]
    simp only [eqToHom_refl, Category.id_comp]
  -- Degree-cast naturality of `tateProfiniteMap = tateLESMapι` across `1 = 0 + 1`.
  have key : ∀ {a b : ℤ} (hab : a = b),
      eqToHom (show tateProfinite A' a = tateProfinite A' b by rw [hab])
          ≫ tateProfiniteMap A' A i b
        = tateProfiniteMap A' A i a
          ≫ eqToHom (show tateProfinite A a = tateProfinite A b by rw [hab]) := by
    intro a b hab; subst hab; simp
  -- Transport the general-`k` seam exactness across the short-complex iso built from the
  -- degree cast on `Θ¹(A')`/`Θ¹(A)`.
  refine ShortComplex.exact_of_iso ?_
    (tateδ0Gen_exact_at_A' i j hij hexact hmono hA' hA hA'' hi hj h hSE)
  refine ShortComplex.isoMk (Iso.refl _)
    (eqToIso (show tateProfinite A' 1 = tateProfinite A' (0 + 1) by norm_num))
    (eqToIso (show tateProfinite A 1 = tateProfinite A (0 + 1) by norm_num))
    ?_ ?_
  · -- δ-square: `𝟙 ≫ tateδUnbounded … 0 = tateδ0Gen … ≫ eqToHom`.
    simp only [Iso.refl_hom, eqToIso.hom, Category.id_comp]
    exact hδ0
  · -- ι-square: degree-cast naturality of `tateLESMapι = tateProfiniteMap`.
    simp only [eqToIso.hom]
    exact key (show (1 : ℤ) = 0 + 1 by norm_num)

/-- **Positive-range exactness at `Θⁿ⁺¹(G,A')`, general `k`** (deliverable
`(b3⁺)`; `\label{cf:tate-les-lc}`(ii)).  For `n ≥ 1`, the short complex
`Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` for the unbounded connecting family
`tateδUnbounded … n` (which is `tateδPosGen` in this range) is exact at
`Θⁿ⁺¹(G,A')`.

In the positive range `tateProfinite _ n` is the filtered colimit of the
finite-layer group cohomology and `δ` is the colimit of the finite-layer
connecting maps, so exactness follows from the Mathlib group-cohomology LES at
each layer and exactness of filtered colimits (the `Rep ℤ G` template in
`TateLES.lean`, re-homed to general-`k` level-compact). -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ⁺¹(G,A'), n ≥ 1, general k)
theorem tateδUnbounded_exact_at_A'_pos (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapι A' A i (n + 1))
        (tateδUnbounded_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  -- Fix the (mathematically vacuous) discrete topology on `k` the positive
  -- machinery lives under; the Tate objects/maps are topology-free.
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  -- In the positive range `tateδUnbounded … n = tateδPosGen … n hn`.
  have hδ : tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      = tateδPosGen i j hij hA' hA hA'' hSE n hn :=
    tateδUnbounded_pos i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  -- Exactness against `tateδPosGen`, transported from the continuous-cochain LES.
  have hSEc := map_forgottenContCochainComplex_shortExact hSE hA.isDiscrete
  have hij' : (ComplexShape.up ℕ).Rel n.toNat (n + 1).toNat := by
    rw [ComplexShape.up_Rel]; omega
  have hsrc := hSEc.homology_exact₁ n.toNat (n + 1).toNat hij'
  -- `δPos ≡ iso_A''.hom ≫ δ_cont ≫ iso_A'.inv`, so `δPos ≫ iso_A'.hom = iso_A''.hom ≫ δ_cont`.
  have sq1 : tateδPosGen i j hij hA' hA hA'' hSE n hn ≫
        (tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega)).hom
      = (tateProfiniteForgottenContIso A'' hA''.isDiscrete n hn).hom ≫
        ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat (by omega) := by
    rw [tateδPosGen, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- coefficient-map naturality of the endpoint bridge.
  have sq2 : tateLESMapι A' A i (n + 1) ≫
        (tateProfiniteForgottenContIso A hA.isDiscrete (n + 1) (by omega)).hom
      = (tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega)).hom ≫
        (forgottenContCohomologyFunctor (n + 1).toNat).map i := by
    rw [tateLESMapι]
    exact tateProfiniteForgottenContIso_naturality A' A hA'.isDiscrete hA.isDiscrete i (n + 1)
      (by omega)
  have hexactPos :
      (ShortComplex.mk (tateδPosGen i j hij hA' hA hA'' hSE n hn)
          (tateLESMapι A' A i (n + 1))
          (tateδPosGen_comp_tateLESMapι i j hij hA' hA hA'' hSE n hn)).Exact :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk
        (tateProfiniteForgottenContIso A'' hA''.isDiscrete n hn)
        (tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega))
        (tateProfiniteForgottenContIso A hA.isDiscrete (n + 1) (by omega))
        sq1.symm sq2.symm).symm hsrc
  -- The two complexes differ only in `δ`, identified by `hδ`.
  convert hexactPos using 2

/-- **`(b3⁰,⁺)`: exactness at `Θⁿ⁺¹(G,A')` for `n ≥ 0`** of the unbounded
general-`k` level-compact Tate LES (`\label{cf:tate-les-lc}`(ii)).  For every
`n ≥ 0`, the short complex `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` for the
connecting family `δ := tateδUnbounded …` (composite-zero
`hz3 := tateδUnbounded_comp_tateLESMapι …`) is exact at `Θⁿ⁺¹(G,A')`.

The proof case-splits on `n = 0` versus `n ≥ 1` — the two branches of
`tateδUnbounded` in the non-negative range use genuinely different machinery (the
degree-`0` seam node versus the positive filtered colimit), supplied by
`tateδUnbounded_exact_at_A'_zero` and `tateδUnbounded_exact_at_A'_pos`
respectively.  This assembly is `sorry`-free. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ⁺¹(G,A'), n ≥ 0, general k)
theorem tateδUnbounded_exact_at_A'_nonneg (n : ℤ) (hn : 0 ≤ n) :
    (ShortComplex.mk
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapι A' A i (n + 1))
        (tateδUnbounded_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  rcases eq_or_lt_of_le hn with h0 | hpos
  · -- `n = 0`: the degree-`0` seam node.
    subst h0
    exact tateδUnbounded_exact_at_A'_zero i j hij hexact hmono hA' hA hA'' hi hj h hSE
  · -- `n ≥ 1`: the positive filtered-colimit range.
    exact tateδUnbounded_exact_at_A'_pos i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      (by omega)

end ClassFieldTheory
