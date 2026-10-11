/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatementTwoSided


/-!
# Part 9: the concrete-`δ⁰` unbounded two-sided level-compact Tate LES `\label{cf:tate-les-lc}`(ii)

This module *proves* the `δ⁰`-strengthened unbounded two-sided level-compact Tate
LES `tateLES_twoSided_unbounded_deltaZero` (blueprint `\label{cf:tate-les-lc}`(ii),
the `ℤ`-coefficient concrete-`δ⁰` refinement), assembling the unbounded connecting
family whose degree-`0` component is the concrete boundary `tateδ0`.

## Why this theorem lives here (and not in `TateDeltaZeroConcrete`)

Its proof consumes two things that cannot both be imported into a single earlier
module without a build cycle:

* the general (blueprint) assembly `tateLES_twoSided_unbounded`
  (`TateLESStatementTwoSided`), which builds the honest unbounded family `δg` with
  exactness at every node (over an arbitrary base ring, using only `UNSurjHyp`);
  and
* the concrete degree-`0` data `tateδ0`, `tateδ0_exact_at_A''`,
  `tateδ0_exact_at_A'`, `tateLESMapj_comp_tateδ0`, `tateδ0_comp_tateLESMapι`
  (`TateDeltaZeroConcrete`), which is a `ℤ`-coefficient / `G : Type` object.

`TateLESStatementTwoSided` *transitively imports* `TateDeltaZeroConcrete`
(`…TwoSided → …Unbounded → …ConnectingUnbounded → TateDeltaZeroConcreteGen →
TateDeltaZeroConcrete`), so both are in scope precisely here — one module strictly
downstream of `TateLESStatementTwoSided`.  Importing `TateLESStatementTwoSided`
back into `TateDeltaZeroConcrete` would close that dependency chain into a cycle,
which is why the theorem could not stay in its original home.

## The reduction

The whole proof is a **`Function.update` splice** of the concrete `δ⁰` onto the
honest general family:

* obtain `δg` (with its composite-zeros and exactness at every node) from
  `tateLES_twoSided_unbounded`;
* set `δ := Function.update δg 0 (tateδ0 …)` (ℤ has `DecidableEq`), so
  `δ 0 = tateδ0 …` (`Function.update_self`) and `δ n = δg n` for `n ≠ 0`
  (`Function.update_of_ne`).  The value `tateδ0 … : … ⟶ tateProfinite A' 1`
  typechecks at the update index `0` because `(0 : ℤ) + 1` is defeq `1`;
* every `n ≠ 0` node transfers directly from the general family (proof-irrelevant
  composite-zeros, so `ShortComplex.mk` exactness carries along the leg equality);
* the two genuinely new degree-`0` nodes are supplied by the concrete lemmas
  `tateδ0_exact_at_A''` (at `Θ⁰(G,A'')`) and `tateδ0_exact_at_A'` (at `Θ¹(G,A')`),
  and the degree-`0` composite-zeros by `tateLESMapj_comp_tateδ0` /
  `tateδ0_comp_tateLESMapι`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

section DeltaZeroUnbounded

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

/-- **Transport of `ShortComplex.mk` exactness along equal legs** (local copy of
the `private` helper in `TateLESStatementTwoSided`).  Two three-term short
complexes built with `ShortComplex.mk` on the *same* objects and *equal* maps have
the same `Exact` status; the composite-zero certificates are proof-irrelevant.
This bridges the general-family exactness (over `δg n`) to the spliced family
(over `Function.update δg 0 (tateδ0 …) n`), which agree up to the propositional
equalities `Function.update_of_ne` / `Function.update_self`. -/
private theorem shortComplex_mk_exact_congr' {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    {w : f ≫ g = 0} {w' : f' ≫ g' = 0} (hf : f = f') (hg : g = g')
    (hEx : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f' g' w').Exact := by
  subst hf; subst hg; exact hEx

/-- **`δ⁰`-strengthened unbounded two-sided level-compact Tate LES**
(deliverable of `class-formations-6-5-5-4-2-1-4`; the concrete-`δ⁰` refinement of
`tateLES_twoSided_unbounded`, blueprint `\label{cf:tate-les-lc}`(ii)).

This is the `ℤ`-coefficient specialisation of the unbounded two-sided Tate LES
(part (ii)) *strengthened* so that the existential connecting family `δ` exposes
the **concrete** degree-`0` connecting map `tateδ0` at degree `0`, alongside the
existing agreement with the negative-range boundary `tateδLES` for `n ≤ -1`.

The general (blueprint) statement `tateLES_twoSided_unbounded` is kept intact and
faithful: it lives over an arbitrary base ring `k` and uses only the honest
`UNSurjHyp` surjectivity hypothesis, so it *cannot* name the concrete `δ⁰`
(`tateδ0`), which is inherently a `ℤ`-coefficient / `G : Type` object living on
the degree-`0` inverse-limit model and taking the extra data `IsDiscrete A` and
`LevelCompactSurjHyp A A'' j`.  This refinement therefore carries that extra data
and adds the pinning clause `δ 0 = tateδ0 …`; it is the version the `p`-part
assembly (`class-formations-6-5-5-4` / `-4-2`) consumes so that the `(δ₀p-coh)`
clause `↑(δ₀p x) = (δ 0).hom ↑x` holds definitionally for the SAME `δ` (route (b)
of `class-formations-6-5-5-4-2`).

The three per-node composite-zero certificates `hz1`/`hz2`/`hz3` are **bundled as
existential data** (mirroring `tateLES_twoSided_unbounded`), keeping the theorem's
*type* free of `sorryAx`.  The witness `δ` is the `Function.update` splice of the
concrete `tateδ0` onto the general assembled family. -/
-- blueprint.tex cf:tate-les-lc (Prop. (ii), unbounded two-sided LES with concrete δ⁰)
theorem tateLES_twoSided_unbounded_deltaZero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hAdisc : IsDiscrete A)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    ∃ (δ : (n : ℤ) → (tateProfinite A'' n ⟶ tateProfinite A' (n + 1)))
      (hz1 : ∀ n : ℤ, tateLESMapι A' A i n ≫ tateLESMapj A A'' j n = 0)
      (hz2 : ∀ n : ℤ, tateLESMapj A A'' j n ≫ δ n = 0)
      (hz3 : ∀ n : ℤ, δ n ≫ tateLESMapι A' A i (n + 1) = 0),
      -- (a) agreement with the negative-range connecting map of part (i)
      (∀ (n : ℤ) (hn : n ≤ -1),
          δ n = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn) ∧
      -- (a0) degree-`0` agreement with the CONCRETE connecting map `δ⁰ = tateδ0`
      δ 0 = tateδ0 i j hij hexact hmono hAdisc hSE hA hA'' hj hsurj ∧
      -- (b1) exactness at `Θⁿ(G,A)`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (tateLESMapι A' A i n) (tateLESMapj A A'' j n)
            (hz1 n)).Exact) ∧
      -- (b2) exactness at `Θⁿ(G,A'')`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (tateLESMapj A A'' j n) (δ n)
            (hz2 n)).Exact) ∧
      -- (b3) exactness at `Θⁿ⁺¹(G,A')`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (δ n) (tateLESMapι A' A i (n + 1))
            (hz3 n)).Exact) := by
  -- Honest general unbounded family with all node exactness (blueprint (ii)).
  obtain ⟨δg, hz1g, hz2g, hz3g, hag, hb1g, hb2g, hb3g⟩ :=
    tateLES_twoSided_unbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
  -- The concrete degree-`0` boundary, spliced onto `δg` at index `0`.
  refine ⟨Function.update δg 0 (tateδ0 i j hij hexact hmono hAdisc hSE hA hA'' hj hsurj),
    hz1g, ?_, ?_,
    -- (a) agreement with the negative-range boundary `tateδLES` for `n ≤ -1`.
    fun n hn => (Function.update_of_ne (by omega : n ≠ 0) _ δg).trans (hag n hn),
    -- (a0) degree-`0` pinning `δ 0 = tateδ0`; (b1) exactness at `Θⁿ(G,A)` is δ-independent.
    Function.update_self 0 _ δg, hb1g, ?_, ?_⟩
  · -- (hz2) composite-zero `tateLESMapj ≫ δ = 0`.
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Function.update_self]
      exact tateLESMapj_comp_tateδ0 i j hij hexact hmono hAdisc hSE hA hA'' hj hsurj
    · rw [Function.update_of_ne hn]; exact hz2g n
  · -- (hz3) composite-zero `δ ≫ tateLESMapι = 0`.
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Function.update_self]
      exact tateδ0_comp_tateLESMapι i j hij hexact hmono hAdisc hSE hA hA'' hj hsurj
    · rw [Function.update_of_ne hn]; exact hz3g n
  · -- (b2) exactness at `Θⁿ(G,A'')`.
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact shortComplex_mk_exact_congr' rfl (Function.update_self 0 _ δg).symm
        (tateδ0_exact_at_A'' i j hij hexact hmono hAdisc hSE hA' hA hA'' hi hj hsurj)
    · exact shortComplex_mk_exact_congr' rfl
        (Function.update_of_ne hn _ δg).symm (hb2g n)
  · -- (b3) exactness at `Θⁿ⁺¹(G,A')`.
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact shortComplex_mk_exact_congr' (Function.update_self 0 _ δg).symm rfl
        (tateδ0_exact_at_A' i j hij hexact hmono hAdisc hSE hA' hA hA'' hi hj hsurj)
    · exact shortComplex_mk_exact_congr'
        (Function.update_of_ne hn _ δg).symm rfl (hb3g n)

end DeltaZeroUnbounded

end ClassFieldTheory
