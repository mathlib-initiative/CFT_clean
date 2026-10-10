/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInputDelta

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Limit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCoeffLayerContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitTopology

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: limit-level exactness of the `A''`-node δ segment of `cf:tate-les-lc`(i)

Task `class-formations-6-2-3-1-1`.  This module applies the **compact
cofiltered-limit exactness engine**
`ContinuousCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`) to the `A''`-node δ
segment of the level-compact Tate LES (`\label{cf:tate-les-lc}`(i)), over the
cofinal index category `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
and a *general* `k : Type u` `[CommRing k]` with `n ≤ -2` (i.e. `hn : n ≤ -1`,
`hn1 : n + 1 ≤ -1`).

This mirrors the sibling `A'`-node assembly `tateLESA'LimitExact`
(`TateLESExactA'Limit.lean`, task `class-formations-6-2-4-1`); the cofilteredness
of the index category is reused verbatim from that module
(`unNormImageSurjProperty_isCofiltered`).

## Engine inputs

* **left diagram** `F₁ = unTateMiddleF₂ A A'' j n hn` (layer
  `Θⁿ(G/V, \UN_V(A))`), **middle** `F₂ = unTateMiddleF₃ A A'' j n hn` (layer
  `Θⁿ(G/V, \UN_V(A''))`), with `α = unTateMiddlej` at degree `n` and
  `β = unTateδLeg` at degree `n → n+1`.
* **per-layer topologies**: `top₁ V = unLayerLayerTopology hlcA V.obj n`,
  `top₂ V = unLayerLayerTopology hlcA'' V.obj n`
  (`UNCarrierHomologyCompact.lean`).  Both `F₁` and `F₂` layers are the
  universal-norm columns `Θⁿ(\UN_V(·))`, which are compact Hausdorff.
* **compactness / Hausdorffness**: `unLayerLayerTopology_compactSpace`,
  `unLayerLayerTopology_t2Space`.
* **transition continuity** (`cont_map₁`):
  `unUnivNormFamily_transition_continuous` (`UNFlexibilityLimitTopology.lean`).
* **`α` continuity** (`cont_α`): `unNormImageRepHom_continuous_layer`
  (`UNCoeffLayerContinuity.lean`, task `class-formations-6-2-3-1-1-1`); note
  `unTateMiddlej.app V = (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j V.obj)`
  by `unTateMiddlej_app` (`rfl`).
* **composite-zero** `unTateQuot_comp_zero` and **per-object exactness**
  `unTateQuotExact` (`TateLESLimitExactInputDelta.lean`).

The engine requires compactness only on `F₁`, and continuity only of the `F₁`
transitions and of `α`; the boundary leg `β = unTateδLeg` needs no topological
data here.

The output `tateLESA''LimitExact` is consumed by `class-formations-6-2-3-1-2`
(the profinite/limit identification + transport).

-- blueprint.tex cf:tate-les-lc (i) (limit-level `A''`-node δ-segment exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Limit-level exactness of the `A''`-node δ segment -/

omit [TotallyDisconnectedSpace G] in
/-- **Limit-level exactness of the `A''`-node δ segment of `cf:tate-les-lc`(i)**
(blueprint `\label{cf:tate-les-lc}`(i), general `k`, `n ≤ -2`).

Over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`,
the limit short complex
`lim Θⁿ(\UN(A)) →ʲ lim Θⁿ(\UN(A'')) →ᵟ lim Θⁿ⁺¹(A'(·))` is exact at the middle,
where `j = limMap unTateMiddlej` and `δ = limMap unTateδLeg`.

This is a single application of the compact cofiltered-limit exactness engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact`: the per-layer
compact-Hausdorff topology on both universal-norm columns `Θⁿ(\UN_V(·))` is
`unLayerLayerTopology`, the left-transition continuity is
`unUnivNormFamily_transition_continuous`, the `α = j`-leg continuity is
`unNormImageRepHom_continuous_layer` (via `unTateMiddlej_app`, `rfl`), the
composite-zero is `unTateQuot_comp_zero`, and the per-object exactness is
`unTateQuotExact` (from the ordinary Tate LES `tate_exact₃` on the surjective
`\UN` column).

The finite combinator `shortComplex_limit_exact_of_finite` is *inapplicable* here
because it requires `[∀ V, Finite (F₁.obj V)]`, only available at `Rep ℤ` with
`Module.Finite`; this statement is over a general `k`. -/
-- blueprint.tex cf:tate-les-lc (i) (limit-level `A''`-node δ-segment exactness, general k)
theorem tateLESA''LimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (ShortComplex.mk
      (limMap (unTateMiddlej A A'' j n hn))
      (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
      (ContinuousCohomology.limMap_comp_eq_zero' _ _
        (unTateQuot_comp_zero A' A A'' i j hij hexact hmono n hn hn1))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    unNormImageSurjProperty_isCofiltered A A'' j hsurj
  exact ContinuousCohomology.shortComplex_limit_exact_of_compact
    (unTateMiddlej A A'' j n hn)
    (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1)
    (fun V => unLayerLayerTopology hlcA V.obj n)
    (fun V => unLayerLayerTopology hlcA'' V.obj n)
    (fun V => unLayerLayerTopology_compactSpace hlcA V.obj n)
    (fun V => unLayerLayerTopology_t2Space hlcA V.obj n)
    (fun V => unLayerLayerTopology_t2Space hlcA'' V.obj n)
    (fun {V W} f =>
      unUnivNormFamily_transition_continuous hlcA n hn
        (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)))
    (fun V =>
      unNormImageRepHom_continuous_layer hlcA hlcA'' hj V.obj n)
    (unTateQuot_comp_zero A' A A'' i j hij hexact hmono n hn hn1)
    (fun V => unTateQuotExact A' A A'' i j hij hexact hmono n hn hn1 V)

end ClassFieldTheory
