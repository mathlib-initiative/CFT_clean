/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESLimitExactInputDelta
import CFT.ClassFormations.UNSurjectivityColumnBoundaryConeContinuity
import CFT.ClassFormations.UNFlexibilityLimitTopology
import CFT.ClassFormations.UNResidualFaithfulLayerCompact
import CFT.ProfiniteCohomology.CompactTateLimitExact

/-!
# Part 9: limit-level exactness of the `A'`-node δ segment of `cf:tate-les-lc`(i)

Task `class-formations-6-2-4-1`.  This module applies the **compact
cofiltered-limit exactness engine**
`CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`) to the `A'`-node δ
segment of the level-compact Tate LES (`\label{cf:tate-les-lc}`(i)), over the
cofinal index category `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
and a *general* `k : Type u` `[CommRing k]` with `n ≤ -2` (i.e. `hn : n ≤ -1`,
`hn1 : n + 1 ≤ -1`).

The engine takes the same per-object exactness / natural-transformation data as
the finite combinator `shortComplex_limit_exact_of_finite`, but consumes
explicit per-layer `TopologicalSpace`/`CompactSpace`/`T2Space` + continuity data
rather than termwise finiteness — which is what a *general* `k` requires, since
the Tate layers `Θⁿ(G/V, \UN_V(A''))` are compact Hausdorff but not finite.

## Engine inputs

* **left diagram** `F₁ = unTateMiddleF₃ A A'' j n hn` (layer
  `Θⁿ(G/V, \UN_V(A''))`), **middle** `F₂ = unTateMiddleF₁ A' A A'' i j hij (n+1)
  hn1` (layer `Θⁿ⁺¹(G/V, A'(V))`), with `α = unTateδLeg` and
  `β = unTateMiddleι` at degree `n + 1`
  (`TateLESLimitExactInput.lean` / `TateLESLimitExactInputDelta.lean`).
* **per-layer topologies**: `top₁ V = unLayerLayerTopology hlcA'' V.obj n`
  (`UNCarrierHomologyCompact.lean`), `top₂ V =
  unResidualFaithfulLayerTopology hlcA' hij V.obj (n+1)`
  (`UNResidualFaithfulLayerCompact.lean`).
* **compactness / Hausdorffness**: `unLayerLayerTopology_compactSpace`,
  `unLayerLayerTopology_t2Space`, `unResidualFaithfulLayerTopology_t2Space`.
* **transition continuity** (`cont_map₁`):
  `unUnivNormFamily_transition_continuous` (`UNFlexibilityLimitTopology.lean`).
* **`α` continuity** (`cont_α`): `unSurjColumnδFlex_continuous`
  (`UNSurjectivityColumnBoundaryConeContinuity.lean`); note
  `unTateδLeg.app V = unSurjColumnδFlex' = unSurjColumnδFlex` by `rfl`.
* **composite-zero** `unTateRes_comp_zero` and **per-object exactness**
  `unTateResExact` (`TateLESLimitExactInputDelta.lean`).

The cofinal index `J` is cofiltered (`unNormImageSurjProperty_isCofiltered`,
proved here from `UNSurjHyp`: nonempty and downward-directed via the cofinal
system, exactly as in the `Functor.Initial` proof
`unNormImageSurjProperty_ι_initial`).

The output `tateLESA'LimitExact` is consumed by `class-formations-6-2-4-2` (the
profinite/limit identification + transport).

-- blueprint.tex cf:tate-les-lc (i) (limit-level `A'`-node δ-segment exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The cofinal `UNNormImageSurjAt` subcategory is cofiltered -/

omit [TotallyDisconnectedSpace G] in
/-- **The `UNNormImageSurjAt` subcategory is cofiltered.**  Given the cofinal
surjectivity hypothesis `UNSurjHyp A A'' j`, the full subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory` of `OpenNormalSubgroup G`
is nonempty and downward-directed: for two objects `X, Y` the cofinal system
supplies a `W ∈ S` below `X.obj ⊓ Y.obj` (`OpenNormalSubgroup G` has binary
meets), and morphisms are unique (`OpenNormalSubgroup G` is a preorder), so the
parallel-morphism condition is `Subsingleton.elim`.  This is the cofilteredness
that the cofiltered-limit exactness engine consumes; it mirrors the cofinality
in `unNormImageSurjProperty_ι_initial`. -/
-- blueprint.tex cf:tate-les-lc-surj
--   (cofinal `\UN`-surjectivity ⇒ cofiltered `UNNormImageSurjAt` index)
theorem unNormImageSurjProperty_isCofiltered (A A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) :
    IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory := by
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj A A'' j h
  set P := unNormImageSurjProperty A A'' j with hP
  have hne : Nonempty P.FullSubcategory := by
    obtain ⟨V₀, hV₀S, _⟩ := hcof (topOpenNormal : OpenNormalSubgroup G)
    exact ⟨⟨V₀, hsurj V₀ hV₀S⟩⟩
  have : Nonempty P.FullSubcategory := hne
  refine { cone_objs := ?_, cone_maps := ?_ }
  · intro X Y
    obtain ⟨W, hWS, hWle⟩ := hcof (X.obj ⊓ Y.obj)
    have hWX : W ≤ X.obj := hWle.trans inf_le_left
    have hWY : W ≤ Y.obj := hWle.trans inf_le_right
    exact ⟨⟨W, hsurj W hWS⟩, ObjectProperty.homMk (homOfLE hWX),
      ObjectProperty.homMk (homOfLE hWY), trivial⟩
  · intro X Y f g
    refine ⟨X, 𝟙 X, ?_⟩
    apply ObjectProperty.hom_ext
    exact Subsingleton.elim _ _

/-! ## Limit-level exactness of the `A'`-node δ segment -/

omit [TotallyDisconnectedSpace G] in
-- Declared seam (annotated `construction`): the continuity argument
-- `unSurjColumnδFlex_continuous` is typed at the `unSurjColumn`-spelled layer objects, the
-- engine expects it at the `unTateδLeg.app` (`residualRep`) spelling; identifying the two
-- carriers unfolds `unNormImageMap` and `layerNormTransition`.
set_option backward.isDefEq.respectTransparency false in
/-- **Limit-level exactness of the `A'`-node δ segment of `cf:tate-les-lc`(i)**
(blueprint `\label{cf:tate-les-lc}`(i), general `k`, `n ≤ -2`).

Over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`,
the limit short complex
`lim Θⁿ(\UN(A'')) →ᵟ lim Θⁿ⁺¹(A'(·)) →ⁱ lim Θⁿ⁺¹(\UN(A))` is exact at the middle,
where `δ = limMap unTateδLeg` and `ι = limMap unTateMiddleι`.

This is a single application of the compact cofiltered-limit exactness engine
`CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact`: the per-layer
compact-Hausdorff topology on the left layers `Θⁿ(\UN_V(A''))` is
`unLayerLayerTopology`, the Hausdorff topology on the middle layers `Θⁿ⁺¹(A'(V))`
is `unResidualFaithfulLayerTopology`, the left-transition continuity is
`unUnivNormFamily_transition_continuous`, the `α = δ`-leg continuity is
`unSurjColumnδFlex_continuous`, the composite-zero is `unTateRes_comp_zero`, and
the per-object exactness is `unTateResExact` (from the ordinary Tate LES
`tate_exact₁` on the faithful residual SES).

The finite combinator `shortComplex_limit_exact_of_finite` is *inapplicable* here
because it requires `[∀ V, Finite (F₁.obj V)]`, only available at `Rep ℤ` with
`Module.Finite`; this statement is over a general `k`. -/
-- blueprint.tex cf:tate-les-lc (i) (limit-level `A'`-node δ-segment exactness, general k)
theorem tateLESA'LimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (ShortComplex.mk
      (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
      (limMap (unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1))
      (CFT.ProfiniteCohomology.limMap_comp_eq_zero' _ _
        (unTateRes_comp_zero A' A A'' i j hij hexact hmono n hn hn1))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    unNormImageSurjProperty_isCofiltered A A'' j hsurj
  exact CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact
    (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1)
    (unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1)
    (fun V => unLayerLayerTopology hlcA'' V.obj n)
    (fun V => unResidualFaithfulLayerTopology hlcA' hij V.obj (n + 1))
    (fun V => unLayerLayerTopology_compactSpace hlcA'' V.obj n)
    (fun V => unLayerLayerTopology_t2Space hlcA'' V.obj n)
    (fun V => unResidualFaithfulLayerTopology_t2Space hlcA' hlcA hlcA'' hij hi hj V.obj (n + 1))
    (fun {V W} f =>
      unUnivNormFamily_transition_continuous hlcA'' n hn
        (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)))
    (fun V =>
      unSurjColumnδFlex_continuous A' A A'' i j hij hexact hmono
        hlcA' hlcA hlcA'' hi hj V.obj V.2 n)
    (unTateRes_comp_zero A' A A'' i j hij hexact hmono n hn hn1)
    (fun V => unTateResExact A' A A'' i j hij hexact hmono n hn hn1 V)

end CFT.ClassFormations
