/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInputZeroA''

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Limit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCoeffLayerContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitTopology

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: terminal (`n = -1`) limit-level exactness of the `A''`-node snake segment

Task `class-formations-6-2-3-2-1-2`.  This module applies the **compact
cofiltered-limit exactness engine**
`ContinuousCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`) to the **terminal**
(`n = -1`) branch of the `A''`-node of the level-compact Tate LES
(`\label{cf:tate-les-lc}`(i)), over the cofinal index category
`J := (unNormImageSurjProperty A A'' j).FullSubcategory` and a *general*
`k : Type u` `[CommRing k]`.

This is the terminal-degree, snake-target analogue of the `n ≤ -2` assembly
`tateLESA''LimitExact` (`TateLESExactA''Limit.lean`, task
`class-formations-6-2-3-1-1`); it is structured identically, only swapping the
per-object exact-segment input for the terminal-snake one delivered by
`class-formations-6-2-3-2-1-1` (`TateLESLimitExactInputZeroA''.lean`).

## Engine inputs

* **left diagram** `F₁ = unTateA''ZeroF₁ A A'' j` (layer `Θ⁻¹(G/V, \UN_V(A))`),
  **middle** `F₂ = unTateA''ZeroF₂ A A'' j` (layer `Θ⁻¹(G/V, \UN_V(A''))`, the
  domain of `unSnakeδFactoredNatTrans`), with `α = unTateA''Zeroα` (coefficient
  `j`-leg at degree `-1`) and `β = unSnakeδFactoredNatTrans` (the descended snake
  boundary `δ̄`).  Both `F₁`/`F₂` are the plain `FlexibleFamily` `univNormFamily`
  degree-`(-1)` flexibility diagrams, whose `residualRep`/`transition` are
  *definitionally* the `unUnivNormFamily`/`layerUniversalNormsRep` carriers used by
  the compact-topology and continuity infra — so no family-bridge morphism is
  needed here.
* **per-layer topologies**: `top₁ V = unLayerLayerTopology hlcA V.obj (-1)`,
  `top₂ V = unLayerLayerTopology hlcA'' V.obj (-1)`
  (`UNCarrierHomologyCompact.lean`) — both universal-norm columns
  `Θ⁻¹(\UN_V(·))`, compact Hausdorff.
* **compactness / Hausdorffness**: `unLayerLayerTopology_compactSpace`,
  `unLayerLayerTopology_t2Space`.
* **transition continuity** (`cont_map₁`):
  `unUnivNormFamily_transition_continuous hlcA (-1) (by norm_num) …`
  (`UNFlexibilityLimitTopology.lean`); its `(unUnivNormFamily A).transition` is
  defeq to `F₁.map f = (univNormFamily A).transition …`.
* **`α` continuity** (`cont_α`): `unNormImageRepHom_continuous_layer`
  (`UNCoeffLayerContinuity.lean`); `unTateA''Zeroα.app V =
  (tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j V.obj)` by
  `unTateA''Zeroα_app` (`rfl`).
* **composite-zero** `unTateA''Zero_comp_zero` and **per-object exactness**
  `unTateA''ZeroExact` (`TateLESLimitExactInputZeroA''.lean`).

The output `tateLESA''ZeroLimitExact` is consumed by `class-formations-6-2-3-2-2`
to discharge `tateLES_exact_at_A''_negOne` (the terminal `n = -1` branch of the
`A''`-node of `cf:tate-les-lc`(i)).

-- blueprint.tex cf:tate-les-lc (i) (terminal limit-level `A''`-node snake exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Terminal limit-level exactness of the `A''`-node snake segment -/

omit [TotallyDisconnectedSpace G] in
/-- **Terminal (`n = -1`) limit-level exactness of the `A''`-node snake segment of
`cf:tate-les-lc`(i)** (blueprint `\label{cf:tate-les-lc}`(i), general `k`).

Over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`,
the limit short complex
`lim Θ⁻¹(\UN(A)) →ᵅ lim Θ⁻¹(\UN(A'')) →ᵟ̄ lim unSnakeTarget` is exact at the
middle, where `α = limMap unTateA''Zeroα` (coefficient `j`-leg) and
`δ̄ = limMap unSnakeδFactoredNatTrans` (the descended snake boundary).

This is a single application of the compact cofiltered-limit exactness engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact`, structurally
identical to the `n ≤ -2` sibling `tateLESA''LimitExact`; the per-object exact
segment is the terminal-snake input `unTateA''ZeroExact`
(`TateLESLimitExactInputZeroA''.lean`), whose exactness descends from the
snake-lemma exactness `ShortComplex.SnakeInput.L₁'_exact` of `normSnakeInputUN`.

The finite combinator `shortComplex_limit_exact_of_finite` is *inapplicable* here
(it requires `[∀ V, Finite (F₁.obj V)]`, only available at `Rep ℤ`); this
statement is over a general `k`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal limit-level `A''`-node snake exactness, general k)
theorem tateLESA''ZeroLimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j) :
    (ShortComplex.mk
      (limMap (unTateA''Zeroα A A'' j))
      (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
      (ContinuousCohomology.limMap_comp_eq_zero' _ _
        (unTateA''Zero_comp_zero A' A A'' i j hij hexact hmono))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    unNormImageSurjProperty_isCofiltered A A'' j hsurj
  exact ContinuousCohomology.shortComplex_limit_exact_of_compact
    (unTateA''Zeroα A A'' j)
    (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)
    (fun V => unLayerLayerTopology hlcA V.obj (-1))
    (fun V => unLayerLayerTopology hlcA'' V.obj (-1))
    (fun V => unLayerLayerTopology_compactSpace hlcA V.obj (-1))
    (fun V => unLayerLayerTopology_t2Space hlcA V.obj (-1))
    (fun V => unLayerLayerTopology_t2Space hlcA'' V.obj (-1))
    (fun {V W} f =>
      unUnivNormFamily_transition_continuous hlcA (-1) (by norm_num)
        (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)))
    (fun V => by
      rw [unTateA''Zeroα_app]
      exact unNormImageRepHom_continuous_layer hlcA hlcA'' hj V.obj (-1))
    (unTateA''Zero_comp_zero A' A A'' i j hij hexact hmono)
    (fun V => unTateA''ZeroExact A' A A'' i j hij hexact hmono V)

end ClassFieldTheory
