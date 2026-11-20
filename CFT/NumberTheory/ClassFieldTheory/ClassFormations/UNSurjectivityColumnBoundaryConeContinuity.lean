/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIsoContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitTopology

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryConeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryConeZeroLayerTopology


/-!
# Part 9: continuity of the faithful `\UN` `δⁿ` boundary cone legs

Task `class-formations-6-5-5-5-3-4-3-1-3` (third step of
`class-formations-6-5-5-5-3-4-3-1`, blueprint `\label{cf:tate-les-lc}`(i) /
`\label{cf:universal-norms-lc}`, blueprint.tex ~7250–7356).

This module assembles the three per-layer continuity facts landed by the
prerequisite tasks into continuity of each leg of the faithful `\UN` `δⁿ`
boundary cone `unSurjColumnδCone` (`UNSurjectivityColumnBoundaryCone.lean`),
which is the analytic datum the `n ≤ -2` branch continuity `tateδLESNeg`
(task `class-formations-6-5-5-5-3-4-3-3`) consumes on its `limit.lift
unSurjColumnδCone` leg.

## Reduction (all three prerequisites landed)

Each cone leg is
`flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U`, and
`unSurjColumnδFlex = unSurjColumnδ ≫ (unSurjColumnResidualLayerIso …).hom`
(the source layer iso is `Iso.refl`, so there is nothing to transport on the
source).  Hence each leg's continuity is a `Continuous.comp` of three landed
facts:

* `unUnivNormFamily_flexibilityLimitπ_continuous` — the source flexibility-limit
  projection is continuous onto the per-layer `unLayerLayerTopology`
  (`UNFlexibilityLimitTopology.lean`, `class-formations-6-5-5-5-3-4-3-1-3-2`);
* `unSurjColumnδ_continuous` — the per-layer boundary leg is continuous from the
  source layer topology to the residual `X₁` layer topology
  (`UNSurjectivityColumnBoundaryContinuity.lean`,
  `class-formations-6-5-5-5-3-4-3-1-2-1`);
* `unSurjColumnResidualLayerIso_continuous_hom` — the target layer iso `.hom` is
  continuous from the residual `X₁` layer topology to the faithful
  residual-flexibility layer topology
  (`UNSurjectivityColumnLayerIsoContinuity.lean`,
  `class-formations-6-5-5-5-3-4-3-1-3-1`).

## Terminal degree-`0` cone continuity (DELETED — task `…-hyp-1-1`, route (b))

The terminal degree-`0` residual-cone continuity legs that previously lived here
(`unSurjColumnδFlexZero_continuous`, `unSurjColumnδConeZero_π_app_continuous`)
HAVE BEEN DELETED together with the residual-column degree-`0` δ/cone chain in
`UNSurjectivityColumnBoundaryConeZero.lean`.  The blueprint-faithful degree-`0`
boundary δ is the snake `tateδZeroSnake`; its continuity is handled on the snake
branch, not through a residual `unSurjColumnδConeZero`.  Only the `n ≤ -1`
boundary-cone continuity legs remain in this module.

## Reuse

`unSurjColumnδ_continuous`, `unSurjColumnResidualLayerIso_continuous_hom`,
`unUnivNormFamily_flexibilityLimitπ_continuous`, `unSurjColumnδFlex`,
`unSurjColumnδFlex'`, `unSurjColumnδCone`, `unUnivNormFlexibilityLimitTopology`,
`unResidualFaithfulLayerTopology`, `Continuous.comp`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Continuity of the transported finite-layer boundary leg `unSurjColumnδFlex`**
(blueprint `\label{cf:tate-les-lc}`(i)).  The faithful transported boundary
`unSurjColumnδFlex A' A A'' i j … U h n` is continuous from the source layer
topology `unLayerLayerTopology hlcA'' U n` on
`Θⁿ((unSurjColumn A A'' j U).X₃) = Θⁿ(\UN_U(A''))` to the faithful
residual-flexibility layer topology `unResidualFaithfulLayerTopology hlcA' hij U
(n+1)` on `Θⁿ⁺¹(A'(U) ⊆ (A')^U)`.

Since `unSurjColumnδFlex = unSurjColumnδ n ≫ (unSurjColumnResidualLayerIso …
(n+1)).hom` (source layer iso is `Iso.refl`), continuity is
`unSurjColumnResidualLayerIso_continuous_hom` (`-3-1-3-1`) composed with the
per-layer boundary continuity `unSurjColumnδ_continuous` (`-3-1-2-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (continuity of the transported `\UN` boundary leg)
theorem unSurjColumnδFlex_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    @Continuous _ _
      (unLayerLayerTopology hlcA'' U n)
      (unResidualFaithfulLayerTopology hlcA' hij U (n + 1))
      ⇑(unSurjColumnδFlex A' A A'' i j hij hexact hmono U h n).hom := by
  have hδ := unSurjColumnδ_continuous hlcA hlcA'' hj U h n
  have hiso := unSurjColumnResidualLayerIso_continuous_hom i j hij hexact hmono U
    hlcA' hlcA hlcA'' hi hj (n + 1)
  unfold unSurjColumnδFlex
  rw [ModuleCat.hom_comp, LinearMap.coe_comp]
  -- the three per-layer topologies are not registered instances, so supply them
  -- explicitly to `Continuous.comp`; the shared middle topology on the residual
  -- `X₁` layer is `unResidualLayerTopology hlcA j U (n+1)` (defeq to the
  -- `scLayerTopology` target of `unSurjColumnδ_continuous`).
  exact @Continuous.comp _ _ _
    (unLayerLayerTopology hlcA'' U n)
    (unResidualLayerTopology hlcA j U (n + 1))
    (unResidualFaithfulLayerTopology hlcA' hij U (n + 1)) _ _ hiso hδ

/-- **Continuity of the retyped boundary leg `unSurjColumnδFlex'`** (blueprint
`\label{cf:tate-les-lc}`(i)), stated at the family spelling: the source is
`Θⁿ((unUnivNormFamily A'').residualRep U)` and the target
`Θⁿ⁺¹((unResidualFamily …).residualRep U)`, the objects of the flexibility diagrams
that `unSurjColumnδCone` and `unTateδLeg` are built over.  It carries the
identification of the two spellings of `unSurjColumnδFlex` once, so consumers of the
family-level leg (`unSurjColumnδCone_π_app_continuous`, the `cont_α` input of
`tateLESA'LimitExact`) need not re-identify the carriers. -/
-- blueprint.tex cf:tate-les-lc(i) (continuity of the retyped `\UN` boundary leg)
theorem unSurjColumnδFlex'_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    @Continuous _ _
      (unLayerLayerTopology hlcA'' U n)
      (unResidualFaithfulLayerTopology hlcA' hij U (n + 1))
      ⇑(unSurjColumnδFlex' A' A A'' i j hij hexact hmono U h n).hom :=
  unSurjColumnδFlex_continuous A' A A'' i j hij hexact hmono hlcA' hlcA hlcA'' hi hj U h n

/-- **Continuity of each leg of the faithful `\UN` `δⁿ` boundary cone**
`unSurjColumnδCone` (blueprint `\label{cf:tate-les-lc}`(i), `n ≤ -2` range).  For
every object `U` of the cofinal `UNNormImageSurjAt` full subcategory, the cone leg
`(unSurjColumnδCone …).π.app U = flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U` is
continuous from the flexibility-limit vertex topology
`unUnivNormFlexibilityLimitTopology hlcA'' n hn` to the faithful
residual-flexibility layer topology `unResidualFaithfulLayerTopology hlcA' hij
U.obj (n+1)` on the diagram object at `U`.

Continuity is `unSurjColumnδFlex'_continuous` composed with the source
flexibility-limit projection continuity
`unUnivNormFamily_flexibilityLimitπ_continuous` (`-3-1-3-2`).  This is exactly the
per-leg analytic datum that the `tateδLESNeg` branch continuity
(`class-formations-6-5-5-5-3-4-3-3`) consumes on its
`limit.lift unSurjColumnδCone` leg. -/
-- blueprint.tex cf:tate-les-lc(i) (continuity of the faithful `δⁿ` cone legs)
theorem unSurjColumnδCone_π_app_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    @Continuous _ _
      (unUnivNormFlexibilityLimitTopology hlcA'' n hn)
      (unResidualFaithfulLayerTopology hlcA' hij U.obj (n + 1))
      ⇑((unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1).π.app U).hom := by
  have hπ := unUnivNormFamily_flexibilityLimitπ_continuous hlcA'' n hn U.obj
  have hflex := unSurjColumnδFlex'_continuous A' A A'' i j hij hexact hmono
    hlcA' hlcA hlcA'' hi hj U.obj U.property n
  -- `(cone).π.app U = flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U` definitionally, and
  -- ModuleCat composition `(f ≫ g).hom = g.hom.comp f.hom` unfolds to the function
  -- composition definitionally, so `Continuous.comp` closes the goal up to defeq.
  -- Supply the (non-instance) topologies explicitly; the shared middle topology on
  -- the per-layer source is `unLayerLayerTopology hlcA'' U.obj n`.
  exact @Continuous.comp _ _ _
    (unUnivNormFlexibilityLimitTopology hlcA'' n hn)
    (unLayerLayerTopology hlcA'' U.obj n)
    (unResidualFaithfulLayerTopology hlcA' hij U.obj (n + 1)) _ _ hflex hπ

end ClassFieldTheory
