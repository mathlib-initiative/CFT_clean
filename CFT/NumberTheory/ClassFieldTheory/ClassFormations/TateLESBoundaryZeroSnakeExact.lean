/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeExactInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeFactoredLimitContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeCoeffCompZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeExactCoeffSquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Limit


/-!
# Part 9: terminal degree-`0` `ShortComplex.Exact` on the snake model (engine assembly)

Task `class-formations-6-2-4-3-2-3-3`.  Final assembly of the terminal
(`n = -1`, target degree `0`) replacement exactness input on the
identity/quotient-transition (snake) model.

This module runs the compact cofiltered-limit exactness engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`) on the `J`-indexed snake
δ-leg `unSnakeδFactoredNatTrans` (α) and the degree-`0` snake-target coefficient
nat-trans `unSnakeZeroCoeffNatTrans` (β, `class-formations-6-2-4-3-2-3-3-1`), over
the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`.  It
mirrors `tateLESA'ZeroLimitExact` (`TateLESExactA'ZeroLimit.lean`), but on the
snake source/target topologies (NOT the deflation ones).

-- blueprint.tex cf:tate-les-lc (i) (terminal degree-`0` snake-model exactness)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## `J`-level exactness from the compact cofiltered-limit engine -/

set_option linter.unusedSectionVars false in
/-- **`J`-level exactness of the terminal degree-`0` snake short complex.**
Over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`,
the `limMap` short complex `limit F₁ →ᵟ limit F₂ →ⁱ limit F₃` is exact at the
middle, where `α = unSnakeδFactoredNatTrans`, `β = unSnakeZeroCoeffNatTrans`,
`F₁ = ι ⋙ flexibilityDiagram (-1)`, `F₂ = ι ⋙ unSnakeTargetDiagram A'`,
`F₃ = ι ⋙ unSnakeTargetADiagram A`.

A single application of `shortComplex_limit_exact_of_compact`: the source layers
carry the compact-Hausdorff `unLayerLayerTopology`, the snake-target middle
layers carry the compact-Hausdorff `unSnakeTargetLayerTopology`, the left
transition is continuous by `unUnivNormFamily_transition_continuous`, the δ-leg
`α` is continuous by `unSnakeδFactored_U_continuous`, and the per-object
exactness is `unSnakeZeroResExact`. -/
-- blueprint.tex cf:tate-les-lc (i) (J-level snake exactness via the compact-limit engine)
theorem unSnakeZeroLimitExactJ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j) :
    (ShortComplex.mk
      (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
      (limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hlcA'))
      (ContinuousCohomology.limMap_comp_eq_zero' _ _
        (by
          refine NatTrans.ext (funext fun V => ?_)
          exact unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono
            V.obj V.property))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    unNormImageSurjProperty_isCofiltered A A'' j hsurj
  exact ContinuousCohomology.shortComplex_limit_exact_of_compact
    (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)
    (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hlcA')
    (fun V => unLayerLayerTopology hlcA'' V.obj (-1))
    (fun V => unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hlcA' V.obj)
    (fun V => unLayerLayerTopology_compactSpace hlcA'' V.obj (-1))
    (fun V => unLayerLayerTopology_t2Space hlcA'' V.obj (-1))
    (fun V => unSnakeTargetLayerTopology_t2Space A' A A'' i j hij hexact hmono
      hlcA' hlcA hlcA'' hi hj V.obj)
    (fun {V W} f =>
      unUnivNormFamily_transition_continuous hlcA'' (-1) (by norm_num)
        (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)))
    (fun V =>
      unSnakeδFactored_U_continuous A' A A'' i j hij hexact hmono
        hlcA' hlcA'' hlcA hi hj V.obj V.property)
    (by
      refine NatTrans.ext (funext fun V => ?_)
      exact unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono
        V.obj V.property)
    (fun V => unSnakeZeroResExact A' A A'' i j hij hexact hmono hlcA' V)

/-! ## Full-poset terminal degree-`0` snake exactness -/

/-- **Terminal degree-`0` `ShortComplex.Exact` on the snake model (final assembly).**
The full-poset short complex
`flexibilityLimit(-1) →ᵟ unSnakeTargetLimit →ⁱ limit (layerTateZeroDiagram A)`,
with `δ = unSnakeδFactoredLimit` and `ι = unSnakeTargetιLimit`, is exact at the
middle.

Obtained from the `J`-level exactness `unSnakeZeroLimitExactJ` by transferring
along the `ShortComplex` iso conjugating the `limMap` short complex over the
cofinal index `J` to the full-poset limits, exactly as `unSnakeδFactoredLimit`
conjugates `limMap unSnakeδFactoredNatTrans`:

* `τ₁ = Functor.Initial.limitIso ι (flexibilityDiagram (-1))` (source),
* `τ₂ = Functor.Initial.limitIso ι (unSnakeTargetDiagram A')` (middle),
* `τ₃ = unSnakeTargetALimitReconcileIso` (target, `-3-3-2`);

the δ-square is definitional (`unSnakeδFactoredLimit = τ₁.inv ≫ limMap α ≫ τ₂.hom`,
so `Iso.hom_inv_id_assoc`) and the ι-square is `unSnakeZeroCoeffLimMap_comm`
(`-3-3-3`).  This is the deliverable consumed by `class-formations-6-2-4-3-2`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal degree-`0` snake-model exactness, full-poset)
theorem unSnakeZeroLimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j) :
    (ShortComplex.mk
      (unSnakeδFactoredLimit A' A A'' i j hij hexact hmono hsurj)
      (unSnakeTargetιLimit A' A A'' i j hij hexact hmono hlcA' hlcA hlcA'' hi hj)
      (unSnakeδFactoredLimit_comp_unSnakeTargetιLimit_zero A' A A'' i j hij hexact hmono
        hlcA' hlcA hlcA'' hi hj hsurj)).Exact := by
  have := unNormImageSurjProperty_ι_initial A A'' j hsurj
  refine ShortComplex.exact_of_iso ?_
    (unSnakeZeroLimitExactJ A' A A'' i j hij hexact hmono hlcA' hlcA hlcA'' hi hj hsurj)
  refine ShortComplex.isoMk
    (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))))
    (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      (unSnakeTargetDiagram A' A A'' i j hij hexact hmono))
    (unSnakeTargetALimitReconcileIso A' A A'' i j hij hexact hmono
      hlcA' hlcA hlcA'' hi hj hsurj)
    ?_ ?_
  · -- δ-square: `unSnakeδFactoredLimit = τ₁.inv ≫ limMap α ≫ τ₂.hom` by def.
    simp only [unSnakeδFactoredLimit, Iso.hom_inv_id_assoc]
  · -- ι-square = `unSnakeZeroCoeffLimMap_comm` (`-3-3-3`).
    exact (unSnakeZeroCoeffLimMap_comm A' A A'' i j hij hexact hmono
      hlcA' hlcA hlcA'' hi hj hsurj).symm

end ClassFieldTheory
