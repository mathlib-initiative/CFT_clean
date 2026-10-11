/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeFactoredLimitContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSourceFlexibilityContinuity


/-!
# Continuity of the snake terminal boundary `tateδZero` (`n = -1` branch of `tateδLES`)

Task `class-formations-6-5-5-5-3-4-3-2` (blueprint `\label{cf:tate-les-lc}`(i),
terminal segment at `Θ⁰`, blueprint.tex ~7316–7333, ~7455–7470).

This module assembles the two structural legs of the **snake-based** terminal
connecting map into the statement that

    `tateδZero : tateProfinite A'' (-1) ⟶ tateProfinite A' 0`

is continuous for the transported profinite topologies on source and target.

## Why this module is a *re-derivation*

`tateδZero` was rewired (task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`) to the sorry-free snake
`δ⁻¹` connecting map `tateδZeroSnake` (`TateLESBoundaryZeroSnake.lean`); the old
`flexibilityZero`-based composite — and the whole degree-`0` UN flexibility-limit
continuity chain that used to live in the deleted `TateLESBoundaryZeroContinuity*`
/ `TateLESBoundaryZeroBranchContinuity` modules — were removed as FALSE.  This
module re-derives `tateδZero_continuous` against the **snake** definition

    `tateδZeroSnake = (tateδZeroSnakeSourceIso A'' hA'').hom`
                      `≫ unSnakeδFactoredLimit A' A A'' i j …`
                      `≫ (tateδZeroSnakeTargetIso A' A A'' i j … hA').hom`.

## The reduction

We fix the intermediate topology `t1 = unUnivNormFlexibilityLimitTopology hA''
(-1) (le_refl (-1))` on the source flexibility-limit vertex
`(univNormFamily A'').flexibilityLimit (-1) _` (defeq codomain of the source iso
`.hom`).  Then `tateδZero = sourceIso.hom ≫ (targetLeg-map)` with

* **source leg** (`unUnivNormSourceFlexibility_hom_continuous_negOne`,
  `UNSourceFlexibilityContinuity.lean`, task `-3-2-1`, **landed & sorry-free**):
  the source flexibility identification iso `(tateδZeroSnakeSourceIso A'' hA'').hom`
  (= `(flexibility hA'' (univNormFamily A'') … (le_refl (-1))).hom`) is continuous
  from the transported source topology `tateProfiniteTopologyLC A'' hA'' (-1)`
  into `t1`;
* **target leg** (`tateδZeroSnake_targetLeg_continuous`, deferred to child
  `class-formations-6-5-5-5-3-4-3-2-3`): the FACTORED limit-level connecting map
  `unSnakeδFactoredLimit …` post-composed with the target identification
  `(tateδZeroSnakeTargetIso … hA').hom` is continuous from `t1` into the
  transported target topology `tateProfiniteTopologyLC A' hA' 0`.

The only bookkeeping is the ModuleCat coercion identity `⇑(f ≫ g) = ⇑g ∘ ⇑f`,
which holds definitionally, so the composed function
`targetLeg-map ∘ sourceIso.hom` matches `⇑tateδZero` by defeq and
`@Continuous.comp` through `t1` closes it.  The reduction is genuinely **lossy**:
the source-flexibility-iso continuity (a substantial, already-proved, sorry-free
leg) is discharged here, and the remaining obligation `targetLeg-map` is a
strictly smaller, self-contained continuity fact.

## Reuse

`tateProfiniteTopologyLC`, `unUnivNormFlexibilityLimitTopology`,
`unUnivNormSourceFlexibility_hom_continuous_negOne`, `tateδZeroSnakeSourceIso`,
`unSnakeδFactoredLimit`, `tateδZeroSnakeTargetIso`, `tateδZero`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Target leg of the snake terminal boundary continuity.**  The FACTORED
limit-level connecting map `unSnakeδFactoredLimit …` post-composed with the
target identification `(tateδZeroSnakeTargetIso … hA').hom` is continuous from the
source flexibility-limit topology `t1 = unUnivNormFlexibilityLimitTopology hA''
(-1) (le_refl (-1))` into the transported degree-`0` profinite topology
`tateProfiniteTopologyLC A' hA' 0` on `tateProfinite A' 0`.

This is the remaining structural content of `tateδZero_continuous` after the
sorry-free source-flexibility-iso leg
(`unUnivNormSourceFlexibility_hom_continuous_negOne`) is discharged.  Proof
deferred to child `class-formations-6-5-5-5-3-4-3-2-3`. -/
-- blueprint.tex cf:tate-les-lc(i) (target leg of tateδZero continuity: factored
-- limit map + Θ⁰ target reconciliation, ~7455–7470)
theorem tateδZeroSnake_targetLeg_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    @Continuous _ _
      (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
      ⇑(unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
          ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA'
              hA hA'' hi hj).hom) := by
  -- **Machine-checked assembly of the two structural legs** (children `…-3-1`,
  -- `…-3-2`).  `⇑(f ≫ g) = ⇑g ∘ ⇑f` definitionally, so the target-leg map is
  -- `(tateδZeroSnakeTargetIso …).hom ∘ unSnakeδFactoredLimit …`.  Fix the
  -- snake-target inverse-limit topology `t_tgt = unSnakeTargetLimitTopology …`
  -- (Leg B infrastructure) as the intermediate instance and chain
  -- `@Continuous.comp` through it:
  --   Leg A (`unSnakeδFactoredLimit_continuous`): `t1 → t_tgt`;
  --   Leg B (`tateδZeroSnakeTargetIso_hom_continuous`): `t_tgt → tateProfiniteLC`.
  let t_tgt := unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA'
  change @Continuous _ _
    (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
    (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
    (⇑(tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
      ∘ ⇑(unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h))
  exact @Continuous.comp _ _ _
    (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
    t_tgt
    (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ))) _ _
    (tateδZeroSnakeTargetIso_hom_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj)
    (unSnakeδFactoredLimit_continuous A' A A'' i j hij hexact hmono hA' hA'' hA hi hj h)

/-- **Continuity of the snake terminal boundary `tateδZero`** (blueprint
`\label{cf:tate-les-lc}`(i), `n = -1` branch of `tateδLES`).  The terminal
connecting map `tateδZero : tateProfinite A'' (-1) ⟶ tateProfinite A' 0` is
continuous from the transported profinite topology on `tateProfinite A'' (-1)` to
the transported profinite topology on `tateProfinite A' 0`.

Proof: `tateδZero = tateδZeroSnake = sourceIso.hom ≫ (unSnakeδFactoredLimit ≫
targetIso.hom)`; since `⇑(f ≫ g) = ⇑g ∘ ⇑f` definitionally, `⇑tateδZero` is
`targetLeg-map ∘ sourceIso.hom`, and `@Continuous.comp` through
`t1 = unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1))` closes it,
chaining the sorry-free source leg
`unUnivNormSourceFlexibility_hom_continuous_negOne` with the target leg
`tateδZeroSnake_targetLeg_continuous`. -/
-- blueprint.tex cf:tate-les-lc(i) (tateδZero continuous for the transported topology)
theorem tateδZero_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    @Continuous _ _ (tateProfiniteTopologyLC A'' hA'' (-1) (by norm_num))
      (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
      ⇑(tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h) := by
  -- Fix the transported source topology as the domain instance.
  let tsrc : TopologicalSpace ↥(tateProfinite A'' (-1)) :=
    tateProfiniteTopologyLC A'' hA'' (-1) (by norm_num)
  -- `tateδZero` unfolds to the snake composite `sourceIso.hom ≫ (targetLeg-map)`;
  -- `⇑(f ≫ g) = ⇑g ∘ ⇑f` definitionally, so `⇑tateδZero = targetLeg ∘ sourceIso.hom`.
  change @Continuous _ _ tsrc
    (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
    ⇑((tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA'
            hA hA'' hi hj).hom)
  exact @Continuous.comp _ _ _ tsrc
    (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
    (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ))) _ _
    (tateδZeroSnake_targetLeg_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h)
    (unUnivNormSourceFlexibility_hom_continuous_negOne hA'')

end ClassFieldTheory
