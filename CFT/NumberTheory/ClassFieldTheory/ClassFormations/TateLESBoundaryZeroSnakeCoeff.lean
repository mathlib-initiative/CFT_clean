/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroLimitIso


/-!
# Part 9: the terminal degree-`0` coefficient map `ι` on the snake target

Task `class-formations-6-2-4-3-2-3-1` (main new construction for the terminal
`n = -1` / target-degree-`0` replacement exactness input
`class-formations-6-2-4-3-2-3`).

This module builds the degree-`0` coefficient map

    ι : unSnakeTargetLimit A' A A'' i j hij hexact hmono
          ⟶ limit (layerTateZeroDiagram A)   (= the categorical `Θ⁰(G,A)`)

induced by `i : A' ⟶ A` acting as `i` on the whole-group invariants
`(A')^G → A^G`, descending to the identity-numerator quotients
`(A')^G/N_{G/U}A'(U) → A^G/N_{G/U}A^U = layerTateZero A U`.

## Construction / model choice (documented per the task)

The task offered two routes.  We take the **reconcile-bridge + `limMap`** route
(the task's "preferred construction"), *not* a per-layer categorical `cokernel.desc`
nat-trans between `unSnakeTargetDiagram A'` and `layerTateZeroDiagram A`.

Rationale (recorded so the choice is auditable): a per-layer coefficient map
`(A')^G/N_{G/U}A'(U) ⟶ A^G/N_{G/U}A^U` *does* exist (induced by `coeffInvariantsMapG i`
on the invariants numerator, with `i.hom(range unResidualNorm) ⊆ normImage A U` via
`unResidualNorm_mem_normImage` + `fhom_mem_normImage`), but assembling it through the
ModuleCat `cokernel.desc`/`cokernel.π_desc` API on the heavy `unResidualNorm`
cokernel triggers `whnf`/`isDefEq` elaboration blow-ups well past the heartbeat
budget (measured: `cokernel.π_desc` unification on `ModuleCat.ofHom (unResidualNorm …)`
times out even at 1e6 heartbeats).  The reconcile bridge avoids all per-layer
cokernel manipulation and reuses only *already-proven, sorry-free* machinery:

* `unSnakeTargetReconcileIso A' …` — `unSnakeTargetLimit A' … ≅ (A')^G/N_G A'`
  (`TateLESBoundaryZeroSnake.lean`);
* `layerTateZeroFullLimitIso A'` / `tateZeroLinearQuotEquiv A' hA'` —
  `limit (layerTateZeroDiagram A') ≅ (A')^G/N_G A'` (`TateLESQuotZeroLimitIso.lean` /
  `TateProfiniteZeroIsoQuot.lean`);
* `layerTateZeroCoeffNatTrans A' A i` — the identity-transition degree-`0`
  coefficient nat-trans `layerTateZeroDiagram A' ⟶ layerTateZeroDiagram A`,
  induced by `i` on invariants (`TateLESQuotZeroInput.lean`), whose `limMap` is the
  categorical coefficient map on the `layerTateZero` limits.

Both `(A')^G/N_G A'` presentations are the SAME quotient
`(invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype`, so the
two limits are identified and the coefficient action is `i` on invariants, as
required.

## What this delivers

* `unSnakeTargetLimitLayerIso …` — the reconcile bridge
  `unSnakeTargetLimit A' … ≅ limit (layerTateZeroDiagram A')`.
* `unSnakeTargetιLimit …` — `ι : unSnakeTargetLimit A' … ⟶ limit (layerTateZeroDiagram A)`.
* `layerTateZeroLimitTateIso …` — the bridge `limit (layerTateZeroDiagram A) ≅ tateProfinite A 0`.
* `unSnakeTargetιTate …` — `ι` landing in `tateProfinite A 0`, the exact term the
  exactness consumer `class-formations-6-2-4-3-2` transports via
  `tateProfiniteZeroIsoQuot A hlcA`.

-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 coefficient map `ι` on the snake target, ~7466)
-- blueprint.tex cf:universal-norms-lc (degree-0 coefficient map on `Θ⁰`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

/-! ## The reconcile bridge `unSnakeTargetLimit A' … ≅ limit (layerTateZeroDiagram A')` -/

/-- **`limit (layerTateZeroDiagram B) ≅ B^G/N_G B`.**  The concrete `k`-submodule
inverse-limit presentation of the degree-`0` `layerTateZero` limit followed by the
`k`-linear universal-norm identification.  Both `layerTateZeroFullLimitIso` and
`tateZeroLinearQuotEquiv` are sorry-free. -/
-- blueprint.tex cf:universal-norms-lc (`limit (layerTateZeroDiagram B) ≅ B^G/N_G B`)
noncomputable def layerTateZeroLimitQuotIso (B : Rep k G) (hB : IsLevelCompact B) :
    limit (layerTateZeroDiagram B) ≅
      ModuleCat.of k ((invariants B.ρ) ⧸ (universalNorms B).comap (invariants B.ρ).subtype) :=
  layerTateZeroFullLimitIso B ≪≫ (tateZeroLinearQuotEquiv B hB).toModuleIso

/-- **The reconcile bridge** `unSnakeTargetLimit A' … ≅ limit (layerTateZeroDiagram A')`.
Both are presentations of `Θ⁰(G,A')`: the snake target through
`unSnakeTargetReconcileIso` (residual-layer model) and the `layerTateZero` limit
through `layerTateZeroLimitQuotIso`, meeting at the common universal-norm quotient
`(A')^G/N_G A'`.  Sorry-free (built from proven isos). -/
-- blueprint.tex cf:tate-les-lc(i) (reconcile snake target with the `layerTateZero` limit)
noncomputable def unSnakeTargetLimitLayerIso (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ≅ limit (layerTateZeroDiagram A') :=
  unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
    ≪≫ (layerTateZeroLimitQuotIso A' hA').symm

/-! ## The terminal degree-`0` coefficient map `ι` -/

/-- **The terminal degree-`0` coefficient map `ι` (categorical form).**  The
reconcile bridge `unSnakeTargetLimitLayerIso` followed by `limMap` of the
identity-transition degree-`0` coefficient nat-trans `layerTateZeroCoeffNatTrans A' A i`
(induced by `i` on the whole-group invariants `(A')^G → A^G`):

    ι : unSnakeTargetLimit A' A A'' i j hij hexact hmono ⟶ limit (layerTateZeroDiagram A).

The codomain `limit (layerTateZeroDiagram A)` is the categorical `Θ⁰(G,A)`
(`= tateProfinite A 0` via `layerTateZeroLimitTateIso`; see `unSnakeTargetιTate`). -/
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 coefficient map `ι`)
noncomputable def unSnakeTargetιLimit (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ⟶ limit (layerTateZeroDiagram A) :=
  (unSnakeTargetLimitLayerIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
    ≫ limMap (layerTateZeroCoeffNatTrans A' A i)

/-- **The bridge iso** `limit (layerTateZeroDiagram A) ≅ tateProfinite A 0`, both
concrete `k`-submodule inverse-limit presentations of `Θ⁰(G,A)` with vertex
`tateZeroLimitSub A`.  Sorry-free. -/
-- blueprint.tex cf:universal-norms-lc (`limit (layerTateZeroDiagram A) ≅ Θ⁰(G,A)`)
noncomputable def layerTateZeroLimitTateIso :
    limit (layerTateZeroDiagram A) ≅ tateProfinite A 0 :=
  layerTateZeroFullLimitIso A ≪≫ (tateProfiniteZeroInvLimIso A).symm

/-- **The terminal degree-`0` coefficient map `ι`, landing in `tateProfinite A 0`.**
`unSnakeTargetιLimit` post-composed with the bridge `layerTateZeroLimitTateIso`.
Its codomain is exactly the `tateProfinite A 0` term the exactness consumer
`class-formations-6-2-4-3-2` transports via `tateProfiniteZeroIsoQuot A hlcA`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 `ι : Θ⁰(G,A') ⟶ Θ⁰(G,A)`)
noncomputable def unSnakeTargetιTate (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ⟶ tateProfinite A 0 :=
  unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
    ≫ (layerTateZeroLimitTateIso A).hom

end ClassFieldTheory
