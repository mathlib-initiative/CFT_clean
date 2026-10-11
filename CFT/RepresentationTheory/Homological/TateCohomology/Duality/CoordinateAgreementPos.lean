/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TargetDualIdentificationPos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CoordinateAgreementPosThetaLayer

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CoordinateAgreementPosLayerSurj

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CoordinateAgreementPosRHSLayer

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingReconcilePos


/-!
# ℤ-free branch, `i ≥ 2`: the coordinate-agreement bridge (`cf:nakayama-tate-profinite`)

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, the swapped pairing
`cor:profinite-cup-pairing-swapped`), feeding `\label{dual:abstract}` part (i),
`ℤ`-free branch.  This module is the **analytic core** of `dual-4-3-3`
(`dual-4-3-3-2`): it identifies the continuous cup-adjoint `thetaGeTwoCts` with
the assembled profinite Nakayama–Tate iso `nakayamaTateProfinitePos`, transported
through the discrete source incarnation `TateDisc.equiv` and the target-side dual
identification `nakayamaTateProfinitePosTargetDualEquiv` (`dual-4-3-3-1`).

## The statement

For `A : Rep ℤ G` finitely generated and `ℤ`-free (discrete, `IsDiscrete A`),
`C` a level-compact `FormationModule` (`IsDiscrete C`), `i ≥ 2`,
`hj : (2 - i : ℤ) ≤ 0`, and `eTgt` / `hTgtπ` the canonical projection-compatible
profinite incarnation equiv (as in `thetaGeTwoCts` / `thetaGeTwo_value_continuous`),
```
  thetaGeTwoCts A C fm hCd i hi hj eTgt hTgtπ x
    = nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
        (nakayamaTateProfinitePos A hA fm i (by omega)
          (TateDisc.equiv (homRep A C) i x))
```
for every `x : TateDisc (homRep A C) i`.  This is exactly the identification that
the final assembly `dual-4-3-3-3` reads `Function.Bijective (thetaGeTwoCts …)` off
of, via `ContinuousAddEquiv.bijective`.

## CRITICAL faithfulness note

The target is the **continuous** dual (`nakayamaTateProfinitePosTargetDualEquiv`'s
identification `→ₜ+ QModZd`), **not** the full algebraic `→+ QModZ`: plain
`Function.Bijective (thetaGeTwo …)` into `→+ QModZ` is FALSE for `i ≥ 2`
(compact-infinite `A`-side).  See `dual-4-3-3`.

## Proof route (finite-layer coordinate agreement)

As in the `i ≤ 0` regime, the identification is a finite-layer coordinate
agreement checked at each open normal `U`, passing to the (co)limit:

* **theta side**: `dualityPairing₂_reflection`
  (`CFT/Duality/TopologicalPairing.lean`) already proves the layer-`U` reflection
  of the swapped whole-group pairing, INCLUDING the layerwise
  graded-commutativity sign `(-1)^{(i*(2-i)).natAbs}` of
  `cor:profinite-cup-pairing-swapped` (`profiniteCupSwapped_graded_comm`); the
  reflected value is `inv_{G/U}(x_U ∪ def_U y)` at level `U`.  This sign is
  independent of `U`, so it passes to the colimit.
* **NT side**: the `i ≥ 2` analogue of
  `aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos`
  (`CFT/ClassFormations/Reciprocity.lean`, STEP A, `i ≤ 0`) — the per-`U` layer
  coordinate of `nakayamaTateProfinitePos` reads as the cofinal layer
  Nakayama–Tate component via `nakayamaTatePosColimitLeg` /
  `nakayamaTateProfinitePosColimitAddEquiv` and
  `tateProfiniteLayerPontryaginDualEquiv`.

Both sides reduce to the same finite-layer Tate–Nakayama pairing
`inv_{G/U} ∘ tateCup` (up to the graded-comm sign carried identically on both
sides), so they agree layerwise; the agreement passes to the colimit.

The proof is decomposed into the children `dual-4-3-3-2-1` (NT-side pos-layer
coordinate bridge, the `i ≥ 2` analogue of STEP A), `dual-4-3-3-2-2` (theta-side
layer-coordinate agreement via `dualityPairing₂_reflection`), and
`dual-4-3-3-2-3` (colimit-passage assembly, which discharges the `sorry` below,
also consuming the target dual identification proof `dual-4-3-3-1-2`).
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Coordinate-agreement bridge for the `i ≥ 2` ℤ-free duality**
(`cf:nakayama-tate-profinite`, `i ≥ 2`, swapped pairing
`cor:profinite-cup-pairing-swapped`; `dual-4-3-3-2`, feeding `dual:abstract`(i)).

The continuous cup-adjoint `thetaGeTwoCts` equals the assembled profinite
Nakayama–Tate iso `nakayamaTateProfinitePos`, transported through the discrete
source incarnation `TateDisc.equiv` on the source and the target-side dual
identification `nakayamaTateProfinitePosTargetDualEquiv` (`dual-4-3-3-1`) on the
target.  Pointwise, for every `x : TateDisc (homRep A C) i`.

`eTgt` / `hTgtπ` are the canonical projection-compatible profinite incarnation
equiv of the `A`-side (`dual-1-3-2`), as in `thetaGeTwoCts` /
`thetaGeTwo_value_continuous`.

This is the analytic core of the `i ≥ 2` bijectivity: the final assembly
`dual-4-3-3-3` reads `Function.Bijective (thetaGeTwoCts …)` off this identity via
`ContinuousAddEquiv.bijective` on the composite of bijections.  It is proved by a
finite-layer coordinate agreement (`dualityPairing₂_reflection` on the theta side;
the pos analogue of STEP A on the NT side), passing to the colimit. -/
-- blueprint.tex cf:nakayama-tate-profinite (θᵢ = NT iso, i ≥ 2, A ℤ-free); dual:abstract (i)
theorem thetaGeTwoCts_eq_targetDualEquiv_nakayamaTateProfinitePos
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep A C) i) :
    thetaGeTwoCts A C fm hCd i hi hj eTgt hTgtπ x
      = nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
          (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)) := by
  -- Two `→ₜ+ QModZd` characters are equal iff they agree on every element `y`.
  apply ContinuousAddMonoidHom.ext
  intro y
  -- Represent the source class `x` at a *trivializing* finite layer `U := ι.obj V`
  -- (`dual-4-3-3-2-5`), so both per-layer coordinate readings apply.
  obtain ⟨V, xU, hxU⟩ := exists_trivializing_layer_rep A C hA i hi x
  -- Theta-side layer coordinate (`dual-4-3-3-2-2`): the signed swapped finite-layer
  -- pairing.  `aColimitLayerιHom` and `tateProfiniteι` are the same coprojection,
  -- so `hxU.symm` supplies the inflation hypothesis in the required form.
  have hL := thetaGeTwoCts_apply_layer A C fm hCd i hi hj eTgt hTgtπ
      ((trivializingProperty A).ι.obj V) x xU hxU.symm y
  -- Finite-layer reconciliation (`dual-4-3-3-2-4`): the `cofinalHomSidePos` character
  -- of `xU` equals (through `qCircleHom`, with the graded-comm sign) the signed
  -- swapped pairing at the deflated `A`-side layer coordinate.
  have hrec := finiteLayerDualityPairing₂_eq_cofinalHomSidePos A C hA fm i hi
      ((trivializingProperty A).ι.obj V) V.property xU
      (ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) hj
        ((trivializingProperty A).ι.obj V)) (eTgt y))
  -- RHS target-dual layer coordinate (`dual-4-3-3-2-6`): the same `cofinalHomSidePos`
  -- character, read into `Circle` through `qCircleHom`.
  have hR := qCircleHom_nakayamaTateProfinitePosTargetDualEquiv_apply_layer
      A C hA fm i hi hj eTgt hTgtπ V x xU hxU y
  -- Both sides map to the same `Circle` value under `qCircleHom ∘ ofAdd`; conclude by
  -- injectivity of `qCircleHom` (`foundations:H-2-ab`) and of `Multiplicative.ofAdd`.
  refine Multiplicative.ofAdd.injective (qCircleHom_injective ?_)
  rw [hL]
  -- Both sides equal the `cofinalHomSidePos` `Circle` character: the theta side via
  -- the reconciliation `hrec`, the target-dual side via `hR`.  `exact` closes the
  -- defeq `finiteLayerSystem`/`groupCohomology` annotation gap on the two layer
  -- readings of the same finite-layer object.
  exact (hR.trans hrec).symm

end TateCohomology
