/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual


/-!
# Theta-side layer-coordinate agreement, `i ≥ 2` (`cf:nakayama-tate-profinite`)

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, the swapped pairing
`cor:profinite-cup-pairing-swapped`), feeding `\label{dual:abstract}` part (i),
`ℤ`-free branch.  This module is the theta-side half of the coordinate-agreement
bridge `dual-4-3-3-2` (child `dual-4-3-3-2-2`); it is the `i ≥ 2` analogue of the
`i ≤ 0` theta-side layer lemma `dual-4-3-1-3`.

## Deliverable

For `A : Rep ℤ G` finitely generated `ℤ`-free discrete, `C` a level-compact
`FormationModule` (`IsDiscrete C`), `i ≥ 2`, `hj : (2 - i : ℤ) ≤ 0`, and
`eTgt` / `hTgtπ` as in `thetaGeTwoCts`, we express the layer-`U` coordinate of the
continuous cup-adjoint character `thetaGeTwoCts A C fm hCd i hi hj eTgt hTgtπ x`
— i.e. its value on a source class `x` inflated from the finite layer `U` — as the
signed finite-layer swapped duality pairing
```
  (-1)^{(i*(2-i)).natAbs} • inv_{G/U}(def_U y ∪ x_U)
    = (-1)^{(i*(2-i)).natAbs} • finiteLayerDualityPairing₂ A C fm i hi U (def_U y) x_U
```
supplied by `dualityPairing₂_reflection`
(`CFT/Duality/TopologicalPairing.lean`).

The graded-commutativity sign `(-1)^{(i*(2-i)).natAbs}`
(`profiniteCupSwapped_graded_comm`) is carried explicitly and is **independent of
`U`**, so it passes to the colimit; it must appear identically on the NT side
(`dual-4-3-3-2-1`) so that the two coordinates match layerwise.

## Route / reuse

* `thetaGeTwoCts_apply_apply` (`TopologicalDual.lean`):
  `thetaGeTwoCts … x y = QModZd.ofHom (thetaGeTwo … (TateDisc.equiv … x)) (eTgt y)`,
  and `thetaGeTwo = dualityPairingSwapped` is defeq to `dualityPairing₂`.
* `dualityPairing₂_reflection` (`TopologicalPairing.lean`, fully proved) is the
  whole-group ↦ finite-layer reflection with the sign; applied to `x = inf(x_U)`
  and the whole-group `A`-factor `eTgt y` (deflated to the layer by `tateProfiniteπ`
  via the projection-compatibility hypothesis `hTgtπ`).

This mirrors the nonpos theta-side layer lemma (`dual-4-3-1-3`) / the `i ≤ 0`
`dualityPairing_reflection` usage in `FreeBijectivityNonpos`.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Theta-side layer coordinate of `thetaGeTwoCts` (`i ≥ 2`)**
(`dual:topological-pairing`(b) / `cor:profinite-cup-pairing-swapped`).

If the source class `x : TateDisc (homRep A C) i` is inflated from the finite
layer `U`, i.e. `TateDisc.equiv (homRep A C) i x = inf(x_U)` for
`x_U : Hⁱ(G/U, Hom(A,C)^U)` (via the colimit coprojection `tateProfiniteι`), then
the value of the continuous cup-adjoint character `thetaGeTwoCts … x` on any
`A`-side class `y` reads as the signed finite-layer swapped duality pairing
```
  (-1)^{(i*(2-i)).natAbs} • inv_{G/U}(def_U(eTgt y) ∪ x_U),
```
where `def_U(eTgt y) = tateProfiniteπ A (2-i) hj U (eTgt y)` is the deflation of
the negative `A`-factor to the layer `U`.  The sign is the
graded-commutativity sign of the swapped cup and is independent of `U`.

This is the `i ≥ 2` analogue of the `i ≤ 0` `dualityPairing_reflection` reading
of `thetaLeZeroCts`; it feeds the colimit-passage assembly `dual-4-3-3-2-3`. -/
-- blueprint.tex dual:topological-pairing (b)
-- (θᵢ layer coordinate = (-1)^{i(2-i)} inv_{G/U}(def_U y ∪ x_U), i ≥ 2)
theorem thetaGeTwoCts_apply_layer (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (U : OpenNormalSubgroup G)
    (x : TateDisc (homRep A C) i)
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat))
    (hxU : TateDisc.equiv (homRep A C) i x
      = ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι (homRep A C) i (by omega) U) xU)
    (y : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :
    thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x y
      = (((-1 : ℤ) ^ (i * (2 - i)).natAbs) • finiteLayerDualityPairing₂ A C fmC i hi U
          (ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) hj U) (eTgt y)) xU : QModZd) := by
  -- `thetaGeTwo = dualityPairing₂` is the rfl API lemma `thetaGeTwo_eq_dualityPairing₂`
  -- (verdict `dashboard/definitions/TateCohomology.dualityPairing₂.json`).
  rw [thetaGeTwoCts_apply_apply, thetaGeTwo_eq_dualityPairing₂, QModZd.ofHom_apply, hxU,
    dualityPairing₂_reflection A C fmC hCd i hi U xU (eTgt y)]

end TateCohomology
