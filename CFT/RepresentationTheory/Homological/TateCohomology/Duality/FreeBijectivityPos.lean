/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CoordinateAgreementPos


/-!
# ℤ-free branch, `i ≥ 2`: bijectivity of `θᵢ` (`dual:abstract` (i))

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, the swapped pairing
`cor:profinite-cup-pairing-swapped`), feeding `\label{dual:abstract}` part (i),
`ℤ`-free branch.  This module is the **final assembly** of `dual-4-3-3`
(`dual-4-3-3-3`): it states the **bijectivity** of the continuous adjoint pairing
map `thetaGeTwoCts` for a finitely generated `ℤ`-free discrete `A`, in every
degree `i ≥ 2`, so the `dual-4-2` packaging lemmas and the `dual-4-5` final
assembly can consume it.

## The statement

For `A : Rep ℤ G` with `[Module.Finite ℤ A] [Module.Free ℤ A]` (discrete,
`IsDiscrete A`) and `C` a level-compact `FormationModule` (`IsDiscrete C`), the
continuous adjoint pairing map
```
  θᵢ = thetaGeTwoCts : Ĥⁱ(G,Hom(A,C)) → (Ĥ²⁻ⁱ(G,A) →ₜ+ ℚ/ℤ)
```
is a **bijection** for every `i ≥ 2`.

## CRITICAL faithfulness note

The target is the **continuous** dual (`→ₜ+ QModZd`), **not** the full algebraic
`→+ QModZ`: plain `Function.Bijective (thetaGeTwo …)` into `→+ QModZ` is FALSE for
`i ≥ 2` (compact-infinite `A`-side).  See `dual-4-3-3`.

## Proof route

The proof is a two-step composite (`dual-4-3-3-3`), reusing the two completed
children of `dual-4-3-3`:

1. Rewrite `thetaGeTwoCts` by the coordinate agreement
   `thetaGeTwoCts_eq_targetDualEquiv_nakayamaTateProfinitePos` (`dual-4-3-3-2`)
   into the composite
   `⇑(nakayamaTateProfinitePosTargetDualEquiv …) ∘
    ⇑(nakayamaTateProfinitePos …) ∘ ⇑(TateDisc.equiv …)`.
2. Each factor is bijective:
   * `TateDisc.equiv (homRep A C) i` is an `≃+` (`AddEquiv.bijective`);
   * `nakayamaTateProfinitePos A hA fmC i _` is a `ContinuousAddEquiv`
     (`ContinuousAddEquiv.bijective`);
   * `nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ` (`dual-4-3-3-1`)
     is a `ContinuousAddEquiv` (`ContinuousAddEquiv.bijective`).
   `Function.Bijective.comp` (twice) gives the result.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Bijectivity of `θᵢ` for `i ≥ 2`, `A` `ℤ`-free** (`dual:abstract`(i),
`ℤ`-free branch; blueprint `cf:nakayama-tate-profinite`, `i ≥ 2`, swapped pairing
`cor:profinite-cup-pairing-swapped`).  The continuous adjoint pairing map
`thetaGeTwoCts` is a bijection for every `i ≥ 2`, furnished by the profinite
Tate–Nakayama isomorphism `nakayamaTateProfinitePos` transported through the
source incarnation `TateDisc.equiv` and the target-side dual identification
`nakayamaTateProfinitePosTargetDualEquiv` (`dual-4-3-3-1`).  Consumed by the
`dual-4-2` packaging and the `dual-4-5` final assembly (which turn this bijection,
plus additivity and forward continuity, into the `ContinuousAddEquiv` of
`dual:abstract`(i)).

`eTgt` / `hTgtπ` are the canonical projection-compatible profinite incarnation
equiv of the `A`-side (`dual-1-3-2`), as in `thetaGeTwoCts`.

**Faithfulness**: the target is the continuous dual `→ₜ+ QModZd`; the algebraic
`Bijective (thetaGeTwo …)` into `→+ QModZ` is FALSE for `i ≥ 2`. -/
-- blueprint.tex cf:nakayama-tate-profinite (θᵢ bijective, i ≥ 2, A ℤ-free); dual:abstract (i)
theorem thetaGeTwoCts_bijective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Bijective (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ) := by
  -- Bring the `letI`-provided topologies of the middle/target carriers into scope so
  -- the `ContinuousAddEquiv`s below elaborate (they are `@[reducible]` defs, not
  -- global instances).
  let := homTateTopologyAll A hA fmC i
  let := aSideTopology A (2 - i)
  -- Coordinate agreement (`dual-4-3-3-2`): `θᵢ` is the composite of three bijections.
  have hfun : (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ)
      = ⇑(nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ) ∘
          ⇑(nakayamaTateProfinitePos A hA fmC i (by omega)) ∘
          ⇑(TateDisc.equiv (homRep A C) i) := by
    funext x
    exact thetaGeTwoCts_eq_targetDualEquiv_nakayamaTateProfinitePos
      A C hA fmC hCd i hi hj eTgt hTgtπ x
  rw [hfun]
  exact (nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ).bijective.comp
    ((nakayamaTateProfinitePos A hA fmC i (by omega)).bijective.comp
      (TateDisc.equiv (homRep A C) i).bijective)

end TateCohomology
