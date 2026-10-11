/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Part 9: the general-degree (`i ≤ -2`) norm-transition structure of profinite Tate threads

This module records the *thread-level* norm-transition structure of the profinite
Tate limit `Θⁱ(G, A) = varprojlim_U Ĥⁱ(G/U, A^U)` that the flexibility lemma
(`\label{cf:flexibility}`, blueprint.tex ~7354–7378) unravels in degrees
`i ≤ -2`.  The blueprint argument runs as follows: for `i ≤ -2` the layer
`Θⁱ(G/U, A^U)` is computed on the complete standard complex
(`\label{foundations:tate-def}`) as cocycles modulo coboundaries, and a compatible
thread in `varprojlim_U C^•(G/U, A^U)` has `U`-component whose values are
*simultaneously* norm-images `Norm_{U/V}(a_V)` from **every** `V ⊆ U`, hence lie
in `⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A = universalNorms ⊆ A(U)`.

At the level of the actual profinite Tate object
(`ContinuousCohomology.tateProfinite`), that "simultaneous norm-image from
every `V ⊆ U`" content is exactly the statement that the `U`-leg
`tateProfiniteπ A i U` factors, for **each** `V ⊆ U`, through the deflation/norm
transition `tateProfiniteTransition A (V ≤ U) i`.  Consequently the image of the
`U`-leg lands in the intersection over all `V ⊆ U` of the transition images —
the object-level incarnation of `⋂_{V ⊆ U} Norm_{U/V} A^V`.

## What this provides

* `tateProfiniteπ_range_le_transition` — for `V ⊆ U`, the range of the `U`-leg
  `tateProfiniteπ A i U` is contained in the range of the transition
  `tateProfiniteTransition A (V ≤ U) i` (immediate from the cone identity
  `tateProfiniteπ_comp_transition`).
* `tateProfiniteπ_range_le_iInf_transition` — the packaged "simultaneous
  norm-image from every `V ⊆ U`" statement: the range of the `U`-leg is contained
  in the infimum (intersection) over all `V ⊆ U` of the transition ranges.

These are the general-degree (all `i ≤ 0`, in particular `i ≤ -2`) norm-transition
presentation the thread argument of `cf:flexibility` needs; the consumer task
`class-formations-5-2-1-1-1` bridges the transition ranges to
`universalNorms ⊆ A(U) = F.residualRep U` and thence to
`range((tateCohomologyFunctor i).map (F.inclusion U))`.

## Reuse

Built directly over `ContinuousCohomology.tateProfiniteπ`,
`tateProfiniteTransition`, and the cone identity `tateProfiniteπ_comp_transition`
(`CFT/ProfiniteCohomology/Tate.lean`).  No new definitions of Tate objects: the
whole point is that the norm-transition structure is already carried by the
existing deflation inverse system.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- **General-degree norm-transition structure (single level).**  For `V ⊆ U`
open normal in `G` and `i ≤ 0`, the range of the profinite Tate `U`-leg
`tateProfiniteπ A i U` is contained in the range of the deflation/norm transition
`tateProfiniteTransition A (V ≤ U) i`.

This is the object-level incarnation of the blueprint fact that the `U`-component
of a compatible thread is a norm-image `Norm_{U/V}(a_V)` from the level `V`: the
cone identity `tateProfiniteπ_comp_transition` exhibits the `U`-leg as the
`V`-leg followed by the transition, so its image lies in the transition's image. -/
-- blueprint.tex cf:flexibility (general-degree cocycle-mod-coboundary norm-image
-- presentation, i ≤ -2: the U-component is a norm-image Norm_{U/V}(a_V) from V)
theorem tateProfiniteπ_range_le_transition (i : ℤ) (hi : i ≤ 0)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    LinearMap.range (tateProfiniteπ A i hi U).hom
      ≤ LinearMap.range (tateProfiniteTransition A hVU i hi).hom := by
  rw [← tateProfiniteπ_comp_transition A i hi hVU, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

omit [TotallyDisconnectedSpace G] in
/-- **General-degree norm-transition structure (all levels simultaneously).**  For
`i ≤ 0` and open normal `U`, the range of the profinite Tate `U`-leg
`tateProfiniteπ A i U` is contained in the intersection, over all open normal
`V ⊆ U`, of the ranges of the deflation/norm transitions
`tateProfiniteTransition A (V ≤ U) i`.

This is the packaged "simultaneous norm-image from every `V ⊆ U`" content that
`cf:flexibility` uses in degrees `i ≤ -2`: the object-level form of
`⋂_{V ⊆ U} Norm_{U/V} A^V` (`= N_U A = universalNorms`).  The consumer task
`class-formations-5-2-1-1-1` identifies this intersection with
`universalNorms ⊆ A(U) = F.residualRep U` to obtain the flexibility range
containment. -/
-- blueprint.tex cf:flexibility (general-degree cocycle-mod-coboundary norm-image
-- presentation, i ≤ -2: values in ⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A)
theorem tateProfiniteπ_range_le_iInf_transition (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) :
    LinearMap.range (tateProfiniteπ A i hi U).hom
      ≤ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
          LinearMap.range (tateProfiniteTransition A hVU i hi).hom :=
  le_iInf fun _V => le_iInf fun hVU =>
    tateProfiniteπ_range_le_transition A i hi hVU

end ContinuousCohomology
