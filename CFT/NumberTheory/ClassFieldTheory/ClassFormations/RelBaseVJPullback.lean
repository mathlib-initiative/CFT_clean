/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelBaseVWholeGroup

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExact


/-!
# Part 9: `j`-pullback of a base-`V` universal norm through the norm limit

This module composes the two mechanizable, `hdiv`-free engine steps of the
route-B discharge of the crux `exists_fixedRep_A'_normTransition_eq`
(task `…-steering-3-1-2-1`):

* **step (1)** `layerNormLimit_exists_of_layerUniversalNorms`
  (`RelBaseVWholeGroup.lean`) — extend a level-`V` universal norm to a
  whole-group thread `Y ∈ layerNormLimit`; and
* **step (2)** `layerNormLimitMap_surjective`
  (`TateLESLimitExactNormSideExact.lean`) — pull a `layerNormLimit A''` thread
  back through the `j`-induced norm-limit map to a `layerNormLimit A` thread.

## Main result

* `layerNormLimit_jSlice_of_layerUniversalNorms` — for
  `a₀ ∈ layerUniversalNorms A V`, under the level-compact/continuity data and the
  blueprint surjectivity hypothesis `UNSurjHyp A A'' j`, there is a whole-group
  thread `X ∈ layerNormLimit A` whose `V`-slice `X_V` has the *same* `j`-image
  as `a₀`:  `j(X_V) = j(a₀)`.

This is exactly the frontier of the route-B recipe: it produces the whole-group
`X` with `j(X_V) = j(a₀)`, `hdiv`-free and firewall-clean, so the sole remaining
content of the crux is the `hznorm`-driven U-slice correction (recipe step (3))
plus the inlined residual-`j`-lift read-off
(`normTransition_preimage_of_residualJLift`, step (4)).  It is NOT a wrapper of
the crux: it does not consume `hznorm`, does not mention the level-`U` lift `z`,
and does not produce the crux output `c` — it is the purely functorial
whole-group pullback that any level-pair correction is then applied to.

## Reuse

`layerNormLimit_exists_of_layerUniversalNorms` (step (1)),
`fhom_mem_layerUniversalNorms` (functoriality of `\UN`),
`layerNormLimitMap_surjective` (step (2)), `layerNormLimitMap_coe`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A' A A'' : Rep.{u} k G} {i : A' ⟶ A} {j : A ⟶ A''}

/-- **`j`-pullback of a base-`V` universal norm (route-B recipe steps (1)+(2)).**
For a level-`V` universal norm `a₀ ∈ \UN_V(A)`, there is a whole-group thread
`X ∈ layerNormLimit A` whose `V`-slice has the same `j`-image as `a₀`:
`j(X_V) = j(a₀)`.

Construction: apply the whole-group section
`layerNormLimit_exists_of_layerUniversalNorms` to
`j(a₀) ∈ \UN_V(A'')` (`fhom_mem_layerUniversalNorms`) to obtain
`Y ∈ layerNormLimit A''` with `Y_V = j(a₀)`, then pull `Y` back through
`layerNormLimitMap_surjective` to `X ∈ layerNormLimit A` with
`layerNormLimitMap j X = Y`; reading off the `V`-slice gives `j(X_V) = j(a₀)`.
`hdiv`-free, firewall-clean. -/
-- blueprint.tex cf:tate-les-lc-surj (whole-group `j`-preimage of a base-`V` universal norm)
theorem layerNormLimit_jSlice_of_layerUniversalNorms
    (hlcA : IsLevelCompact A) (hlcA' : IsLevelCompact A')
    (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i) (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : UNSurjHyp A A'' j)
    {V : OpenNormalSubgroup G} {a₀ : Rep.quotientToInvariants A V.toSubgroup}
    (ha₀ : a₀ ∈ layerUniversalNorms A V) :
    ∃ X : layerNormLimit A,
      (fixedRepMap A A'' j V.toSubgroup).hom (X.val (OrderDual.toDual V))
        = (fixedRepMap A A'' j V.toSubgroup).hom a₀ := by
  -- step (1): the level-`V` universal norm `j(a₀)` lifts to a whole-group thread `Y`.
  have hjmem : (fixedRepMap A A'' j V.toSubgroup).hom a₀ ∈ layerUniversalNorms A'' V :=
    fhom_mem_layerUniversalNorms A A'' j V ha₀
  obtain ⟨Y, hY⟩ := layerNormLimit_exists_of_layerUniversalNorms hlcA'' hjmem
  -- step (2): pull `Y` back through the `j`-induced norm-limit map.
  obtain ⟨X, hX⟩ := layerNormLimitMap_surjective hlcA' hlcA hlcA'' hi hj hsurj Y
  refine ⟨X, ?_⟩
  -- read off the `V`-slice of `layerNormLimitMap j X = Y`.
  have hslice := congrArg
    (fun z : layerNormLimit A'' => z.val (OrderDual.toDual V)) hX
  dsimp only at hslice
  rw [layerNormLimitMap_coe] at hslice
  -- `hslice : j(X_V) = Y_V`; combine with `hY : Y_V = j(a₀)`.
  exact hslice.trans hY

end ClassFieldTheory
