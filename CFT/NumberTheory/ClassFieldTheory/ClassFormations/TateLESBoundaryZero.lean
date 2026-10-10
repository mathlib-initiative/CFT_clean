/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryConeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinalZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormFlexibleFamily

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualFamilyClosed

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibility

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLES


/-!
# Part 9: the terminal connecting map `δ⁻¹ : Θ⁻¹(G,A'') ⟶ Θ⁰(G,A')` of the LES

Task `class-formations-2-1-3-1-5` (terminal connecting map of the level-compact
Tate long exact sequence, blueprint `\label{cf:tate-les-lc}`(i), terminal segment
at `Θ⁰`).  The level-compact Tate LES of `cf:tate-les-lc`(i) ends at `Θ⁰`:

  `… → Θ⁻¹(G,A') → Θ⁻¹(G,A) → Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') → Θ⁰(G,A) → Θ⁰(G,A'')`,

so its **terminal** connecting map `δ⁻¹` has source degree `-1` and **target
degree `0`**.  This is not covered by the negative-range construction of
`class-formations-2-1-3-1` (all of `flexibility`, `flexibilityDiagram`,
`flexibilityLimit` require target degree `≤ -1`); the degree-`0` target is
identified separately by the degree-`0` flexibility machinery
(`DegreeZeroFlexibility.lean`) and the terminal degree-`0` boundary cone
`surjColumnδConeZero` (`SurjectivityColumnBoundaryConeZero.lean`).

## Assembly

For a left-exact `0 → A' →ⁱ A →ʲ A''` with `A', A''` level-compact and
`UNSurjHyp A A'' j`, the terminal connecting map is `tateδZeroSnake`
(`TateLESBoundaryZeroSnake.lean`), the composite

  `tateProfinite A'' (-1)`
    `≅ varprojlim_U Θ⁻¹(G/U, \UN_U(A''))`            (`tateδZeroSnakeSourceIso`)
    `⟶ unSnakeTargetLimit …`                          (`unSnakeδFactoredLimit`)
    `≅ tateProfinite A' 0`                             (`tateδZeroSnakeTargetIso`,
                                                        via `tateProfiniteZeroIsoQuot`)

The left-exactness data `(hij, hexact, hmono)`, level-compactness, continuity and
`UNSurjHyp A A'' j` are carried throughout.  This is the sorry-free snake δ⁻¹; the
target side does NOT use any degree-`0` flexibility-limit step.

## Reuse

`tateδZeroSnake` (`TateLESBoundaryZeroSnake.lean`).  The former composite ended
in the inverse of the UN `flexibilityZero`; that entire UN deg-`0`
flexibility-limit chain rested on the FALSE `flexTateZeroResidualQuotEquiv` and
was deleted (task `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The terminal connecting map `δ⁻¹` of the level-compact Tate LES**
(blueprint `\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`,
blueprint.tex ~7316–7333): for a left-exact sequence `0 → A' →ⁱ A →ʲ A''` with
`A'` and `A''` level-compact and `UNSurjHyp A A'' j`, the map

  `δ⁻¹ : tateProfinite A'' (-1) ⟶ tateProfinite A' 0`.

Defined as `tateδZeroSnake` (`TateLESBoundaryZeroSnake.lean`): the source
`tateProfinite A'' (-1)` is identified with the δ-kills-`Y` flexibility limit
`varprojlim_U Θ⁻¹(G/U, \UN_U(A''))` (`tateδZeroSnakeSourceIso`), pushed through
the factored limit-level snake connecting map `varprojlim_U δ̄_U`
(`unSnakeδFactoredLimit`), and the target reconciled with `tateProfinite A' 0`
via the sorry-free `tateProfiniteZeroIsoQuot` (`tateδZeroSnakeTargetIso`) — with
NO degree-`0` flexibility-limit identification of `tateProfinite A' 0`.

This replaces the earlier composite that ended in the inverse of the degree-`0`
UN flexibility identification `flexibilityZero`; that whole UN deg-`0`
flexibility-limit chain rested on the FALSE `flexTateZeroResidualQuotEquiv` and
was deleted (task `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`).  The
type `tateProfinite A'' (-1) ⟶ tateProfinite A' 0` is unchanged and load-bearing
for the `i = -1` branch of `tateδLES` (`TateLESBoundary.lean`).

Cite: `cf:tate-les-lc`(i) (final connecting map at `Θ⁰`). -/
-- blueprint.tex cf:tate-les-lc(i) (terminal δ⁻¹ connecting map at Θ⁰, ~7316–7333)
-- `@[implicit_reducible]`: a transparent wrapper — the named snake connecting map
-- `tateδZeroSnake` applied to the same data (an alias).
@[implicit_reducible]
noncomputable def tateδZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    tateProfinite A'' (-1) ⟶ tateProfinite A' 0 :=
  tateδZeroSnake A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h

end ClassFieldTheory
