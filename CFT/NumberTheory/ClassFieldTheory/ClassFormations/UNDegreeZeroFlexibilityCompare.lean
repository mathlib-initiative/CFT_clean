/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibilitySurjective


/-!
# The UN level-compact degree-`0` limit comparison (mostly DELETED as FALSE)

Task `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2`.  This module formerly
constructed, for a level-compact `A` and a `UNFlexibleFamily A`, the additive
isomorphism `UNFlexibleFamily.flexTateZeroLimitEquiv : F.flexTateZeroLimit ≃+
tateZeroLimit A` between the two degree-`0` inverse limits, via
`flexTateZeroLimitQuotEquiv` and `flexTateZeroResidualQuotEquiv`.

**`flexTateZeroResidualQuotEquiv`, `flexTateZeroLimitQuotEquiv` and
`flexTateZeroLimitEquiv` were DELETED as FALSE** (task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`): a rigorous `ℤ_p`
counterexample forces `residualInvariantsLimit = 0` while `A^G/N_G A ≠ 0`, so the
residual-quotient comparison cannot hold.  Only the sorry-free
`flexTateZeroLimitKerQuotEquiv` (the machine-checked kernel identification
`flexTateZeroLimit ≃+ residualInvariantsLimit ⧸ residualDenomLimit`) survives.
`TateLESBoundaryZero.tateδZero` was re-derived via the snake δ⁻¹
(`tateδZeroSnake`) and no longer consumes this comparison.

Historical description of the (now deleted) `flexTateZeroLimitEquiv`, where

* `flexTateZeroLimit` (from `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-1`,
  `CFT/ClassFormations/UNDegreeZeroFlexibilityLimit.lean`) is the residual-sub
  degree-`0` inverse limit `varprojlim_U Θ⁰(G/U, A(U))` — layer numerator
  `(A(U))^{G/U} = A(U) ∩ A^G`, denominator `N_{G/U}(A(U))`, transitions the
  coefficient norm `N_{U/V}` (`tateZeroSubTransition`); and
* `tateZeroLimit A` (`CFT/ClassFormations/UniversalNormLimits.lean`) is the
  full-layer degree-`0` inverse limit `varprojlim_U (A^G / N_{G/U}A^U)` — layer
  numerator the full `A^G`, transitions the identity/quotient projections
  (`tateZeroTransition`).

This is the blueprint's degree-`0` "replace `N_U A = N_{G/U}A^U` by the
norm-compatible submodule `A(U)`" step (`\label{cf:universal-norms-lc}`, degree-`0`
column).  It is an isomorphism **only on the inverse limits**, NOT layerwise: the
layer objects `Θ⁰(G/U,A^U)` and `Θ⁰(G/U,A(U))` genuinely differ (the numerators
`A^G` vs `(A(U))^{G/U}` differ, and the transitions differ — identity vs the norm
`N_{U/V}`).

This is the faithful `\UN` analogue of the `FlexibleFamily` comparison
`FlexibleFamily.flexTateZeroLimitEquiv`
(`CFT/ClassFormations/DegreeZeroFlexibilityCompare.lean`, task
`class-formations-2-1-3-1-5-1-1-4-1-2`); it mirrors that construction verbatim on
the `UNFlexibleFamily` residual objects.

## Why this does not split into a "diagonal + kernel" algebra half

The parent task suggested mirroring `tateZeroDiag` / `tateZeroDiag_ker` /
`tateZeroDiag_surjective` by first building a diagonal `A^G → flexTateZeroLimit`
and proving its kernel is the universal norms.  That split does **not** apply
here: for `tateZeroLimit` the diagonal `c ↦ (mk c)_U` is well defined because
every layer has numerator the full `A^G` and the transitions are the identity;
for `flexTateZeroLimit` the layer numerator is `(A(U))^{G/U} = A(U) ∩ A^G`, so a
`c ∈ A^G` does **not** in general give a layer element `mk c ∈ (A(U))^{G/U}/…`,
and even the coherent lift `(A(U))^{G/U}` components must be chosen compatibly
under the *norm* transitions `N_{U/V}`.  Producing such a coherent family from a
class in `A^G/N_G A` is itself the cofiltered-limit / König argument
(`cf:universal-norms-lean`), so there is no algebra-only half to peel off before
the compactness step; the comparison is a single limit-level statement.  It is
therefore deferred as one proof obligation (child
`class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1`), to be proved by the
Cantor / cofiltered-limit machinery already used for `tateZeroDiag_surjective`
and the UN fibre systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- **Surjectivity + kernel half of the residual-sub degree-`0` identification.**
Using the König surjectivity `flexTateZeroDiag_surjective`
(`UNDegreeZeroFlexibilitySurjective.lean`, with the closedness premise supplied by
the structure field `F.sub_isClosed hA`) together with the algebraic kernel
identification `flexTateZeroDiag_ker`
(`UNDegreeZeroFlexibilityCompareAlg.lean`, `ker = residualDenomLimit`), the
componentwise-`mk` comparison map `flexTateZeroDiag` induces an additive
isomorphism

  `flexTateZeroLimit ≃+ (residualInvariantsLimit ⧸ residualDenomLimit)`.

This mirrors the quotient-by-kernel construction of `tateZero_iso_quot` /
`tateNegOne_iso_quot` (`UniversalNormLimits.lean`) verbatim: apply
`QuotientAddGroup.quotientKerEquivOfSurjective` and rewrite the kernel with
`quotientAddEquivOfEq`.  It is the machine-checked part of the degree-`0`
residual-sub identification. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `flexTateZeroLimit ≃ resInvLim/resDenom`)
noncomputable def flexTateZeroLimitKerQuotEquiv (hA : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    F.flexTateZeroLimit ≃+ (F.residualInvariantsLimit ⧸ F.residualDenomLimit) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective F.flexTateZeroDiag
      (F.flexTateZeroDiag_surjective hA hcl)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq F.flexTateZeroDiag_ker)

-- Historical note: the FALSE degree-`0` limit-comparison chain
-- (`flexTateZeroResidualQuotEquiv`, `flexTateZeroLimitQuotEquiv`,
-- `flexTateZeroLimitEquiv`) was DELETED (task
-- `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`).
-- `flexTateZeroResidualQuotEquiv` was proven FALSE (a rigorous `ℤ_p`
-- counterexample forces `residualInvariantsLimit = 0` while `A^G/N_G A ≠ 0`), so
-- the whole UN deg-`0` flexibility-limit identification of `tateProfinite A' 0`
-- was removed and `TateLESBoundaryZero.tateδZero` re-derived via the sorry-free
-- snake δ⁻¹ (`tateδZeroSnake`, `TateLESBoundaryZeroSnake.lean`).
-- `flexTateZeroLimitKerQuotEquiv` above is sorry-free and kept.

end UNFlexibleFamily

end ClassFieldTheory
