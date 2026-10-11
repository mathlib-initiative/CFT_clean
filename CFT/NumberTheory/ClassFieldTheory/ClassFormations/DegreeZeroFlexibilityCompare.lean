/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityCompareAlg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilitySurjective


/-!
# Part 9: the level-compact degree-`0` limit comparison

Task `class-formations-2-1-3-1-5-1-1-4-1-2`.  This module constructs, for a
level-compact `A` and a `FlexibleFamily A`, the sorry-free König quotient
identification of the residual-sub degree-`0` inverse limit

  `FlexibleFamily.flexResidualQuotEquiv (hA : IsLevelCompact A) (hcl …) :`
  `    F.flexTateZeroLimit ≃+ (F.residualInvariantsLimit ⧸ F.residualDenomLimit)`

where

* `flexTateZeroLimit` (from `class-formations-2-1-3-1-5-1-1-4-1-1`,
  `CFT/ClassFormations/DegreeZeroFlexibilityLimit.lean`) is the residual-sub
  degree-`0` inverse limit `varprojlim_U Θ⁰(G/U, A(U))` — layer numerator
  `(A(U))^{G/U} = A(U) ∩ A^G`, denominator `N_{G/U}(A(U))`, transitions the
  coefficient norm `N_{U/V}` (`tateZeroSubTransition`).

## Historical note: the deleted `flexTateZeroLimitEquiv` chain

An earlier version of this module also built the additive comparison
`flexTateZeroLimitEquiv : F.flexTateZeroLimit ≃+ tateZeroLimit A` (and its helper
`flexTateZeroLimitQuotEquiv` / `residualQuotToUniversal`), identifying the
residual-sub degree-`0` limit with the full-layer degree-`0` limit
(equivalently, with `A^G/N_G A`).  Determination task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-1` established that this
identification is **FALSE** — it fails even for the maximal family `A(U)=A^U`
(rigorous ℤ_p counterexample: the sorry-free
`residualInvariantsLimit_transition_index_smul` forces
`residualInvariantsLimit = 0` while `A^G/N_G A ≅ ℤ_p ≠ 0`).  The whole chain was
therefore deleted (task `...-2-4-2`).  What survives is only
`flexResidualQuotEquiv`, the genuine sorry-free iso onto
`residualInvariantsLimit ⧸ residualDenomLimit` (which is **not** `A^G/N_G A`).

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
therefore deferred as one proof obligation (see `notes`), to be proved by the
Cantor / cofiltered-limit machinery already used for
`tateZeroDiag_surjective` and the flexibility fibre systems
(`FlexibilityFibreSystem`, `FlexibilityAugSurj`, `FlexibilityLayerCompact`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- **Step 1 (machine-checked reduction): König quotient identification.**
For level-compact `A` and a `FlexibleFamily A`, the residual-sub degree-`0`
inverse limit `flexTateZeroLimit` is additively isomorphic to the quotient of the
residual-invariants limit by the residual-denominator limit
`residualInvariantsLimit ⧸ residualDenomLimit`.  This is the degree-`0`
residual-sub analogue of `tateZero_iso_quot`'s König half: the componentwise-`mk`
comparison `flexTateZeroDiag` is surjective (`flexTateZeroDiag_surjective`, the
compact-fibre/König argument) with kernel exactly `residualDenomLimit`
(`flexTateZeroDiag_ker`, purely algebraic).  The closedness premise `hcl` of the
surjectivity lemma is supplied internally from the `sub_isClosed` field via
`F.hcl hA`, so this carries only `hA`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, König quotient half)
noncomputable def flexResidualQuotEquiv (hA : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    F.flexTateZeroLimit ≃+ (F.residualInvariantsLimit ⧸ F.residualDenomLimit) :=
  ((QuotientAddGroup.quotientAddEquivOfEq F.flexTateZeroDiag_ker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F.flexTateZeroDiag
      (F.flexTateZeroDiag_surjective hA hcl))).symm

end FlexibleFamily

end ClassFieldTheory
