/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFlexibilityCompare


/-!
# Part 9: the A(U)-side degree-`(-1)` quotient-limit iso, assembled

Task `class-formations-5-3-3-1-2-3` (final assembly of the parent deliverable
`class-formations-5-3-3-1-2`).  This module is the degree-`(-1)`, `A(U)`-side
analogue of `FlexibleFamily.flexResidualQuotEquiv`
(`DegreeZeroFlexibilityCompare.lean`; the former degree-`0`
`flexibilityLimitZeroIsoQuot` was deleted as FALSE, task `...-2-3-2-4-2`).
Blueprint `\label{cf:flexibility}`
(blueprint.tex ~7378–7415).

## Main definition

* `FlexibleFamily.flexibilityLimitNegOneIsoQuot` — the degree-`(-1)` flexibility
  limit `varprojlim_U Θ⁻¹(G/U, A(U))` is isomorphic, as a `ModuleCat.{u} k`, to
  the quotient of the two inverse limits `negOneLimitOverSub ⧸ augLimitSub`
  (formed via the `Submodule k` refinements `negOneLimitOverSubMod` /
  `augLimitSubModOver`).  It is the composite of the concrete-model iso
  `flexibilityLimitNegOneIsoModel` (child `...-2-1`) with the
  `varprojlim`-commutes-with-quotient `k`-linear equiv `negOneLimitCommQuotEquiv`
  (child `...-2-2`), turned into a `ModuleCat` iso via `.toModuleIso`.

-- blueprint.tex cf:flexibility (i = -1 A(U)-side presentation)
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

/-- **A(U)-side degree-`(-1)` flexibility limit ≅ quotient of inverse limits**
(`\label{cf:flexibility}`, `i = -1` A(U)-side presentation): the degree-`(-1)`
flexibility limit `varprojlim_U Θ⁻¹(G/U, A(U))` is isomorphic to the quotient
`negOneLimitOverSub ⧸ augLimitSub` (formed via the `Submodule k` refinements).

This is the degree-`(-1)` residual-quotient analogue of `flexResidualQuotEquiv`.  It is the
composite of (a) the concrete-model iso `flexibilityLimitNegOneIsoModel`
(`flexibilityLimit (-1) hi ≅ ModuleCat.of k ↥(flexTateNegOneLimitSub)`, child
`...-2-1`) and (b) the `k`-linear `varprojlim`-commutes-with-quotient equiv
`negOneLimitCommQuotEquiv`
(`↥(flexTateNegOneLimitSub) ≃ₗ[k] (↥negOneLimitOverSubMod ⧸ augLimitSubModOver)`,
child `...-2-2`), turned into a `ModuleCat` iso via `.toModuleIso`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side presentation)
noncomputable def flexibilityLimitNegOneIsoQuot (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (hi : (-1 : ℤ) ≤ -1) :
    F.flexibilityLimit (-1) hi ≅
      ModuleCat.of k
        (↥(F.negOneLimitOverSubMod) ⧸ F.augLimitSubModOver) :=
  F.flexibilityLimitNegOneIsoModel hi
    ≪≫ (F.negOneLimitCommQuotEquiv hlc hcl).toModuleIso

end FlexibleFamily

end ClassFieldTheory
