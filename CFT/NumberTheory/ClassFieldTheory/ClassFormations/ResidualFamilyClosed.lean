/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamily


/-!
# Part 9: closedness certificates for the residual flexible families

This module packages the topological crux `isClosed_unResidualSub`
(`LevelCompactMap.lean`) as the *leaf closedness certificate* — in the
`(family).sub U`-form — for the two residual flexible families defined in
`UNFlexibleFamily.lean`:

* `unResidualFamily A' A A'' i j hij : UNFlexibleFamily A'`, and
* `flexibleFamilyResidual A' A A'' i j hij hexact hmono : FlexibleFamily A'`.

Both carry `sub U = unResidualSub A' A A'' i j U`, so their layers `A'(U)` are
closed in the `A'`-level topology **exactly** when the blueprint's "with
continuous maps" data — the continuity witnesses `hi : IsContinuousFixedMap hA' hA i`
and `hj : IsContinuousFixedMap hA hA'' j` — are available (and, as documented in
`LevelCompactMap.lean`, *not* for an arbitrary level-compact topology on `A'`).

These certificates are the objects the redesign of the `UNFlexibleFamily` /
`FlexibleFamily` `sub_isClosed` obligation threads to the negative-degree and
degree-`0` flexibility consumers in place of the (unsatisfiable) universal
`∀ hlc` field.  They compile independently of that refactor because both families'
`sub`-fields are definitionally `unResidualSub`.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Closedness certificate for `unResidualFamily`, in `.sub` form.**  The layer
`A'(U) = (unResidualFamily A' A A'' i j hij).sub U = unResidualSub A' A A'' i j U`
is closed in the `A'`-level topology, given the "continuous maps" data `hi`, `hj`.
This is the leaf datum the `sub_isClosed`-field redesign supplies for the residual
family in place of the (unsatisfiable) universal `∀ hlc` field. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` closed submodule, with continuous maps)
theorem unResidualFamily_isClosed {A' A A'' : Rep k G} {i : A' ⟶ A} {j : A ⟶ A''}
    (hij : i ≫ j = 0) (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hA'' : IsLevelCompact A'') (hi : IsContinuousFixedMap hA' hA i)
    (hj : IsContinuousFixedMap hA hA'' j) (U : OpenNormalSubgroup G) :
    @IsClosed _ (hA'.topology U.toOpenSubgroup)
      (SetLike.coe ((unResidualFamily A' A A'' i j hij).sub U)) :=
  isClosed_unResidualSub hA' hA hA'' hi hj U

omit [TotallyDisconnectedSpace G] in
/-- **Closedness certificate for `flexibleFamilyResidual`, in `.sub` form.**  The
layer `A'(U) = (flexibleFamilyResidual …).sub U = unResidualSub A' A A'' i j U` is
closed in the `A'`-level topology, given the "continuous maps" data `hi`, `hj`.
Since `flexibleFamilyResidual`'s `sub` is definitionally that of
`unResidualFamily`, this is the same certificate as `unResidualFamily_isClosed`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` closed submodule, with continuous maps)
theorem flexibleFamilyResidual_isClosed {A' A A'' : Rep k G} {i : A' ⟶ A}
    {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hA'.topology U.toOpenSubgroup)
      (SetLike.coe ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).sub U)) :=
  isClosed_unResidualSub hA' hA hA'' hi hj U

end ClassFieldTheory
