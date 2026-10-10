/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualInvariantsCompact


/-!
# Part 9: the `i ≤ -1` flexibility legs on the `\UN`-family source layer

Task `dual-abstract-htate-flexibility-reroute-2` (child 2 of 3 of
`dual-abstract-htate-flexibility-reroute`).

## What this module supplies

The torsion branch `(v')` of `dual:abstract` (blueprint.tex ~7087–7094) computes
the negative-degree source-layer Tate groups `Θⁱ(G, \Hom(M,C))` for `i ≤ -1` by
the **flexibility lemma** `cf:flexibility` (blueprint.tex ~7358),
`Θⁱ(G, A) = varprojlim_U Θⁱ(G/U, A(U))`, over the norm-compatible closed
submodules `A(U) = \UN_U(A) ⊆ A^U`.  This is **not** source-layer cohomological
triviality — the flexibility inverse limit is the actual mechanism (see the
verified refutation recorded on the parent re-route task, and the Hom-remark
blueprint.tex ~6070: for torsion `M`, `\UN_U \Hom(M,C) ≠ \Hom(M, \UN_U C)`, so
the norm-compatible-submodule route is mandatory).

The whole flexibility isomorphism for `i ≤ -1` is already proved in-tree for a
whole-group `FlexibleFamily` (`ClassFieldTheory.flexibility`, `TateLES.lean`,
combining the `i = -1` case `flexibilityComparison_isIso_negOne` and the `i ≤ -2`
case `flexibilityComparison_isIso_le_negTwo`).  This module **reuses** that
result on the faithful `\UN` family via the field-for-field conversion
`UNFlexibleFamily.toFlexibleFamily` — it does **not** re-derive the
inverse-limit isomorphisms — and packages it as the exact leg the
consumer-retirement child (`dual-abstract-htate-flexibility-reroute-3`) plugs in
for the `\Hom(M,C)` source layer.

## Main results

* `UNFlexibleFamily.flexibilityLimit_eq_toFlexibleFamily` — the `\UN`-family
  flexibility limit is (definitionally) the `toFlexibleFamily` one.
* `UNFlexibleFamily.flexibility` — for a `UNFlexibleFamily A`, a level-compact `A`,
  and `i ≤ -1`, the iso `Θⁱ(G, A) ≅ F.flexibilityLimit i hi`
  (`= varprojlim_U Θⁱ(G/U, A(U))`), routed through the whole-group
  `flexibility` on `F.toFlexibleFamily`.
* `unUnivNormFlexibility` — the specialization to the universal-norm family
  `A(U) = \UN_U(A) = layerUniversalNorms A U` (`unUnivNormFamily A`), i.e. the
  concrete `i ≤ -1` source-layer leg `Θⁱ(G, A) ≅ varprojlim_U Θⁱ(G/U, \UN_U(A))`
  used by the `dual:abstract` torsion branch on `A = \Hom(M,C)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

omit [TotallyDisconnectedSpace G] in
/-- The `\UN`-family flexibility limit `varprojlim_U Θⁱ(G/U, A(U))` coincides
(definitionally) with the whole-group `FlexibleFamily` limit obtained through
`toFlexibleFamily`: both `flexibilityDiagram`s have object `Θⁱ(G/U, A(U))` and
the same modified-deflation transition (`residualRep`, `transition` are defeq
under `toFlexibleFamily`). -/
-- blueprint.tex cf:flexibility (`\UN`-family limit = `FlexibleFamily` limit)
theorem flexibilityLimit_eq_toFlexibleFamily (i : ℤ) (hi : i ≤ -1) :
    F.flexibilityLimit i hi = F.toFlexibleFamily.flexibilityLimit i hi :=
  rfl

/-- **The flexibility lemma on the faithful `\UN` family** (`cf:flexibility`,
blueprint.tex ~7358): for a level-compact `G`-module `A`, a `UNFlexibleFamily A`
(closed `G`-submodules `A(U) ⊆ A^U` with the faithful field `\UN_U(A) ⊆ A(U)` and
`Norm_{U/V}(A(V)) ⊆ A(U)`), and for `i ≤ -1`, the profinite Tate cohomology
`Θⁱ(G, A)` is isomorphic to the flexibility limit `varprojlim_U Θⁱ(G/U, A(U))`.

This is the `i ≤ -1` source-layer leg of the `dual:abstract` torsion branch.  It
is a thin reuse of the whole-group flexibility isomorphism
`ClassFieldTheory.flexibility` applied to `F.toFlexibleFamily`; the
inverse-limit isomorphisms themselves are not re-derived here. -/
-- blueprint.tex cf:flexibility (Flexibility, faithful `\UN` family, i ≤ -1)
noncomputable def flexibility (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) :
    tateProfinite A i ≅ F.flexibilityLimit i hi :=
  ClassFieldTheory.flexibility hlc F.toFlexibleFamily hcl hi

end UNFlexibleFamily

/-- **The `i ≤ -1` universal-norm source-layer leg** (`cf:flexibility` /
`cf:universal-norms-limit`, blueprint.tex ~7250–7300, ~7358; `dual:abstract`
torsion branch `(v')`, ~7087–7094): for a level-compact `G`-module `A` and
`i ≤ -1`,
  `Θⁱ(G, A) ≅ varprojlim_U Θⁱ(G/U, \UN_U(A))`,
where `\UN_U(A) = layerUniversalNorms A U` is the per-layer universal-norm
submodule carried by `unUnivNormFamily A`.

Applied at `A = \Hom(M,C)` this is exactly the negative-degree source-layer
computation the `dual:abstract` reciprocity assembly needs — with **no**
`Layer*CohomologicallyTrivial` / `TateTrivial` source-layer hypothesis.  The
required closedness of each `\UN_U(A) ⊆ A^U` is carried as the honest blueprint
premise `hcl` (as in `cf:flexibility`); it is supplied at the assembly site.

The consumer-retirement child (`dual-abstract-htate-flexibility-reroute-3`) plugs
this in for the negative degrees. -/
-- blueprint.tex cf:flexibility / cf:universal-norms-limit (UN source-layer leg, i ≤ -1)
noncomputable def unUnivNormFlexibility (A : Rep k G) (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup)
        (SetLike.coe (layerUniversalNorms A V)))
    {i : ℤ} (hi : i ≤ -1) :
    tateProfinite A i ≅ (unUnivNormFamily A).flexibilityLimit i hi :=
  (unUnivNormFamily A).flexibility hlc hcl hi

end ClassFieldTheory
