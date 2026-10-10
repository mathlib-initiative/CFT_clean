/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap


/-!
# Part 9: the *weak image datum* for the `\UN`-column compact-limit-exactness engine

The `\UN`-column compact-limit-exactness engine
(`NegOneUNColumnLimitExact.universalNorms_ker_le_range_of_compact`) formalises the
surjectivity remark `cf:tate-les-lc-surj` for a left-exact level-compact substrate
`0 → A' →ⁱ A →ʲ A''`.  Its historical statement required level-compactness of
**all three** terms, in particular of the IMAGE term `A''` (`hlcA''`) together
with the continuity datum `hj : IsContinuousFixedMap hlcA hlcA'' j`.

For an abstract level-compact formation module the image-term level-compactness is
**refuted** (`(ℤ/2)^ℕ`, `d = 2`: the image layer is a countably infinite discrete
group, which carries no compact Hausdorff topology).  The engine, however, never
uses compactness of the `A''` layers: the fibre compactness comes entirely from
the compact *middle* norm kernel (`negOneKer_compactSpace hlcA`), and `hlcA''`
enters only to provide, per layer,

* a **Hausdorff** topology on `(A'')^V`, so that the target component `c_V` is a
  closed singleton (`exactNegOneFibreSet_isClosed`), and
* **continuity** of the layer coefficient map `fixedRepMap j : A^V → (A'')^V`,

exactly the T2 + continuity content of the blueprint's "with continuous maps"
clause — *without* any compactness of the `A''` layers.

This module isolates that content as the **weak image datum**
`WeakLevelT2ContMap hlcA j`, a faithful weakening of `IsLevelCompact A'' +
IsContinuousFixedMap hlcA hlcA'' j` (the forgetful constructor
`WeakLevelT2ContMap.of_isLevelCompact` produces one from the strong data).  It is
the input against which the `hlcA''`-free variants of the fibre system and the
engine are stated.

## Main definitions

* `ClassFieldTheory.WeakLevelT2ContMap hlcA j` — a per-layer Hausdorff topology
  on the `A''` layers together with continuity of `fixedRepMap j` into it, with
  **no** compactness requirement.
* `ClassFieldTheory.WeakLevelT2ContMap.of_isLevelCompact` — the forgetful
  constructor from `IsLevelCompact A''` and `IsContinuousFixedMap hlcA hlcA'' j`,
  witnessing that the weak datum is a genuine weakening.

Faithful to `blueprint.tex cf:tate-les-lc` (left-exact sequence of level-compact
modules *with continuous maps* — here only the T2/continuity half of the image
term is required).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Weak image datum** for a map `j : A ⟶ A''` out of a level-compact module
`A` (with `hlcA : IsLevelCompact A`).  It bundles, for every open normal `V`:

* `topology V` — a topology on the image layer `(A'')^V`;
* `t2Space V` — that topology is **Hausdorff**; and
* `continuous_fixedRepMap V` — the layer coefficient map
  `fixedRepMap j : A^V → (A'')^V` is continuous from the `hlcA` middle-layer
  topology into `topology V`.

Crucially there is **no** compactness requirement on the `A''` layers: this is
precisely the T2 + continuity content that the `\UN`-column limit-exactness engine
consumes from the blueprint's "with continuous maps" clause, and it is a faithful
weakening of full image-term level-compactness (see
`WeakLevelT2ContMap.of_isLevelCompact`).  It is exactly strong enough to keep the
fibre-system closedness/compactness argument and the kernel-object closedness
argument running while dropping the refuted `IsLevelCompact A''`. -/
-- blueprint.tex cf:tate-les-lc (image-term T2 + continuity, no compactness)
structure WeakLevelT2ContMap {A A'' : Rep.{u} k G} (hlcA : IsLevelCompact A)
    (j : A ⟶ A'') where
  /-- A topology on each image layer `(A'')^V`. -/
  topology : ∀ V : OpenNormalSubgroup G,
      TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup)
  /-- Each image layer `(A'')^V` is Hausdorff for `topology V` (so points, in
  particular the target components `c_V`, are closed). -/
  t2Space : ∀ V : OpenNormalSubgroup G, @T2Space _ (topology V)
  /-- The layer coefficient map `fixedRepMap j : A^V → (A'')^V` is continuous from
  the `hlcA` middle-layer topology into `topology V`. -/
  continuous_fixedRepMap : ∀ V : OpenNormalSubgroup G,
    @Continuous _ _ (hlcA.topology V.toOpenSubgroup) (topology V)
      (fixedRepMap A A'' j V.toSubgroup).hom.toLinearMap

/-- **The weak image datum is a genuine weakening of image-term
level-compactness.**  Full `IsLevelCompact A''` (with its per-layer compact
Hausdorff topology) together with the continuity datum
`hj : IsContinuousFixedMap hlcA hlcA'' j` yields a `WeakLevelT2ContMap hlcA j`:
take the `A''`-layer topology from `hlcA''.topology`, its Hausdorffness from
`hlcA''.t2Space`, and the continuity from `hj` — discarding the (refuted-for
abstract modules) compactness of the `A''` layers.

This is the forgetful constructor that lets the original `_of_compact` engine be
recovered as a thin wrapper over the `hlcA''`-free `_weakImage` engine. -/
-- blueprint.tex cf:tate-les-lc (forgetful: level-compact image ⟹ weak image datum)
def WeakLevelT2ContMap.of_isLevelCompact {A A'' : Rep.{u} k G} {hlcA : IsLevelCompact A}
    {hlcA'' : IsLevelCompact A''} {j : A ⟶ A''}
    (hj : IsContinuousFixedMap hlcA hlcA'' j) : WeakLevelT2ContMap hlcA j where
  topology V := hlcA''.topology V.toOpenSubgroup
  t2Space V := hlcA''.t2Space V.toOpenSubgroup
  continuous_fixedRepMap V := hj V

end ClassFieldTheory
