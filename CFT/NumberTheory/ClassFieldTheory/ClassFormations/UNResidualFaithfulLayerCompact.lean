/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamily

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualInvariantsCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap


/-!
# Part 9: compact-Hausdorff Tate term + layer topology on the faithful residual
`unResidualRepFaithful` at general Tate degree

This module builds, at a **general Tate degree**, the compact-Hausdorff Tate
*term* topology and the residual-flexibility Tate *layer* topology on the faithful
residual leg
`unResidualRepFaithful A' A A'' i j U = A'(U) ⊆ (A')^U`
(`CFT/ClassFormations/UNSurjectivityColumnLayerIso.lean`), the target-side
analogue of the source residual `unResidualRep A A'' j U = A'(U) ⊆ \UN_U(A)`
(`UNResidualTermCompact.lean` + task `class-formations-…-2-1-1-1`).

## Reuse

Unlike the source residual, the faithful residual sits inside the fixed points
`(A')^U` of `A'`, so its topology is built from the **`A'`-level** compactness
`IsLevelCompact A'` — not from the universal norms of `A`.  Concretely, the
faithful residual family
`unResidualFamily A' A A'' i j hij : UNFlexibleFamily A'`
(`UNFlexibleFamily.lean`) has `residualRep U` *definitionally equal* to
`unResidualRepFaithful A' A A'' i j U` (`unResidualFamily_residualRep`), and its
`toFlexibleFamily` (`UNResidualInvariantsCompact.lean`) is a genuine
`FlexibleFamily A'` whose `residualRep`/differential/term/layer objects are all
definitionally the `FlexibleFamily` ones.  We therefore reuse the entire
general-degree compact-Hausdorff **term + layer** API of
`FlexibilityLayerCompact.lean` (`flexCoeffTopology`, `flexTermTopology`,
`flexTermTopology_continuous_d`, `flexLayerTopology` with its compact/T2 facts)
rather than re-deriving it — the exact `\UN`-degree-`0` reuse pattern of
`UNResidualInvariantsCompact.lean`, promoted to general Tate degree.

## Faithfulness note (closedness)

Compactness of the faithful residual coefficient module `A'(U)` genuinely needs
topological closedness of `A'(U) = unResidualSub A' A A'' i j U ⊆ (A')^U`.  This
is `LevelCompactMap.isClosed_unResidualSub`, which threads the blueprint's "with
continuous maps" data `hi : IsContinuousFixedMap hA' hA i`,
`hj : IsContinuousFixedMap hA hA'' j` (`A'(U) = ker(N_U(j)) ∘ i` is the comap of
the closed residual fixed submodule under the *continuous* layer coefficient map
`fixedRepMap i`).  This is a faithful blueprint premise, not a strengthening of
any conclusion.

## `scLayerTopology`-shape

`flexLayerTopology hlc F U i` is *definitionally* `scLayerTopology`
(`WholeLayerCompact.lean`) of the degree-`i` short complex
`(tateComplex (F.residualRep U)).sc i` with term topology `flexTermTopology`:
`flexLayerHomologyEquiv = scHomologyEquiv`, `flexQuotTopology = scQuotTopology`,
`flexCyclesTopology = scCyclesTopology`, `flexLayerBoundaries = scBoundaries`.
Hence `unResidualFaithfulLayerTopology` below has exactly the `scLayerTopology`
shape consumed by `scLayer_continuous_homologyMap` in the layer-iso continuity
task `class-formations-…-3-1`.

## Main definitions and results

* `unResidualFaithful_isClosed_sub` — `A'(U)` is closed in the `A'`-level
  topology, at every level (the `hcl` datum for the reused `FlexibleFamily` API).
* `unResidualFaithfulCoeffTopology hA' hij U` — the coefficient topology on
  `A'(U)`, with `_t2Space`, `_isTopologicalAddGroup`, `_compactSpace`.
* `unResidualFaithfulTermTopology hA' hij U n` — the general-degree Tate *term*
  topology, with `_compactSpace`, `_t2Space`, `_isTopologicalAddGroup`.
* `unResidualFaithfulTermTopology_continuous_d hA' hij U a b` — Tate differential
  continuity in all three degree regimes.
* `unResidualFaithfulLayerTopology hA' hij U n` — the residual-flexibility Tate
  *layer* topology on `tateCohomology (unResidualRepFaithful …) n`, with
  `_compactSpace` and `_t2Space`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **`A'(V)` is closed** in the `A'`-level topology, at every level `V`.  This is
the `hcl` closedness datum required by the reused `FlexibleFamily` compact API; it
is `isClosed_unResidualSub`, which threads the "with continuous maps" data
`hi`, `hj`.  Faithfulness note above. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(V) ⊆ (A')^V` closed submodule)
theorem unResidualFaithful_isClosed_sub {A' A A'' : Rep k G} (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'') {i : A' ⟶ A} {j : A ⟶ A''}
    (hij : i ≫ j = 0) (hi : IsContinuousFixedMap hA' hA i)
    (hj : IsContinuousFixedMap hA hA'' j) :
    ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA'.topology V.toOpenSubgroup)
        (SetLike.coe ((unResidualFamily A' A A'' i j hij).toFlexibleFamily.sub V)) :=
  fun V => isClosed_unResidualSub hA' hA hA'' hi hj V

/-! ## The faithful residual coefficient topology `A'(U) ⊆ (A')^U` -/

/-- **Coefficient topology on the faithful residual** `A'(U) ⊆ (A')^U`, induced
from the compact-Hausdorff `A'`-level topology `hA'.topology U`.  Reuses
`flexCoeffTopology` through `(unResidualFamily …).toFlexibleFamily`;
`\UN`-degree-`0` analogue is `unFlexResidualInvariantsTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual coefficient topology)
@[reducible] noncomputable def unResidualFaithfulCoeffTopology {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(unResidualRepFaithful A' A A'' i j U) :=
  flexCoeffTopology hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U

/-- **`A'(U)` is Hausdorff** for `unResidualFaithfulCoeffTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual coefficient Hausdorff)
theorem unResidualFaithfulCoeffTopology_t2Space {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (U : OpenNormalSubgroup G) :
    @T2Space _ (unResidualFaithfulCoeffTopology hA' hij U) :=
  flexCoeffTopology_t2Space hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U

/-- **`A'(U)` is a topological additive group** for
`unResidualFaithfulCoeffTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual coefficient topological add group)
theorem unResidualFaithfulCoeffTopology_isTopologicalAddGroup {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (unResidualFaithfulCoeffTopology hA' hij U) _ :=
  flexCoeffTopology_isTopologicalAddGroup hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U

/-- **`A'(U)` is compact** for `unResidualFaithfulCoeffTopology` (threading `hi`,
`hj`): a closed (`unResidualFaithful_isClosed_sub`) subset of the compact `(A')^U`.
-/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual coefficient compact)
theorem unResidualFaithfulCoeffTopology_compactSpace {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (unResidualFaithfulCoeffTopology hA' hij U) :=
  flexCoeffTopology_compactSpace hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj) U

/-! ## The faithful residual Tate *term* topology at general degree -/

variable {A' A A'' : Rep k G} in
/-- **Compact-Hausdorff Tate *term* topology on the faithful residual** `A'(U)` at
a general Tate degree `n`, the `tateTermTopo` product/`Finsupp` recipe anchored on
`unResidualFaithfulCoeffTopology`.  Reuses `flexTermTopology`; general-degree
target-side analogue of `unResidualTermTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual Tate term topology, general degree)
@[reducible] noncomputable def unResidualFaithfulTermTopology (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    TopologicalSpace ((tateComplex (unResidualRepFaithful A' A A'' i j U)).X n) :=
  flexTermTopology hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n

/-- **Each faithful residual Tate term is compact** for
`unResidualFaithfulTermTopology` (threading `hi`, `hj`). -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual Tate term compact)
theorem unResidualFaithfulTermTopology_compactSpace {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @CompactSpace _ (unResidualFaithfulTermTopology hA' hij U n) :=
  flexTermTopology_compactSpace hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj) n

variable {A' A A'' : Rep k G} in
/-- **Each faithful residual Tate term is Hausdorff** for
`unResidualFaithfulTermTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual Tate term Hausdorff)
theorem unResidualFaithfulTermTopology_t2Space (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @T2Space _ (unResidualFaithfulTermTopology hA' hij U n) :=
  flexTermTopology_t2Space hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n

variable {A' A A'' : Rep k G} in
/-- **Each faithful residual Tate term is a topological additive group** for
`unResidualFaithfulTermTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual Tate term topological add group)
theorem unResidualFaithfulTermTopology_isTopologicalAddGroup (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @IsTopologicalAddGroup _ (unResidualFaithfulTermTopology hA' hij U n) _ :=
  flexTermTopology_isTopologicalAddGroup hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n

variable {A' A A'' : Rep k G} in
/-- **Tate differential continuity** for `unResidualFaithfulTermTopology` in all
three degree regimes (cochain `d n (n+1)`, chain `d (-(m+2)) (-(m+1))`, seam
`d (-1) 0`), uniformly in `a b : ℤ`.  Reuses `flexTermTopology_continuous_d`.
Target-side analogue of the source `unResidualTermTopology_continuous_d`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual Tate differentials continuous)
theorem unResidualFaithfulTermTopology_continuous_d (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (a b : ℤ) :
    @Continuous _ _ (unResidualFaithfulTermTopology hA' hij U a)
      (unResidualFaithfulTermTopology hA' hij U b)
      ⇑((tateComplex (unResidualRepFaithful A' A A'' i j U)).d a b).hom :=
  flexTermTopology_continuous_d hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U a b

/-! ## The faithful residual-flexibility Tate *layer* topology -/

variable {A' A A'' : Rep k G} in
/-- **Residual-flexibility Tate *layer* topology** on the faithful residual layer
`tateCohomology (unResidualRepFaithful A' A A'' i j U) n`
(`= (tateCohomologyFunctor n).obj (unResidualRepFaithful …)`), transported from
`unResidualFaithfulTermTopology` through the concrete homology model.  Reuses
`flexLayerTopology`, which is *definitionally* the generic
`scLayerTopology (((tateComplexFunctor k (G ⧸ U)).obj (unResidualRepFaithful …)).sc n)
(unResidualFaithfulTermTopology … n)` (see the `scLayerTopology`-shape note above),
so it plugs directly into `scLayer_continuous_homologyMap`. -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual-flexibility layer topology)
@[reducible] noncomputable def unResidualFaithfulLayerTopology (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    TopologicalSpace ((tateCohomologyFunctor n).obj (unResidualRepFaithful A' A A'' i j U)) :=
  flexLayerTopology hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n

/-- **The faithful residual-flexibility Tate layer is compact** for
`unResidualFaithfulLayerTopology` (threading `hi`, `hj`). -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual-flexibility layer compact)
theorem unResidualFaithfulLayerTopology_compactSpace {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @CompactSpace _ (unResidualFaithfulLayerTopology hA' hij U n) :=
  flexLayerTopology_compactSpace hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj)

/-- **The faithful residual-flexibility Tate layer is Hausdorff** for
`unResidualFaithfulLayerTopology` (threading `hi`, `hj`). -/
-- blueprint.tex cf:tate-les-lc(i) (faithful residual-flexibility layer Hausdorff)
theorem unResidualFaithfulLayerTopology_t2Space {A' A A'' : Rep k G}
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @T2Space _ (unResidualFaithfulLayerTopology hA' hij U n) :=
  flexLayerTopology_t2Space hA' (unResidualFamily A' A A'' i j hij).toFlexibleFamily U n
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj)

end ClassFieldTheory
