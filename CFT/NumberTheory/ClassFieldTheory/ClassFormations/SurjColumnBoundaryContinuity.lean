/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualTrivialTermCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateSgTermContinuitySurj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaLayerContinuity


/-!
# Per-layer continuity of the `normImage`-column boundary leg `surjColumnδ`

Final assembly of the whole-group (`normImage`-based) half of `cf:tate-les-lc`(i)
(blueprint.tex ~7250–7356; snake step ~7436–7438).  It applies the section-free
snake-descent engine `scLayer_continuous_tateδ`
(`CFT/ClassFormations/TateDeltaLayerContinuity.lean`) to the finite-layer
surjectivity column `surjColumn A A'' j U`
(`CFT/ClassFormations/SurjectivityColumn.lean`) and proves that the finite-layer
boundary leg

  `surjColumnδ A A'' j U h i`
  (`= TateCohomology.tateδ (surjColumn_shortExact A A'' j U h) i`,
  `CFT/ClassFormations/SurjectivityColumn.lean`)

is `Continuous` from the compact Tate layer topology on the **source** term
`(surjColumn A A'' j U).X₃ = Rep.trivial k (G ⧸ U) (normImage A'' U)` at degree `i`
to the compact Tate layer topology on the **target** term
`(surjColumn A A'' j U).X₁ = Rep.trivial k (G ⧸ U) (residualA' A A'' j U)` at degree
`i+1`.

## Engine inputs

The engine `scLayer_continuous_tateδ` consumes compact-Hausdorff term topologies
plus term-level continuity/surjectivity/injectivity data.  They are supplied from
the two prerequisite term packages:

* source `X₃` (`= Rep.trivial k (G ⧸ U) (normImage A'' U)`) and middle `X₂`
  (`= Rep.trivial k (G ⧸ U) (normImage A U)`) term topologies:
  `normImageTrivialTermTopology`
  (`CFT/ClassFormations/NormImageTrivialTermCompact.lean`,
  `class-formations-6-5-5-5-3-4-3-1-2-2-1`) with `_t2Space`, `_compactSpace`,
  `_isTopologicalAddGroup`, `_continuous_d`, and `_cycles_compactSpace`
  (`hZ3compact`); the source-layer Hausdorffness (`hsrcT2`) is built here via the
  generic `scLayerTopology_t2Space`;
* middle→right map: `surjColumn_g_continuous_tate` (`hg_cont`) and
  surjectivity `surjective_map_tateComplexFunctor_g` (`hg_surj`);
* target `X₁` (`= Rep.trivial k (G ⧸ U) (residualA' A A'' j U)`) term topology:
  `residualA'TrivialTermTopology`
  (`CFT/ClassFormations/ResidualTrivialTermCompact.lean`,
  `class-formations-6-5-5-5-3-4-3-1-2-2-2`) with `_compactSpace`, plus the
  left→middle inclusion continuity `surjColumn_f_continuous_tate` (`hf_cont`);
  injectivity of the degree-`(i+1)` left→middle term map (`hf_inj`) is degreewise
  short exactness of the Tate-complex SES.

The final statement is over the engine's own `scLayerTopology` outputs on the
source `X₃` short complex (degree `i`) and target `X₁` short complex (degree
`i+1`), which is exactly the pair of compact layer topologies a `Continuous`
hypothesis on `surjColumnδ` requires in the `δⁱ`-assembly consumer.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A A'' : Rep k G}

omit [TotallyDisconnectedSpace G] in
/-- **Hausdorffness of the source Tate layer** of the `normImage`-column: the layer topology
`scLayerTopology` on the degree-`i` short complex of `tateComplex (Rep.trivial k (G ⧸ U)
(normImage A'' U))`, built from the term topology `normImageTrivialTermTopology hlc U i`, is
Hausdorff (`scLayerTopology_t2Space`, from compactness of the incoming term and Hausdorffness of
the middle one). Stated over the concrete `tateComplex (Rep.trivial …)` form, which keeps the
short-complex projections cheap (see `surjColumnδ_continuous`). -/
-- blueprint.tex cf:tate-les-lc(i) (source-layer Hausdorffness for the δ leg)
theorem normImageTrivial_scLayerTopology_t2Space (hlc : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) (i : ℤ) :
    @T2Space _
      (scLayerTopology
        ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U))).sc i)
        (normImageTrivialTermTopology hlc U i)) := by
  let tX₁ : TopologicalSpace
      ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U))).sc i).X₁ :=
    normImageTrivialTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace
      ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U))).sc i).X₂ :=
    normImageTrivialTermTopology hlc U i
  have : @CompactSpace _ tX₁ :=
    normImageTrivialTermTopology_compactSpace hlc U ((ComplexShape.up ℤ).prev i)
  have : @T2Space _ tX₂ := normImageTrivialTermTopology_t2Space hlc U i
  have : @IsTopologicalAddGroup _ tX₂ _ :=
    normImageTrivialTermTopology_isTopologicalAddGroup hlc U i
  have hf : @Continuous _ _ tX₁ tX₂
      ⇑((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U))).sc i).f.hom :=
    normImageTrivialTermTopology_continuous_d hlc U ((ComplexShape.up ℤ).prev i) i
  exact scLayerTopology_t2Space
    ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U))).sc i) hf

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer continuity of the `normImage`-column boundary leg `surjColumnδ`**
(blueprint.tex `cf:tate-les-lc`(i), ~7250–7356; snake step ~7436–7438).

For level-compact `A`, `A''` with a continuous fixed-map datum
`hj : IsContinuousFixedMap hlcA hlcA'' j` and norm-image surjectivity
`h : NormImageSurjAt A A'' j U`, the finite-layer boundary leg
`surjColumnδ A A'' j U h i = tateδ (surjColumn_shortExact A A'' j U h) i` is
continuous from the compact Tate layer topology on the source term
`(surjColumn A A'' j U).X₃ = Rep.trivial k (G ⧸ U) (normImage A'' U)` (degree `i`,
with `normImageTrivialTermTopology hlcA'' U i` term factor) to the compact Tate
layer topology on the target residual term
`(surjColumn A A'' j U).X₁ = Rep.trivial k (G ⧸ U) (residualA' A A'' j U)`
(degree `i+1`, with `residualA'TrivialTermTopology hlcA A'' j U (i+1)` term factor).

The proof is a single application of `scLayer_continuous_tateδ`; every hypothesis
is discharged from the source/middle term package
(`class-formations-6-5-5-5-3-4-3-1-2-2-1`) and the residual term package
(`class-formations-6-5-5-5-3-4-3-1-2-2-2`).

The source-layer Hausdorffness `hsrcT2` is deliberately stated over the concrete
`tateComplex (Rep.trivial …)` short complex rather than the engine's
`(tateComplexFunctor …).obj (surjColumn …).X₃` form: the two are definitionally
equal (through `Rep.trivialFunctor`'s `mapShortComplex`), but the concrete form
keeps the internal short-complex projections cheap `rfl`, so the declaration
elaborates well within the default heartbeat budget. -/
-- blueprint.tex cf:tate-les-lc(i) (continuity of the normImage-column δ leg at layer `U`)
-- Proof length (~55 lines). Necessary: it is one application of the 15-hypothesis engine
-- `scLayer_continuous_tateδ`, and the lines discharge its hypotheses (`hf_inj`, `hf_cont`,
-- `hg_cont`, `hg_surj`, `hsrcT2`). General lemma: the only self-contained block, the source-layer
-- Hausdorffness, is extracted as `normImageTrivial_scLayerTopology_t2Space`; `hf_cont`/`hg_cont`
-- are three-line transports of landed term lemmas. Strategy: direct, not circular.
theorem surjColumnδ_continuous
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) (h : NormImageSurjAt A A'' j U) (i : ℤ) :
    @Continuous _ _
      (scLayerTopology
        (((tateComplexFunctor k (G ⧸ U.toSubgroup)).obj (surjColumn A A'' j U).X₃).sc i)
        (normImageTrivialTermTopology hlcA'' U i))
      (scLayerTopology
        (((tateComplexFunctor k (G ⧸ U.toSubgroup)).obj (surjColumn A A'' j U).X₁).sc (i + 1))
        (residualA'TrivialTermTopology hlcA A'' j U (i + 1)))
      ⇑(surjColumnδ A A'' j U h i).hom := by
  -- Degreewise short exactness of the Tate-complex SES gives `hf_inj`.
  have hM : ((surjColumn A A'' j U).map
      (tateComplexFunctor k (G ⧸ U.toSubgroup))).ShortExact :=
    TateCohomology.map_tateComplexFunctor_shortExact (surjColumn_shortExact A A'' j U h)
  have hf_inj : Function.Injective
      ⇑(((surjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)).hom :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hM
      (i + 1)).moduleCat_injective_f
  -- `hf_cont`: the residual → `normImage A U` term inclusion at degree `i+1`.
  have hf_cont : @Continuous _ _
      (residualA'TrivialTermTopology hlcA A'' j U (i + 1))
      (normImageTrivialTermTopology hlcA U (i + 1))
      ⇑(((surjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)).hom := by
    have hmap : ((surjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)
        = (tateComplex.map (surjColumn A A'' j U).f).f (i + 1) := by
      rw [ShortComplex.map_f]; rfl
    rw [hmap]
    exact surjColumn_f_continuous_tate U hlcA j (i + 1)
  -- `hg_cont`: the middle → right `normImageMap` image term map at degree `i`.
  have hg_cont : @Continuous _ _
      (normImageTrivialTermTopology hlcA U i)
      (normImageTrivialTermTopology hlcA'' U i)
      ⇑(((surjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).g.f i).hom := by
    have hmap : ((surjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).g.f i
        = (tateComplex.map (surjColumn A A'' j U).g).f i := by
      rw [ShortComplex.map_g]; rfl
    rw [hmap]
    exact surjColumn_g_continuous_tate U hlcA hlcA'' j hj i
  -- `hg_surj`: surjectivity of the degree-`i` middle → right term map (epi from SES).
  have hg_surj := surjective_map_tateComplexFunctor_g (G := G ⧸ U.toSubgroup)
    (surjColumn_shortExact A A'' j U h) i
  -- `hsrcT2`: the source Tate layer on `X3` is Hausdorff, stated over the concrete
  -- `tateComplex (Rep.trivial ..)` form (defeq to the engine's `(tateComplexFunctor ..).obj
  -- (surjColumn ..).X3`, with cheap `rfl` sc projections).
  have hsrcT2 := normImageTrivial_scLayerTopology_t2Space hlcA'' U i
  -- Apply the section-free snake-descent engine.
  exact scLayer_continuous_tateδ (surjColumn_shortExact A A'' j U h) i
    (normImageTrivialTermTopology hlcA'' U i)
    (normImageTrivialTermTopology hlcA U i)
    (normImageTrivialTermTopology hlcA U (i + 1))
    (residualA'TrivialTermTopology hlcA A'' j U (i + 1))
    hsrcT2
    (normImageTrivialTermTopology_t2Space hlcA'' U i)
    (normImageTrivialTermTopology_cycles_compactSpace hlcA'' U i)
    (normImageTrivialTermTopology_compactSpace hlcA U i)
    (normImageTrivialTermTopology_t2Space hlcA U (i + 1))
    (residualA'TrivialTermTopology_compactSpace U hlcA hlcA'' j hj (i + 1))
    hg_cont hg_surj
    (normImageTrivialTermTopology_continuous_d hlcA U i (i + 1))
    hf_cont hf_inj

end ClassFieldTheory
