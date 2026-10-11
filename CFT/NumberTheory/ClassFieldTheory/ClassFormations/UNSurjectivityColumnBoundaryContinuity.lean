/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaLayerContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualTermCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnTermContinuitySurj


/-!
# Per-layer continuity of the `\UN`-column boundary leg `unSurjColumnδ`

Final assembly of the faithful (`\UN`-based) half of `cf:tate-les-lc`(i)
(blueprint.tex ~7250–7356; snake step ~7436–7438).  It applies the section-free
snake-descent engine `scLayer_continuous_tateδ`
(`CFT/ClassFormations/TateDeltaLayerContinuity.lean`) to the faithful surjectivity
column `unSurjColumn A A'' j U` and proves that the finite-layer boundary leg

  `unSurjColumnδ A A'' j U h i`
  (`= TateCohomology.tateδ (unSurjColumn_shortExact A A'' j U h) i`,
  `CFT/ClassFormations/UNSurjectivityColumnBoundary.lean`)

is `Continuous` from the compact layer topology on the **source** term
`(unSurjColumn A A'' j U).X₃ = unLayerRep A'' U` at degree `i`
(`unLayerLayerTopology`, `CFT/ClassFormations/UNCarrierHomologyCompact.lean`) to
the compact layer topology on the **target** term
`(unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U` at degree `i+1`
(the abstract layer topology transported across the homology equiv from
`unResidualTermTopology`, `CFT/ClassFormations/UNResidualTermCompact.lean`).

## Engine inputs

The engine `scLayer_continuous_tateδ` consumes compact-Hausdorff term topologies
plus term-level continuity/surjectivity/injectivity data.  Here they are supplied
from the existing packages:

* source `X₃` term `unLayerRep A'' U`: `layerUniversalNormsTermTopology hlcA''`
  with `_t2Space` (`hX3T2`), `unLayerCyclesTopology_compactSpace` (`hZ3compact`),
  and the source **layer** Hausdorffness `unLayerLayerTopology_t2Space` (`hsrcT2`);
* middle `X₂` term `unLayerRep A U`: `layerUniversalNormsTermTopology hlcA` with
  `_compactSpace` (`hX2compact`), `_t2Space` at `i+1` (`hX2'T2`), and the Tate
  differential continuity `layerUniversalNormsTermTopology_continuous_d` (`hd_cont`);
* middle→right map: `unSurjColumn_continuous_g_term` (`hg_cont`) and
  `unSurjColumn_surjective_g_term` (`hg_surj`), from
  `CFT/ClassFormations/UNSurjectivityColumnTermContinuitySurj.lean`;
* target `X₁` term `unResidualRep A A'' j U`: `unResidualTermTopology` with
  `_compactSpace` (`hX1compact`) and the residual→`\UN` inclusion continuity
  `unResidualIncl_continuous` (`hf_cont`), from
  `CFT/ClassFormations/UNResidualTermCompact.lean`; injectivity of the degree-`(i+1)`
  left→middle term map (`hf_inj`) is degreewise short exactness of the Tate-complex
  SES.

The engine's abstract `scLayerTopology` output on the **source** is definitionally
the concrete `unLayerLayerTopology` (both are the induced topology across the same
`ShortComplex.moduleCatHomologyIso` add-equiv of the same short complex
`(tateComplex (unLayerRep A'' U)).sc i`), so the source topology is stated directly
as `unLayerLayerTopology`.  The **target** is the engine's own
`scLayerTopology (…X₁….sc (i+1)) (unResidualTermTopology …)`, i.e. the canonical
induced-across-homology-equiv compact layer topology on the residual `X₁` term.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A A'' : Rep k G}

/-- **Per-layer continuity of the faithful `\UN`-column boundary leg
`unSurjColumnδ`** (blueprint.tex `cf:tate-les-lc`(i), ~7250–7356; snake step
~7436–7438).

For level-compact `A`, `A''` with a continuous fixed-map datum
`hj : IsContinuousFixedMap hlcA hlcA'' j` and `\UN`-surjectivity
`h : UNNormImageSurjAt A A'' j U`, the finite-layer boundary leg
`unSurjColumnδ A A'' j U h i = tateδ (unSurjColumn_shortExact A A'' j U h) i` is
continuous from the compact layer topology `unLayerLayerTopology hlcA'' U i` on the
source term `unLayerRep A'' U` (degree `i`) to the compact layer topology
`scLayerTopology (…X₁….sc (i+1)) (unResidualTermTopology hlcA j U (i+1))` on the
target residual term `unResidualRep A A'' j U` (degree `i+1`).

The proof is a single application of `scLayer_continuous_tateδ`; every hypothesis
is discharged from the existing source/middle term packages plus the residual
term topology (`class-formations-6-5-5-5-3-4-3-1-2-1-1`) and the `\UN`-column term
continuity/surjectivity data (`class-formations-6-5-5-5-3-4-3-1-2-1-2`). -/
-- blueprint.tex cf:tate-les-lc(i) (continuity of the `\UN`-column δ leg at layer `U`)
theorem unSurjColumnδ_continuous
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (i : ℤ) :
    @Continuous _ _
      (unLayerLayerTopology hlcA'' U i)
      (scLayerTopology
        (((tateComplexFunctor k (G ⧸ U.toSubgroup)).obj (unSurjColumn A A'' j U).X₁).sc (i + 1))
        (unResidualTermTopology hlcA j U (i + 1)))
      ⇑(unSurjColumnδ A A'' j U h i).hom := by
  -- Degreewise short exactness of the Tate-complex SES gives `hf_inj`.
  have hM : ((unSurjColumn A A'' j U).map
      (tateComplexFunctor k (G ⧸ U.toSubgroup))).ShortExact :=
    TateCohomology.map_tateComplexFunctor_shortExact (unSurjColumn_shortExact A A'' j U h)
  have hf_inj : Function.Injective
      ⇑(((unSurjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)).hom :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hM
      (i + 1)).moduleCat_injective_f
  -- `hf_cont`: the residual → `\UN` term inclusion at degree `i+1`.
  have hf_cont : @Continuous _ _
      (unResidualTermTopology hlcA j U (i + 1))
      (layerUniversalNormsTermTopology hlcA U (i + 1))
      ⇑(((unSurjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)).hom := by
    have hmap : ((unSurjColumn A A'' j U).map
          (tateComplexFunctor k (G ⧸ U.toSubgroup))).f.f (i + 1)
        = (tateComplex.map (unSurjColumn A A'' j U).f).f (i + 1) := by
      rw [ShortComplex.map_f]; rfl
    rw [hmap]
    exact unResidualIncl_continuous hlcA j U (i + 1)
  -- Apply the section-free snake-descent engine.
  exact scLayer_continuous_tateδ (unSurjColumn_shortExact A A'' j U h) i
    (layerUniversalNormsTermTopology hlcA'' U i)
    (layerUniversalNormsTermTopology hlcA U i)
    (layerUniversalNormsTermTopology hlcA U (i + 1))
    (unResidualTermTopology hlcA j U (i + 1))
    (unLayerLayerTopology_t2Space hlcA'' U i)
    (layerUniversalNormsTermTopology_t2Space hlcA'' U i)
    (unLayerCyclesTopology_compactSpace hlcA'' U i)
    (layerUniversalNormsTermTopology_compactSpace hlcA U i)
    (layerUniversalNormsTermTopology_t2Space hlcA U (i + 1))
    (unResidualTermTopology_compactSpace hlcA hlcA'' j U hj (i + 1))
    (unSurjColumn_continuous_g_term U hlcA hlcA'' hj i)
    (unSurjColumn_surjective_g_term U h i)
    (layerUniversalNormsTermTopology_continuous_d hlcA U i (i + 1))
    hf_cont hf_inj

end ClassFieldTheory
