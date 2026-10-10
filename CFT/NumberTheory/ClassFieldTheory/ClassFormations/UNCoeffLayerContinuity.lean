/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnTermContinuitySurj


/-!
# Layer-level continuity of the `\UN` coefficient map `N_U(j)`

This module provides the **per-layer (Tate-cohomology-level) continuity** of the
`\UN` coefficient map `N_U(j) = unNormImageRepHom A A'' j U`, the cross-object
coefficient-map analogue of `unLayer_continuous_inclusionLayerMap`
(`CFT/ClassFormations/UNCarrierHomologyCompact.lean`): the functorial image
`(tateCohomologyFunctor i).map (unNormImageRepHom A A'' j U)` is continuous, for
the compact-Hausdorff UN Tate-layer topologies `unLayerLayerTopology` on both
level-compact source `A` and target `A''`, at every Tate degree `i`.

The proof reuses the degree-uniform continuity engine
`scLayer_continuous_homologyMap` (`CFT/ClassFormations/WholeLayerCompact.lean`):
the functorial Tate-layer map is the `ShortComplex.homologyMap` of the degree-`i`
short-complex morphism of the Tate chain map `tateComplex.map (unNormImageRepHom
A A'' j U)`, both UN Tate-layer topologies `unLayerLayerTopology` are
(definitionally) the `scLayerTopology` of the relevant degree-`i` short complex
`unLayerSc`, and the required term-map continuity is exactly
`unSurjColumn_continuous_g_term`
(`CFT/ClassFormations/UNSurjectivityColumnTermContinuitySurj.lean`).

## Main results

* `unNormImageRepHom_continuous_layer` — for level-compact `A A''`, a continuous
  fixed map `j` (`hj : IsContinuousFixedMap hlcA hlcA'' j`), an open normal `U`,
  and every Tate degree `i`, the map
  `(tateCohomologyFunctor i).map (unNormImageRepHom A A'' j U)` is continuous
  from `unLayerLayerTopology hlcA U i` to `unLayerLayerTopology hlcA'' U i`.

This is the `cont_α` datum consumed by `class-formations-6-2-3-1-1` (the `A''`-node
δ segment) for `ContinuousCohomology.shortComplex_limit_exact_of_compact`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A A'' : Rep k G}

/-- **Layer-level continuity of the `\UN` coefficient map `N_U(j)`.**  The
functorial Tate-layer image `(tateCohomologyFunctor i).map (unNormImageRepHom A A''
j U)` is continuous from the compact-Hausdorff UN Tate-layer topology
`unLayerLayerTopology hlcA U i` on the source to `unLayerLayerTopology hlcA'' U i`
on the target, at every Tate degree `i`.

Cross-object coefficient-map analogue (UN source, UN target, same `U`, coefficient
map `j : A ⟶ A''`) of `unLayer_continuous_inclusionLayerMap`.  The functorial map
is `ShortComplex.homologyMap` of the degree-`i` short-complex morphism `γ` of the
Tate chain map `tateComplex.map (unNormImageRepHom A A'' j U)`, and both
`unLayerLayerTopology`s are (defeq) the `scLayerTopology` of `unLayerSc`; so the
reusable engine `scLayer_continuous_homologyMap` reduces the goal to term-map
continuity `γ.τ₂ = (tateComplex.map (unNormImageRepHom A A'' j U)).f i`, which is
`unSurjColumn_continuous_g_term`. -/
-- blueprint.tex cf:tate-les-lc(i) (layer-level continuity of the `\UN` coefficient map `N_U(j)`)
theorem unNormImageRepHom_continuous_layer
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) (i : ℤ) :
    @Continuous _ _ (unLayerLayerTopology hlcA U i) (unLayerLayerTopology hlcA'' U i)
      ⇑((tateCohomologyFunctor i).map (unNormImageRepHom A A'' j U)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (unNormImageRepHom A A'' j U)))
    (unSurjColumn_continuous_g_term U hlcA hlcA'' hj i)

end ClassFieldTheory
