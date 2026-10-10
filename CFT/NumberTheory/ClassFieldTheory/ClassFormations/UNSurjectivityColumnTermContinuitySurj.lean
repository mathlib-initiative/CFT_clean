/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateSgTermContinuitySurj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity


/-!
# Term-level continuity + surjectivity of the `\UN`-column middle→right map `N_U(j)`

Prerequisite of the engine-application task `class-formations-6-5-5-5-3-4-3-1-2-1`
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7250–7356; the section-free snake
descent step ~7436–7438).  It supplies the two analytic inputs of the
`\UN`-column at a general Tate degree `i` consumed by the engine
`scLayer_continuous_tateδ` (`CFT/ClassFormations/TateDeltaLayerContinuity.lean`),
namely for the middle→right map

  `g = ((unSurjColumn A A'' j U).map (tateComplexFunctor k (G ⧸ U))).g.f i`

of the faithful `\UN` surjectivity column `unSurjColumn A A'' j U`
(`CFT/ClassFormations/UNSurjectivityColumn.lean`, middle term `unLayerRep A U`,
right term `unLayerRep A'' U`):

* `unSurjColumn_continuous_g_term` (`hg_cont`) — continuity from
  `layerUniversalNormsTermTopology hlcA U i` to `layerUniversalNormsTermTopology
  hlcA'' U i` (`CoeffFiltrationHomologyCompact.lean`);
* `unSurjColumn_surjective_g_term` (`hg_surj`) — surjectivity, from the
  coefficient-level surjectivity hypothesis `UNNormImageSurjAt A A'' j U`.

## Method

On underlying coefficients the SES middle→right map is
`g = unNormImageRepHom A A'' j U`, whose underlying `k`-linear map is
`unNormImageMap A A'' j U = LinearMap.restrict (fixedRepMap A A'' j U)` to the
per-layer universal-norm submodules (`unNormImageMap_coe`).  So:

* **continuity** reduces — through the coefficient-wise term-map continuity engine
  `tateTermTopo_continuous_map` (`TransportTermContinuity.lean`), exactly as in
  `wholeTerm_continuous_fixedRepMap` / `unFlexLayerTermIncl_continuous` — to
  coefficient continuity of `unNormImageMap` for `layerUniversalNormsCoeffTopology`.
  Both `\UN` coefficient topologies are induced from the level topologies on
  `A^U`, `A''^U` via `Subtype.val`, and `Subtype.val ∘ unNormImageMap =
  fixedRepMap j ∘ Subtype.val` (`unNormImageMap_coe`), which is continuous by the
  "with continuous maps" datum `IsContinuousFixedMap hlcA hlcA'' j`
  (`continuous_fixedRepMap`, `LevelCompactMap.lean`) composed with the continuous
  subtype inclusion (`continuous_induced_dom`);

* **surjectivity** is the degreewise short exactness of the Tate-complex SES:
  since `unSurjColumn A A'' j U` is short exact under `UNNormImageSurjAt`
  (`unSurjColumn_shortExact`), the generic `surjective_map_tateComplexFunctor_g`
  (`TateSgTermContinuitySurj.lean`, applied over the finite group `G ⧸ U`) gives
  surjectivity of every degree-`i` term of the middle→right map.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A A'' : Rep k G}

/-- **Coefficient continuity of `N_U(j) : \UN_U(A) → \UN_U(A'')`.**  The `\UN`
coefficient topologies `layerUniversalNormsCoeffTopology` are both induced from
the level topologies on `A^U`, `A''^U` via `Subtype.val`, and by `unNormImageMap_coe`
`Subtype.val ∘ N_U(j) = fixedRepMap j ∘ Subtype.val`, continuous by the
"with continuous maps" datum `IsContinuousFixedMap hlcA hlcA'' j`
(`continuous_fixedRepMap`) composed with the continuous subtype inclusion. -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient continuity of `N_U(j)` over `\UN`)
theorem unNormImageRepHom_continuous_coeff (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (layerUniversalNormsCoeffTopology hlcA U)
      (layerUniversalNormsCoeffTopology hlcA'' U)
      ⇑(unNormImageRepHom A A'' j U).hom := by
  refine continuous_induced_rng.2 ?_
  -- `Subtype.val ∘ N_U(j) = fixedRepMap j ∘ Subtype.val` (`unNormImageMap_coe`), which is
  -- continuous: the level datum `fixedRepMap` composed with the subtype inclusion.
  have hcont := @Continuous.comp _ _ _
    (layerUniversalNormsCoeffTopology hlcA U)
    (hlcA.topology U.toOpenSubgroup)
    (hlcA''.topology U.toOpenSubgroup) _ _
    (continuous_fixedRepMap hj U)
    (@continuous_induced_dom _ _
      (Subtype.val : ↥(layerUniversalNorms A U) → Rep.quotientToInvariants A U.toSubgroup)
      (hlcA.topology U.toOpenSubgroup))
  exact @Continuous.congr _ _ (layerUniversalNormsCoeffTopology hlcA U)
    (hlcA''.topology U.toOpenSubgroup) _ _ hcont
    (fun x => by
      rw [Function.comp_apply, Function.comp_apply, unNormImageRepHom_hom_apply,
        unNormImageMap_coe, Representation.IntertwiningMap.toLinearMap_apply])

section TermMaps

variable (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- **`hg_cont`: term-level continuity of the `\UN`-column middle→right map at
degree `i`.**  The functorial image under `tateComplexFunctor k (G ⧸ U)` of the
faithful `\UN`-column middle→right map `g = unNormImageRepHom A A'' j U` is
continuous, at every Tate degree `i`, from `layerUniversalNormsTermTopology hlcA U i`
on the middle term `unLayerRep A U` to `layerUniversalNormsTermTopology hlcA'' U i`
on the right term `unLayerRep A'' U`.

The coefficient-wise term-map continuity engine `tateTermTopo_continuous_map`
lifts coefficient continuity of `N_U(j)` (`unNormImageRepHom_continuous_coeff`)
through the Pi/`Finsupp` term tower.  Both `layerUniversalNormsTermTopology`s are
defeq the generic `tateTermTopo` at the `\UN`-subrepresentation with the induced
`layerUniversalNormsCoeffTopology` factor, matching the engine's output. -/
-- blueprint.tex cf:tate-les-lc(i) (`hg_cont`: `\UN`-column term map continuous)
theorem unSurjColumn_continuous_g_term (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (i : ℤ) :
    @Continuous _ _ (layerUniversalNormsTermTopology hlcA U i)
      (layerUniversalNormsTermTopology hlcA'' U i)
      ⇑(((unSurjColumn A A'' j U).map (tateComplexFunctor k (G ⧸ U.toSubgroup))).g.f i).hom := by
  -- Reduce the engine's `.g` to `tateComplex.map (unNormImageRepHom A A'' j U)`.
  have hmap : ((unSurjColumn A A'' j U).map (tateComplexFunctor k (G ⧸ U.toSubgroup))).g.f i
      = (tateComplex.map (unNormImageRepHom A A'' j U)).f i := by
    rw [ShortComplex.map_g]; rfl
  rw [hmap]
  exact tateTermTopo_continuous_map (U := U) (unNormImageRepHom A A'' j U)
    (layerUniversalNormsCoeffTopology hlcA U) (layerUniversalNormsCoeffTopology hlcA'' U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlcA U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlcA'' U)
    (unNormImageRepHom_continuous_coeff hlcA hlcA'' hj U) i

/-- **`hg_surj`: surjectivity of the `\UN`-column middle→right map at degree `i`.**
Under the coefficient-level surjectivity hypothesis `UNNormImageSurjAt A A'' j U`,
the faithful `\UN`-column `unSurjColumn A A'' j U` is short exact
(`unSurjColumn_shortExact`); by degreewise short exactness of the Tate-complex SES,
`surjective_map_tateComplexFunctor_g` (over the finite group `G ⧸ U`) gives
surjectivity of every degree-`i` term of the functorial middle→right map. -/
-- blueprint.tex cf:tate-les-lc(i) (`hg_surj`: `\UN`-column term map surjective)
theorem unSurjColumn_surjective_g_term {j : A ⟶ A''} (h : UNNormImageSurjAt A A'' j U)
    (i : ℤ) :
    Function.Surjective
      ⇑(((unSurjColumn A A'' j U).map (tateComplexFunctor k (G ⧸ U.toSubgroup))).g.f i).hom :=
  surjective_map_tateComplexFunctor_g (G := G ⧸ U.toSubgroup)
    (unSurjColumn_shortExact A A'' j U h) i

end TermMaps

end ClassFieldTheory
