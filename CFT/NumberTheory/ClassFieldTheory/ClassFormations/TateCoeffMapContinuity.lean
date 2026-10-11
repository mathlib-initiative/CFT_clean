/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap


/-!
# Part 9: per-layer Tate continuity of a coefficient morphism `f : A ⟶ B`

First step of `class-formations-6-5-5-5-3-4-2` (blueprint `cf:universal-norms-lc`,
blueprint.tex 7268–7302; "with continuous maps" clause `cf:tate-les-lc`).

For level-compact `A B : Rep k G` and a `Rep` morphism `f : A ⟶ B` whose induced
layer coefficient maps are continuous (`IsContinuousFixedMap`,
`LevelCompactMap.lean`), each open normal `U` with `Fintype (G ⧸ U)`, and every
`n : ℤ`, the induced per-layer Tate map

  `(tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)`

is continuous from `wholeLayerTopology hlcA U n` (`WholeLayerCompact.lean`) to
`wholeLayerTopology hlcB U n`.

This mirrors the *inclusion* coefficient-map continuity results of
`CoeffFiltrationHomologyCompact.lean`
(`layerNormImageLayer_continuous_subtype`, etc.): the functorial Tate map is
`ShortComplex.homologyMap` of the degree-`n` short-complex morphism of
`tateComplex.map (fixedRepMap A B f U)`, and both whole-layer topologies are
`scLayerTopology`, so the reusable engine `scLayer_continuous_homologyMap`
(`WholeLayerCompact.lean`) reduces continuity to term-level continuity of the
degree-`n` term map.  The term-level continuity is the coefficient term-map
engine `tateTermTopo_continuous_map` (`TransportTermContinuity.lean`) fed with the
coefficient-layer continuity datum `continuous_fixedRepMap hf U` — the genuine
"with continuous maps" hypothesis, NOT derivable from level-compactness alone
(see `LevelCompactMap.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: the definition bodies and Mathlib APIs used here bind
`[Fintype _]`, while this module binds `[Finite _]` (`port-source`'s signatures; replaces its
file-level `attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteTateCoeffMapContinuity (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A B : Rep k G}

/-- **Term-level continuity of the coefficient morphism `f` at a fixed layer.**
For every `j : ℤ`, the degree-`j` component of `tateComplex.map (fixedRepMap A B f
U.toSubgroup)` is continuous from `wholeTermTopology hlcA U j` to
`wholeTermTopology hlcB U j`.  It is the coefficient term-map engine
`tateTermTopo_continuous_map` applied to the coefficient-layer continuity witness
`continuous_fixedRepMap hf U` (the "with continuous maps" datum). -/
-- blueprint.tex cf:tate-les-lc (per-layer coefficient term-map continuity, 7268–7302)
theorem wholeTerm_continuous_fixedRepMap (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ) :
    @Continuous _ _ (wholeTermTopology hlcA U j) (wholeTermTopology hlcB U j)
      ⇑((tateComplex.map (fixedRepMap A B f U.toSubgroup)).f j).hom :=
  tateTermTopo_continuous_map U (fixedRepMap A B f U.toSubgroup)
    (wholeCoeffTopology hlcA U) (wholeCoeffTopology hlcB U)
    (wholeCoeffTopology_isTopologicalAddGroup hlcA U)
    (wholeCoeffTopology_isTopologicalAddGroup hlcB U)
    (continuous_fixedRepMap hf U) j

/-- **Per-layer Tate continuity of a continuous coefficient morphism `f : A ⟶ B`**
(`cf:tate-les-lc`, blueprint.tex 7268–7302).  For each open normal `U` (with
`Fintype (G ⧸ U)`) and every `n : ℤ`, the induced per-layer Tate map
`(tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)` is continuous from
`wholeLayerTopology hlcA U n` to `wholeLayerTopology hlcB U n`.

The map is `ShortComplex.homologyMap` of the degree-`n` short-complex morphism of
`tateComplex.map (fixedRepMap A B f U)`, and both whole-layer topologies are
`scLayerTopology` of the relevant degree-`n` short complex; apply the reusable
engine `scLayer_continuous_homologyMap` with the term-map continuity
`wholeTerm_continuous_fixedRepMap` (whose analytic input is the "with continuous
maps" datum `continuous_fixedRepMap hf U`). -/
-- blueprint.tex cf:tate-les-lc (per-layer Tate coefficient-map continuity, 7268–7302)
theorem wholeLayer_continuous_fixedRepMap (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℤ) :
    @Continuous _ _ (wholeLayerTopology hlcA U n) (wholeLayerTopology hlcB U n)
      ⇑((tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) n).map
      (tateComplex.map (fixedRepMap A B f U.toSubgroup)))
    (wholeTerm_continuous_fixedRepMap hlcA hlcB hf U n)

end ClassFieldTheory
