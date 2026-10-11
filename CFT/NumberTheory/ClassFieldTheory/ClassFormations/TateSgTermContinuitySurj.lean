/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity


/-!
# Term-level continuity + surjectivity of the SES middle→right map `S.g` on the compact Tate terms

Prerequisite for the corrected (section-free) `tateδ` continuity assembly
`class-formations-6-5-5-5-3-4-3-1-1-3` (blueprint `cf:tate-les-lc`(i),
blueprint.tex ~7250–7356; the "snake lemma in the abelian category of compact
abelian groups" step, ~7436–7438).

The section-free snake descent replaces the (faithfully impossible) "continuous
set-section of the compact surjection `S.g`" datum by the classical fact that a
continuous surjection from a compact space to a Hausdorff space is a closed map,
hence a quotient map (`Continuous.isClosedMap` + `IsClosedMap.isQuotientMap`).
Its two analytic inputs on the Tate-complex terms are:

* **Continuity** of the degree-`i` term map of `S.g` for the compact
  `wholeTermTopology` term topologies — `wholeTermTopology_continuous_scg_map`.
  This is the coefficient-wise term-map continuity engine
  `ClassFieldTheory.tateTermTopo_continuous_map`
  (`CFT/ClassFormations/TransportTermContinuity.lean`) applied to the continuous
  underlying coefficient map of `S.g`, plus the term add-group facts
  `wholeTermTopology_isTopologicalAddGroup` (packaged as the
  `wholeCoeffTopology_isTopologicalAddGroup` inputs of the engine); and

* **Surjectivity** of the degree-`i` term map of `S.g` for the short-exact
  `M := S.map (tateComplexFunctor k G)` — `surjective_map_tateComplexFunctor_g`.
  This is the degreewise short exactness of `M`
  (`HomologicalComplex.shortExact_iff_degreewise_shortExact` applied to
  `TateCohomology.map_tateComplexFunctor_shortExact hS`), whose `.epi_g` gives an
  epimorphism in `ModuleCat k`, i.e. a surjection on underlyings
  (`ModuleCat.epi_iff_surjective`).

Both lemmas are keyed to `wholeTermTopology` (continuity) / `tateComplexFunctor`
(surjectivity), in the style of `wholeTermTopology_continuous_scX₂_d`
(`CFT/ClassFormations/WholeLayerCompact.lean`, `ShortComplexDifferentialContinuity`
section).

## Reconciliation of the two groups

The section-free assembly works at a *fixed finite layer*: the finite group is
`G ⧸ U`, and the middle/right SES coefficients are `A.quotientToInvariants U`,
`B.quotientToInvariants U` for level-compact `A`, `B : Rep k G`
over the profinite `G`.  Accordingly:

* the **continuity** lemma is stated for the profinite `G`, level-compact `A B`,
  a coefficient morphism `g : A.quotientToInvariants U ⟶ B.quotientToInvariants U` of the
  finite-layer representations, and its Tate term map `(tateComplex.map g).f i`
  (`= ((tateComplexFunctor k (G ⧸ U)).map g).f i`, the `M.g.f i` of the
  assembly);

* the **surjectivity** lemma is stated for a short exact sequence `S` of the
  *finite* group's representations (the `G ⧸ U` layer), where
  `map_tateComplexFunctor_shortExact` applies; instantiated at the finite layer
  `G ⧸ U` with `S.g = g` it supplies exactly the surjection input.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: the definition bodies and Mathlib APIs used here bind
`[Fintype _]`, while this module binds `[Finite _]` (`port-source`'s signatures; replaces its
file-level `attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteTateSgTermContinuitySurj (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Continuity of the SES middle→right term map `S.g` on the compact Tate
terms** (`cf:tate-les-lc`(i), blueprint.tex ~7250–7356).

For level-compact `A B : Rep k G` and a coefficient morphism
`g : A.quotientToInvariants U ⟶ B.quotientToInvariants U` of the finite-`(G ⧸ U)`-layer
representations whose underlying `U`-invariant coefficient map is continuous for
`wholeCoeffTopology` (the blueprint's "with continuous maps" datum for `S.g`),
every degree-`i` Tate term map `(tateComplex.map g).f i` is continuous for the
compact `wholeTermTopology` term topologies.

Instantiated at `g = S.g` this is `Continuous ((M.g.f i).hom)` for
`M := S.map (tateComplexFunctor k (G ⧸ U))` (`tateComplexFunctor.map = tateComplex.map`).
Obtained from the coefficient-wise term-map continuity engine
`tateTermTopo_continuous_map` applied to the continuous coefficient map, using
`wholeCoeffTopology_isTopologicalAddGroup` for the required
topological-additive-group facts on the term factors. -/
-- blueprint.tex cf:tate-les-lc (i) (term-level continuity of S.g on compact terms)
theorem wholeTermTopology_continuous_scg_map
    {A B : Rep k G} (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    {g : Rep.quotientToInvariants A U.toSubgroup ⟶ Rep.quotientToInvariants B U.toSubgroup}
    (hg : @Continuous _ _ (wholeCoeffTopology hlcA U) (wholeCoeffTopology hlcB U) ⇑g.hom)
    (i : ℤ) :
    @Continuous _ _ (wholeTermTopology hlcA U i) (wholeTermTopology hlcB U i)
      ⇑((tateComplex.map g).f i).hom :=
  tateTermTopo_continuous_map U g (wholeCoeffTopology hlcA U) (wholeCoeffTopology hlcB U)
    (wholeCoeffTopology_isTopologicalAddGroup hlcA U)
    (wholeCoeffTopology_isTopologicalAddGroup hlcB U) hg i

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **Surjectivity of the SES middle→right Tate term map `S.g`**
(`cf:tate-les-lc`(i), blueprint.tex ~7250–7356; ~7436–7438).

For a short exact sequence `S : ShortComplex (Rep k G)` (`hS`) over a finite
group `G`, every degree-`i` term map of the middle→right map
`S.g` of `M := S.map (tateComplexFunctor k G)` is surjective on underlying
modules.  This is the degreewise short exactness of the Tate-complex short exact
sequence `M` (`HomologicalComplex.shortExact_iff_degreewise_shortExact` applied
to `TateCohomology.map_tateComplexFunctor_shortExact hS`), whose `.epi_g`
supplies an epimorphism in `ModuleCat k`, i.e. a surjection on underlyings
(`ModuleCat.epi_iff_surjective`).

Instantiated at the finite layer `G ⧸ U` this is the surjection input to the
section-free snake descent: the middle→right term map is a continuous
(`wholeTermTopology_continuous_scg_map`) surjection of compact Hausdorff terms,
hence a quotient map. -/
-- blueprint.tex cf:tate-les-lc (i) (surjectivity of S.g on the Tate terms)
theorem surjective_map_tateComplexFunctor_g [Finite G]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (i : ℤ) :
    Function.Surjective ⇑(((S.map (tateComplexFunctor k G)).g.f i).hom) := by
  set M : ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
    S.map (tateComplexFunctor k G) with hM
  have hM' : M.ShortExact := TateCohomology.map_tateComplexFunctor_shortExact hS
  have hdeg :
      (M.map (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) i)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact M).mp hM' i
  have hepi : Epi (M.g.f i) := hdeg.epi_g
  exact (ModuleCat.epi_iff_surjective (M.g.f i)).mp hepi

end ClassFieldTheory
