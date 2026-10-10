/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfiniteSurjectionSection


/-!
# Continuous set-section of the surjection `S.g` on the compact Tate layer terms

Deliverable 1 of the term-level continuity data
`class-formations-6-5-5-5-3-4-3-1-1-2` (blueprint `cf:tate-les-lc`(i),
blueprint.tex ~7250–7356).

For a short exact sequence `S : ShortComplex (Rep k G)` of finite-layer,
level-compact reps at a layer `U : OpenNormalSubgroup G` with
`Fintype (G ⧸ U)`, the degree-`i` term map of the epimorphism `S.g` on the Tate
complexes is a *surjection of compact (Hausdorff, totally-disconnected) modules*
for the `wholeTermTopology` term topologies
(`CFT/ClassFormations/WholeLayerCompact.lean`).

The content is the blueprint's "sections of surjections of compact modules are
continuous": such a continuous surjective additive map of profinite additive
groups admits a continuous set-theoretic section. That standard profinite fact is
the reusable prerequisite
`ClassFieldTheory.exists_continuous_section_of_surjective_profinite`
(`CFT/ClassFormations/ProfiniteSurjectionSection.lean`, task
`class-formations-6-5-5-5-3-4-3-1-1-2-4`).

## Main result

* `wholeTermTopology_exists_continuous_section_of_surjective` — given a
  continuous surjective additive map `φ` of the degree-`i` Tate terms of two
  level-compact reps `A`, `B` (for the compact `wholeTermTopology`), which are
  moreover totally disconnected (i.e. profinite — the CFT compact coefficient
  layers are profinite modules), there is a continuous set-theoretic section
  `s` with `φ ∘ s = id`. Applied to the degree-`i` term map of `S.g`, this is
  the continuous set-section datum of the snake construction.

The compact/Hausdorff/topological-additive-group facts are supplied from
`wholeTermTopology_compactSpace` / `wholeTermTopology_t2Space` /
`wholeTermTopology_isTopologicalAddGroup`. Total disconnectedness of the two
terms is taken as an explicit hypothesis: it is the profinite feature of the CFT
compact coefficient layers that the blueprint's "compact module" carries, and is
exactly the hypothesis of the profinite continuous-section lemma. Continuity and
surjectivity of the term map are the blueprint's "with continuous maps" datum
(`IsContinuousFixedMap`, `cf:tate-les-lc`) and the epi-ness of `S.g` in the short
exact sequence.

## Critical-path status (reusable, but off the `cf:tate-les-lc`(i) path)

The total-disconnectedness hypotheses `htdA`/`htdB` are **not** discharged, and
by design cannot be discharged from `IsLevelCompact` alone: the whole-layer Tate
terms are, in each degree, products/`Finsupp` of copies of the compact
coefficient layer `A^U`, and a compact Hausdorff abelian group need not be
totally disconnected (e.g. a torus). `IsLevelCompact`
(`CFT/ClassFormations/LevelCompact.lean`) faithfully records only compact +
Hausdorff + topological-add-group + σ-continuity (blueprint `cf:level-compact`),
nothing more; strengthening it with total disconnectedness would be unfaithful.
This negative result is recorded in full under task
`class-formations-6-5-5-5-3-4-3-1-1-2-1-1`.

Crucially, the blueprint's proof of `cf:tate-les-lc`(i) does **not** obtain the
negative-degree surjectivity via a continuous set-section of a compact-module
surjection. Its argument (blueprint.tex ~7294–7311, `cf:universal-norms-lc` and
the Lean-facing note `cf:universal-norms-lean`) uses instead that *a cofiltered
limit of nonempty compact Hausdorff spaces is nonempty*
(`nonempty_sections_of_finite_cofiltered_system`). That faithful route is
delivered by `universalNorms_map_surjective`
(`CFT/ClassFormations/UNMapSurjective.lean`, task
`class-formations-6-5-5-5-3-4-3-1-1-2-1-1`) and its proof children, using only
the compact + Hausdorff structure of `IsLevelCompact` — no profinite / totally
disconnected structure and no continuous section.

The lemma below is therefore kept as a **faithful, reusable conditional fact**
for genuinely-profinite (totally disconnected) compact terms, but it is *not on
the critical path* for `cf:tate-les-lc`(i); no downstream declaration consumes
it, and the LES surjectivity content is supplied by the inverse-limit route
above.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Continuous set-section of a surjective compact Tate term map**
(`cf:tate-les-lc`(i), blueprint.tex ~7250–7356: "sections of surjections of
compact modules are continuous").

If `φ` is a continuous surjective additive map from the degree-`i` Tate term of
the level-compact `A` to the degree-`i` Tate term of the level-compact `B`, both
compact Hausdorff *and totally disconnected* (profinite) for `wholeTermTopology`,
then `φ` admits a continuous set-theoretic section: a continuous map `s` (not
required to be additive) with `φ (s y) = y` for all `y`, i.e.
`Function.RightInverse s φ`.

This is the profinite continuous-section lemma
`exists_continuous_section_of_surjective_profinite` specialised to the compact
Tate terms, with the `CompactSpace` / `T2Space` / `IsTopologicalAddGroup` term
facts (`wholeTermTopology_compactSpace` / `_t2Space` /
`_isTopologicalAddGroup`) supplied for the `@`-topologies. Applied to the
degree-`i` term map of the epimorphism `S.g` of a short exact sequence of
finite-layer level-compact reps, this yields the continuous set-section datum for
the snake zig-zag. -/
-- blueprint.tex cf:tate-les-lc (i) (continuous section of the surjection S.g on compact terms)
theorem wholeTermTopology_exists_continuous_section_of_surjective
    {A B : Rep k G} (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)
    (φ : (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X i →+
        (tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X i)
    (hcont : @Continuous _ _ (wholeTermTopology hlcA U i) (wholeTermTopology hlcB U i) φ)
    (hsurj : Function.Surjective φ)
    (htdA : @TotallyDisconnectedSpace _ (wholeTermTopology hlcA U i))
    (htdB : @TotallyDisconnectedSpace _ (wholeTermTopology hlcB U i)) :
    ∃ s : (tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X i →
        (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X i,
      @Continuous _ _ (wholeTermTopology hlcB U i) (wholeTermTopology hlcA U i) s ∧
        Function.RightInverse s φ := by
  let tA : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X i) :=
    wholeTermTopology hlcA U i
  let tB : TopologicalSpace ((tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X i) :=
    wholeTermTopology hlcB U i
  have hcA : @CompactSpace _ tA := wholeTermTopology_compactSpace hlcA U i
  have h2A : @T2Space _ tA := wholeTermTopology_t2Space hlcA U i
  have hgA : @IsTopologicalAddGroup _ tA _ := wholeTermTopology_isTopologicalAddGroup hlcA U i
  have hdA : @TotallyDisconnectedSpace _ tA := htdA
  have hcB : @CompactSpace _ tB := wholeTermTopology_compactSpace hlcB U i
  have h2B : @T2Space _ tB := wholeTermTopology_t2Space hlcB U i
  have hgB : @IsTopologicalAddGroup _ tB _ := wholeTermTopology_isTopologicalAddGroup hlcB U i
  have hdB : @TotallyDisconnectedSpace _ tB := htdB
  exact exists_continuous_section_of_surjective_profinite φ hcont hsurj

end ClassFieldTheory
