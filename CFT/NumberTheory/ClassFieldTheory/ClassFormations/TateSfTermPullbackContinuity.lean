/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact


/-!
# Continuous pull-back along the injection `S.f` on the compact Tate layer terms

Deliverable 3 of the term-level continuity data
`class-formations-6-5-5-5-3-4-3-1-1-2` (blueprint `cf:tate-les-lc`(i),
blueprint.tex ~7250–7356).

For a short exact sequence `S : ShortComplex (Rep k G)` of finite-layer,
level-compact reps at a layer `U : OpenNormalSubgroup G` with
`Fintype (G ⧸ U)`, the degree-`j` term map of the injection `S.f` on the Tate
complexes is a *closed injection* of compact Hausdorff modules for the
`wholeTermTopology` term topologies (`CFT/ClassFormations/WholeLayerCompact.lean`).

The content is the classical fact that a continuous injection from a compact
space into a Hausdorff space is a **closed embedding** — a homeomorphism onto its
closed image (`Continuous.isClosedEmbedding`) — so its inverse on the image (the
pull-back of the coboundary element `x₁` in the snake zig-zag) is continuous.

## Main results

* `wholeTermTopology_isClosedEmbedding_of_injective` — a continuous injective
  degree-`j` term map between the compact term of `A` and the Hausdorff term of
  `B` (for `wholeTermTopology`) is a closed embedding. This is the reusable
  continuity fact: from it one obtains both the closed image
  (`IsClosedEmbedding.isClosed_range`) and continuity of the inverse
  (`IsClosedEmbedding.isEmbedding`).

* `wholeTermTopology_homeomorphRange_of_injective` — the same term map, viewed as
  an equivalence onto its range, is a homeomorphism; its inverse is the
  continuous pull-back `y ↦ φ⁻¹ y` on the (closed) image.

Both statements take the continuity and injectivity of the term map as
hypotheses: continuity is the blueprint's "with continuous maps" datum
(`IsContinuousFixedMap`, `cf:tate-les-lc`), and injectivity is the mono-ness of
`S.f` in the short exact sequence.  The topology-theoretic conclusion — a compact
continuous bijection onto a Hausdorff space is a homeomorphism — is what this file
supplies, keyed to the `wholeTermTopology` term topologies used by
`scCyclesTopology` / `scQuotTopology`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Closed embedding of an injective compact Tate term map**
(`cf:tate-les-lc`(i), blueprint.tex ~7250–7356).

If `φ` is a continuous injective map from the degree-`j` Tate term of the
level-compact `A` (compact for `wholeTermTopology`) into the degree-`j` Tate term
of the level-compact `B` (Hausdorff for `wholeTermTopology`), then `φ` is a
closed embedding: a homeomorphism onto its closed image. Instance of the
classical `Continuous.isClosedEmbedding` (continuous injection compact → T2),
with the compact/Hausdorff term facts `wholeTermTopology_compactSpace` /
`wholeTermTopology_t2Space` supplied for the `@`-topologies.

Applied to the degree-`j` term map of the injection `S.f` of a short exact
sequence of finite-layer level-compact reps, this yields the closed image and the
continuity of the pull-back of the snake coboundary element `x₁`. -/
-- blueprint.tex cf:tate-les-lc (i) (continuous pull-back along S.f on compact terms)
theorem wholeTermTopology_isClosedEmbedding_of_injective
    {A B : Rep k G} (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ)
    {φ : (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j →
        (tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X j}
    (hcont : @Continuous _ _ (wholeTermTopology hlcA U j) (wholeTermTopology hlcB U j) φ)
    (hinj : Function.Injective φ) :
    @Topology.IsClosedEmbedding _ _ (wholeTermTopology hlcA U j)
      (wholeTermTopology hlcB U j) φ := by
  let tA : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j) :=
    wholeTermTopology hlcA U j
  let tB : TopologicalSpace ((tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X j) :=
    wholeTermTopology hlcB U j
  have hcompact : @CompactSpace _ tA := wholeTermTopology_compactSpace hlcA U j
  have hT2 : @T2Space _ tB := wholeTermTopology_t2Space hlcB U j
  exact hcont.isClosedEmbedding hinj

/-- **Homeomorphism onto the closed image, giving the continuous pull-back**
(`cf:tate-les-lc`(i), blueprint.tex ~7250–7356).

A continuous injective degree-`j` Tate term map `φ : A-term → B-term`
(compact → Hausdorff for `wholeTermTopology`) is a homeomorphism onto its range.
Its inverse `(wholeTermTopology_homeomorphRange_of_injective …).symm` is the
continuous pull-back `y ↦ φ⁻¹ y` defined on the (closed) image — the analytic
input to the snake zig-zag pull-back of `x₁`.

This is the compact → Hausdorff continuous-bijection-is-homeomorphism trick
(`Continuous.homeoOfEquivCompactToT2`) applied to `Equiv.ofInjective φ hinj`. -/
-- blueprint.tex cf:tate-les-lc (i) (continuous pull-back along S.f on compact terms)
noncomputable def wholeTermTopology_homeomorphRange_of_injective
    {A B : Rep k G} (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ)
    {φ : (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j →
        (tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X j}
    (hcont : @Continuous _ _ (wholeTermTopology hlcA U j) (wholeTermTopology hlcB U j) φ)
    (hinj : Function.Injective φ) :
    @Homeomorph _ _ (wholeTermTopology hlcA U j)
      (@instTopologicalSpaceSubtype _ (fun y => y ∈ Set.range φ) (wholeTermTopology hlcB U j)) := by
  letI tA : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j) :=
    wholeTermTopology hlcA U j
  letI tB : TopologicalSpace ((tateComplex (Rep.quotientToInvariants B U.toSubgroup)).X j) :=
    wholeTermTopology hlcB U j
  haveI hcompact : @CompactSpace _ tA := wholeTermTopology_compactSpace hlcA U j
  haveI hT2 : @T2Space _ tB := wholeTermTopology_t2Space hlcB U j
  letI tR : TopologicalSpace (Set.range φ) := instTopologicalSpaceSubtype
  haveI hT2R : @T2Space _ tR := inferInstance
  have hce : @Continuous _ _ tA tR (Equiv.ofInjective φ hinj) :=
    Continuous.subtype_mk hcont (fun x => Set.mem_range_self x)
  exact hce.homeoOfEquivCompactToT2

end ClassFieldTheory
