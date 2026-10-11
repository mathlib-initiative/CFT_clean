/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Triviality: cohomologically trivial modules

This module opens the CFT `Triviality` part (blueprint `sec:triviality`,
skeleton "Part 4"). It states the definition of a **cohomologically trivial**
`G`-module.

* `groupCohomology.CohomologicallyTrivial` — a `Prop`-valued predicate on a discrete
  `G`-module `A`, where `G` is a (profinite) topological group: `A` is a
  discrete `G`-module (`ContinuousCohomology.IsDiscrete A`) and
  cohomologically trivial when `Hⁿ(H, A) = 0` for every *closed* subgroup
  `H ⊆ G` and every `n > 0`. Here `Hⁿ` is the **continuous** cohomology of the
  profinite group `H` acting on the discrete model of the restriction of `A`
  along the inclusion `H ↪ G` — Mathlib's `continuousCohomology n` applied
  to `ContinuousCohomology.discreteModel (Rep.res H.subtype A)`.
  -- blueprint.tex triviality:def (Def. 4.2)

  This replaces the previous formulation via the abstract/discrete-group
  `groupCohomology`: the blueprint's
  `triviality:def` is stated for a **profinite** `G` and **discrete**
  `G`-modules, where `Hⁿ(H,A)` means *continuous* cohomology, which for infinite
  profinite groups differs from discrete-group cohomology. The two agree on
  finite layers via the colimit bridge `prop:colim-finite`
  (`isColimit_finiteLayerCocone`, `CFT/ProfiniteCohomology/Colimit.lean`); the
  finite-`G` continuous↔abstract comparison is
  `ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff`
  (`CFT/ProfiniteCohomology/FiniteDiscreteComparison.lean`).

* `groupCohomology.TateTrivial` — for a *finite* group `G`, the apparently stronger
  Tate-cohomology form: `Ĥⁿ(H, A) = 0` for every subgroup `H ⊆ G` and every
  `n ∈ ℤ`. Here `Ĥⁿ` is Tate cohomology (Mathlib's `tateCohomology`).
  -- blueprint.tex triviality:def (remark), triviality:two-degree (Prop. 4.4)

## Reuse

Per `skeleton.md`, `triviality:def` is a `build` node, but it is a thin
predicate assembled from existing pieces:

* ordinary group cohomology `Hⁿ` comes from Mathlib's `groupCohomology`,
  applied to the restriction `Rep.res H.subtype A : Rep k ↥H` of `A` along the subgroup
  inclusion `H.subtype : ↥H →* G` (Mathlib's `Rep.res`);
* Tate cohomology `Ĥⁿ` comes from Mathlib's `tateCohomology`
  (`= (tateCohomologyFunctor n).obj`); it is **not** re-defined here.

The blueprint quantifies over *closed* subgroups of a profinite `G`; we encode
this by taking `G` to be a topological group and quantifying over subgroups `H`
with `IsClosed (H : Set G)`. Each such `H` is itself a topological group in the
subspace topology (`IsTopologicalGroup ↥H`), so Mathlib's
`continuousCohomology n : TopRep k ↥H → TopModuleCat k`
applies to the discrete model of `Rep.res H.subtype A`. The coefficient ring `k`
is given the discrete topology (`[TopologicalSpace k] [DiscreteTopology k]`),
which is all `continuousCohomology` needs on `k` and matches the discrete
coefficient rings of the theory. For a finite (discrete) group every subgroup is
closed, so the finite-`G` predicate `groupCohomology.TateTrivial` needs no topological
hypothesis. The equivalence of the two forms for finite `G` is the content of
`triviality:two-degree`; it is stated and proved as
`groupCohomology.cohomologicallyTrivial_iff_tateTrivial` in
`CFT/Triviality/Criterion.lean` (it cannot live here without an import cycle,
since its `→` direction is the two-degree criterion of that module).
-/

@[expose] public section

open CategoryTheory Limits

namespace groupCohomology

universe u

-- `continuousCohomology` and `discreteModel` require the coefficient ring `k` to
-- carry a (discrete) topology; these are only pulled into declarations that
-- actually use them, so `TateTrivial` (finite `G`) is unaffected.
variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- **Cohomologically trivial module** (`triviality:def`).

Let `G` be a (profinite) topological group and `A : Rep k G` a discrete
`G`-module. Then `A` is *cohomologically trivial* when it is discrete
(`ContinuousCohomology.IsDiscrete A`) and `Hⁿ(H, A) = 0` for every closed
subgroup `H ⊆ G` and every `n > 0`, where `Hⁿ(H, A)` is the **continuous**
cohomology of `H` on the discrete model of the restriction of `A` to `H`.

The cohomology used is
`continuousCohomology n (ContinuousCohomology.discreteModel
(Rep.res H.subtype A))`, i.e. Mathlib's continuous cohomology of the closed
subgroup `H` (a topological group in the subspace topology). For finite
discrete `G` this agrees with `groupCohomology` via
`ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff`. -/
-- blueprint.tex triviality:def (Def. 4.2)
def CohomologicallyTrivial [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep k G) : Prop :=
  -- We fold Part 4's standing assumption "all modules are discrete `G`-modules"
  -- into the predicate as a conjunct (`triviality:def` / `sec:profinite-cohom`),
  -- rather than as a separate hypothesis on every consumer: this keeps the
  -- predicate self-contained and its downstream statements faithful to the
  -- discrete-module hypothesis the blueprint always carries.
  ContinuousCohomology.IsDiscrete A ∧
    ∀ (H : Subgroup G), IsClosed (H : Set G) → ∀ n : ℕ, 0 < n →
      IsZero (continuousCohomology n
        (ContinuousCohomology.discreteModel (Rep.res H.subtype A)))

/-- Unfolding lemma for `CohomologicallyTrivial`.  The definition is marked
`irreducible` (below) so that downstream consumers do not pay the cost of
unfolding the heavy `continuousCohomology`/`discreteModel` term during defeq —
without this, `whnf` explodes when a `CohomologicallyTrivial` hypothesis is
threaded through the finite-`G` bridge lemmas (`CFT/Triviality/HomTensor.lean`).
Use this lemma to expose the definitional structure where a proof needs it. -/
theorem cohomologicallyTrivial_iff [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep k G) :
    CohomologicallyTrivial A ↔
      ContinuousCohomology.IsDiscrete A ∧
        ∀ (H : Subgroup G), IsClosed (H : Set G) → ∀ n : ℕ, 0 < n →
          IsZero (continuousCohomology n
            (ContinuousCohomology.discreteModel (Rep.res H.subtype A))) :=
  Iff.rfl

attribute [irreducible] CohomologicallyTrivial

/-- **Tate-triviality for finite `G`** (`triviality:def`, remark;
`triviality:two-degree`).

For a *finite* group `G` and a `G`-module `A : Rep k G`, this is the apparently
stronger condition that the Tate cohomology `Ĥⁿ(H, A) = 0` for every subgroup
`H ⊆ G` and every `n ∈ ℤ`. The Tate cohomology used is
`tateCohomology (Rep.res H.subtype A) n`. -/
-- blueprint.tex triviality:def (remark: finite-`G` equivalent form)
def TateTrivial [Group G] [Finite G] (A : Rep k G) : Prop :=
  ∀ (H : Subgroup G) (n : ℤ),
    haveI : Fintype H := Fintype.ofFinite H
    IsZero (tateCohomology (Rep.res H.subtype A) n)

-- Transparent wrapper: `TateTrivial` is a plain `∀`-statement over `tateCohomology` with no
-- structure of its own, so consumers may unfold it at `.implicit` transparency
-- (PORT_STANDARD.md rule 3).
attribute [implicit_reducible] TateTrivial

/-
The equivalence of the two forms for finite discrete `G`
(`groupCohomology.cohomologicallyTrivial_iff_tateTrivial`) is the content of
`triviality:two-degree`. Its `→` direction is the two-degree criterion's
converse, so the theorem is stated and proved (over `ℤ` coefficients) in
`CFT/Triviality/Criterion.lean`, which imports this module; it cannot live here
without an import cycle.
-/
-- blueprint.tex triviality:def (remark), triviality:two-degree (Prop. 4.4)

end groupCohomology
