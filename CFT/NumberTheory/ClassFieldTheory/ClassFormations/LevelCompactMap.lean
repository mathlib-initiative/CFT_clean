/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamilyResidual


/-!
# Part 9: continuity of the induced layer maps between level-compact modules

Blueprint `\label{cf:tate-les-lc}` takes as input a left-exact sequence
`0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules **with continuous maps**.  The
continuity clause is genuine data: a level-compact structure (`IsLevelCompact`)
carries an *arbitrary* compact-Hausdorff topology on each fixed layer `C^U`, with
only the per-module action maps `sigmaMap` required continuous
(`IsLevelCompact.continuous_sigmaMap`).  A group homomorphism between two
independently chosen compact Hausdorff topological groups need **not** be
continuous, so the continuity of the induced layer coefficient map
`fixedRepMap f : A^U → B^U` (a map induced by a *`Rep` morphism* `f : A ⟶ B`, not
by a group element) is *not* implied by `IsLevelCompact A` and `IsLevelCompact B`
alone.  It must therefore be carried as an explicit hypothesis — exactly the
blueprint's "with continuous maps" clause.

This module packages that hypothesis and derives the topological consequence
needed for the `sub_isClosed` fields of the residual flexible families
(`UNFlexibleFamily.lean`, `TateLESDefs.lean`): the preimage of a closed layer
submodule under a continuous layer coefficient map is closed.

## Main definitions

* `ClassFieldTheory.IsContinuousFixedMap hlcA hlcB f` — the predicate that the
  induced layer coefficient map `fixedRepMap f : A^U → B^U` is continuous for the
  level topologies `hlcA.topology U` and `hlcB.topology U`, for every open normal
  `U`.  This is the Lean encoding of the blueprint's "continuous maps" clause on a
  morphism of level-compact modules.
  -- blueprint.tex cf:tate-les-lc (left-exact sequence of level-compact
  -- modules *with continuous maps*)

## Main results

* `ClassFieldTheory.continuous_fixedRepMap` — extract the per-layer continuity
  witness from `IsContinuousFixedMap`.
* `ClassFieldTheory.IsContinuousFixedMap.id` / `.comp` — the identity morphism
  is continuous and continuity is closed under composition.
* `ClassFieldTheory.isClosed_comap_fixedRepMap` — the comap of a closed layer
  submodule under a continuous layer coefficient map is closed.  This is the
  reusable topological step for the residual `sub_isClosed` field: `A'(U) =
  fixedRepMap⁻¹' unResidualFixed` is closed in `(A')^U` once `unResidualFixed` is
  closed in `A^U` and `fixedRepMap i` is continuous.
  -- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` closed submodule)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Continuity of the induced layer maps** of a `Rep` morphism `f : A ⟶ B`
between two level-compact modules.  For every open normal `U`, the layer
coefficient map `fixedRepMap f : A^U → B^U` is continuous for the level
topologies `hlcA.topology U` and `hlcB.topology U`.

This is the Lean encoding of the blueprint's "with continuous maps" clause on a
morphism of level-compact modules (`\label{cf:tate-les-lc}`).  It is *not*
derivable from `hlcA` and `hlcB` alone: those fix arbitrary compact Hausdorff
topologies on the layers, and a homomorphism between arbitrary compact groups
need not be continuous (only the per-module `sigmaMap`s are required continuous by
`IsLevelCompact.continuous_sigmaMap`).  Hence it is carried as genuine data. -/
-- blueprint.tex cf:tate-les-lc (left-exact sequence of level-compact modules,
-- *with continuous maps*)
def IsContinuousFixedMap {A B : Rep k G} (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) (f : A ⟶ B) : Prop :=
  ∀ U : OpenNormalSubgroup G,
    @Continuous _ _ (hlcA.topology U.toOpenSubgroup) (hlcB.topology U.toOpenSubgroup)
      (fixedRepMap A B f U.toSubgroup).hom.toLinearMap

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Unfolding lemma for `IsContinuousFixedMap`: continuity of every induced layer map. -/
theorem isContinuousFixedMap_iff {A B : Rep k G} {hlcA : IsLevelCompact A}
    {hlcB : IsLevelCompact B} {f : A ⟶ B} :
    IsContinuousFixedMap hlcA hlcB f ↔ ∀ U : OpenNormalSubgroup G,
      @Continuous _ _ (hlcA.topology U.toOpenSubgroup) (hlcB.topology U.toOpenSubgroup)
        (fixedRepMap A B f U.toSubgroup).hom.toLinearMap :=
  Iff.rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Extract the per-layer continuity witness from `IsContinuousFixedMap`: the
induced layer coefficient map `fixedRepMap f : A^U → B^U` is continuous. -/
-- blueprint.tex cf:tate-les-lc (continuity of the induced layer maps)
theorem continuous_fixedRepMap {A B : Rep k G} {hlcA : IsLevelCompact A}
    {hlcB : IsLevelCompact B} {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (hlcA.topology U.toOpenSubgroup) (hlcB.topology U.toOpenSubgroup)
      (fixedRepMap A B f U.toSubgroup).hom.toLinearMap :=
  isContinuousFixedMap_iff.mp hf U

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The identity morphism has continuous induced layer maps (each is the identity,
which is continuous). -/
-- blueprint.tex cf:tate-les-lc (identity is a continuous map of level-compact modules)
theorem IsContinuousFixedMap.id [TotallyDisconnectedSpace G] {A : Rep k G}
    (hlcA : IsLevelCompact A) :
    IsContinuousFixedMap hlcA hlcA (𝟙 A) := by
  refine isContinuousFixedMap_iff.mpr fun U => ?_
  let := hlcA.topology U.toOpenSubgroup
  have h : (fixedRepMap A A (𝟙 A) U.toSubgroup).hom.toLinearMap
      = LinearMap.id := by
    rw [fixedRepMap_id]; rfl
  rw [h]
  exact continuous_id

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Continuity of the induced layer maps is closed under composition: if
`fixedRepMap f` and `fixedRepMap g` are continuous, so is `fixedRepMap (f ≫ g)`. -/
-- blueprint.tex cf:tate-les-lc (composition of continuous maps of level-compact modules)
theorem IsContinuousFixedMap.comp [TotallyDisconnectedSpace G] {A B C : Rep k G}
    {hlcA : IsLevelCompact A} {hlcB : IsLevelCompact B} {hlcC : IsLevelCompact C}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsContinuousFixedMap hlcA hlcB f) (hg : IsContinuousFixedMap hlcB hlcC g) :
    IsContinuousFixedMap hlcA hlcC (f ≫ g) := by
  refine isContinuousFixedMap_iff.mpr fun U => ?_
  let := hlcA.topology U.toOpenSubgroup
  let := hlcB.topology U.toOpenSubgroup
  let := hlcC.topology U.toOpenSubgroup
  have h : (fixedRepMap A C (f ≫ g) U.toSubgroup).hom.toLinearMap
      = (fixedRepMap B C g U.toSubgroup).hom.toLinearMap.comp
          (fixedRepMap A B f U.toSubgroup).hom.toLinearMap := by
    rw [fixedRepMap_comp]; rfl
  rw [h]
  exact (continuous_fixedRepMap hg U).comp (continuous_fixedRepMap hf U)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The comap of a closed layer submodule under a continuous layer coefficient
map is closed.**  This is the reusable topological step for the residual
`sub_isClosed` field: `A'(U) = fixedRepMap i ⁻¹' unResidualFixed` is closed in
`(A')^U` for the level topology `hlcA.topology U` once `unResidualFixed` is closed
in `A^U` for `hlcB.topology U` and `fixedRepMap i` is continuous. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` closed submodule)
theorem isClosed_comap_fixedRepMap {A B : Rep k G} {hlcA : IsLevelCompact A}
    {hlcB : IsLevelCompact B} {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) (S : Submodule k (Rep.quotientToInvariants B U.toSubgroup))
    (hS : @IsClosed _ (hlcB.topology U.toOpenSubgroup) (SetLike.coe S)) :
    @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe (S.comap (fixedRepMap A B f U.toSubgroup).hom.toLinearMap)) := by
  -- `SetLike.coe (S.comap g) = g ⁻¹' (SetLike.coe S)` by definition of `comap`.
  have hpre : (SetLike.coe (S.comap (fixedRepMap A B f U.toSubgroup).hom.toLinearMap))
      = (fixedRepMap A B f U.toSubgroup).hom.toLinearMap ⁻¹' (SetLike.coe S) := rfl
  let := hlcA.topology U.toOpenSubgroup
  let := hlcB.topology U.toOpenSubgroup
  rw [hpre]
  exact hS.preimage (continuous_fixedRepMap hf U)

/-- **Closedness of the residual fixed submodule `A'(U) = unResidualFixed A A'' j U`
in the `A`-level topology.**  As a set,
`unResidualFixed A A'' j U = \UN_U(A) ∩ ker(N_U(j))`
(`mem_unResidualFixed`): a `U`-fixed vector lies in it iff it is a per-layer
universal norm *and* is killed by `j`.  The universal-norm part
`\UN_U(A) = layerUniversalNorms A U` is closed (`layerUniversalNorms_isClosed`),
and the kernel part is the preimage of the closed singleton `{0}` (the target
layer `A''^U` is Hausdorff, `hA''.t2Space`) under the *continuous* layer
coefficient map `fixedRepMap j` (continuity is the genuine "with continuous maps"
datum `hj : IsContinuousFixedMap hA hA'' j`, not derivable from level-compactness
alone).  The intersection of two closed sets is closed.

This is the missing mathematical content flagged by the residual `sub_isClosed`
redesign: `unResidualFixed` closedness in the `A`-level topology. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) = \UN_U(A) ∩ ker(N_U j)` closed in `A^U`)
theorem isClosed_unResidualFixed {A A'' : Rep k G} (hA : IsLevelCompact A)
    (hA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hA.topology U.toOpenSubgroup)
      (SetLike.coe (unResidualFixed A A'' j U)) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hA.topology U.toOpenSubgroup
  let tU'' : TopologicalSpace (Rep.quotientToInvariants A'' U.toSubgroup) :=
    hA''.topology U.toOpenSubgroup
  have : @T2Space _ tU'' := hA''.t2Space U.toOpenSubgroup
  -- `unResidualFixed = \UN_U(A) ∩ (fixedRepMap j)⁻¹' {0}` on underlying sets.
  have hset : (SetLike.coe (unResidualFixed A A'' j U) :
        Set (Rep.quotientToInvariants A U.toSubgroup))
      = (SetLike.coe (layerUniversalNorms A U)) ∩
          ((fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap ⁻¹'
            ({0} : Set (Rep.quotientToInvariants A'' U.toSubgroup))) := by
    ext z
    rw [SetLike.mem_coe, mem_unResidualFixed]
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine and_congr_right (fun _ => ?_)
    -- `(fixedRepMap j) z = 0 ↔ j.hom (z : A) = 0` via `fixedRepMap_val`.
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact Iff.rfl
  rw [hset]
  refine (layerUniversalNorms_isClosed hA U).inter ?_
  exact (@isClosed_singleton _ tU'' _ _).preimage (continuous_fixedRepMap hj U)

/-- **Closedness of the residual submodule `A'(U) = unResidualSub A' A A'' i j U`
in the `(A')`-level topology.**  `unResidualSub` is by definition the comap of the
closed residual fixed submodule `unResidualFixed A A'' j U` (closed by
`isClosed_unResidualFixed`) under the *continuous* layer coefficient map
`fixedRepMap i` (continuity is the datum `hi : IsContinuousFixedMap hA' hA i`), so
its closedness follows from `isClosed_comap_fixedRepMap`.

This is precisely the closedness the residual flexible family needs for its
(topology-fixed) `sub_isClosed` obligation: it is dischargeable exactly when the
two continuity witnesses `hi`, `hj` of the blueprint's "with continuous maps"
clause are available — and, as documented, *not* for an arbitrary level-compact
topology on `A'`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` closed submodule)
theorem isClosed_unResidualSub {A' A A'' : Rep k G} (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'') {i : A' ⟶ A} {j : A ⟶ A''}
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hA'.topology U.toOpenSubgroup)
      (SetLike.coe (unResidualSub A' A A'' i j U)) :=
  isClosed_comap_fixedRepMap hi U (unResidualFixed A A'' j U)
    (isClosed_unResidualFixed hA hA'' hj U)

end ClassFieldTheory
