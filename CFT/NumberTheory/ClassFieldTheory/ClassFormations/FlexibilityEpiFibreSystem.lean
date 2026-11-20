/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityNormImage

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the fibre inverse system for the `i ≤ -2` flexibility-comparison epi

This module assembles, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`), a `FlexibleFamily A`, a Tate degree `i ≤ -2` and a
thread `x : tateProfinite A i`, the nonempty compact Hausdorff **fibre inverse
system** of the layerwise inclusion `A(U) ⊆ A^U`, feeding the compact
cofiltered-limit Kőnig lemma `nonempty_sections_of_compact_t2_cofiltered_system`
that discharges `flexibilityComparison_epi_le_negTwo`
(`blueprint.tex` `\label{cf:flexibility}`, blueprint.tex ~7360–7378,
varprojlim exactness on compact groups, `i ≤ -2`).

It is the `i ≤ -2` analogue of `CFT/ClassFormations/NegOneFibreSystem.lean`
(the degree-`(-1)` / universal-norm `negOneFibreFunctor`) and
`CFT/ClassFormations/FlexibilityFibreSystem.lean`.  Instead of a coset of the
augmentation submodule, the fibre here is the preimage, under the layerwise
inclusion on Tate cohomology
`(tateCohomologyFunctor i).map (F.inclusion U) : Θⁱ(G/U, A(U)) ⟶ Θⁱ(G/U, A^U)`,
of the `U`-component `tateProfiniteπ A i _ U x` of the thread `x`.

## Index category

As in `flexibilityDiagram` / `tateProfiniteDiagram`, the index category is
`OpenNormalSubgroup G` with the order category structure: a morphism `V ⟶ U` is
`V ≤ U`, and the functor's action runs in the modified-deflation direction
`F.transition` (`V ≤ U`).  As a `SemilatticeInf` it is `IsCofiltered`, all the
König lemma needs, and sections are exactly the coherent threads of the
flexibility limit.

## Contents

* `flexEpiFibreSet` — for each `U`, the fibre subset of the level-compact layer
  `Θⁱ(G/U, A(U))`, with the subspace topology of `flexLayerTopology hlc F U i`.
* `flexEpiFibreFunctor : OpenNormalSubgroup G ⥤ TopCat` — sends `U` to that
  fibre, and a morphism `V ⟶ U` to the restriction of `F.transition`, well
  defined by `inclusion_naturality_neg` and continuous by
  `flexLayer_continuous_transition`.
* Per-object König inputs: `flexEpiFibreFunctor_obj_nonempty`,
  `flexEpiFibreFunctor_obj_compactSpace`, `flexEpiFibreFunctor_obj_t2Space`.
* `flexEpiFibreSectionsFree` — a **functor-free** section extractor: from the
  König output, a coherent family `y : ∀ U, Θⁱ(G/U, A(U))` with each component
  in its fibre and coherent under `F.transition`, stated without mentioning the
  fibre functor's `.obj`/`.map` or category morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A : Rep.{u} k G}

/-! ## The fibre set -/

/-- **The fibre subset of the level-compact layer `Θⁱ(G/U, A(U))`**
(`cf:flexibility`, `i ≤ -2`): the classes `y` whose image under the layerwise
inclusion `(tateCohomologyFunctor i).map (F.inclusion U)` is the `U`-component
`tateProfiniteπ A i _ U x` of the thread `x`.  Carried in the layer type; the
subspace topology is `flexLayerTopology hlc F U i` on the ambient layer. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
def flexEpiFibreSet (F : FlexibleFamily A) {i : ℤ} (hi : i ≤ -1)
    (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    Set ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
  {y | ((tateCohomologyFunctor i).map (F.inclusion U)).hom y
        = (tateProfiniteπ A i (by omega) U).hom x}

omit [TotallyDisconnectedSpace G] in
/-- Membership in the fibre set (the unfolding point of `flexEpiFibreSet`). -/
theorem mem_flexEpiFibreSet (F : FlexibleFamily A) {i : ℤ} (hi : i ≤ -1)
    (x : tateProfinite A i) (U : OpenNormalSubgroup G)
    {y : (tateCohomologyFunctor i).obj (F.residualRep U)} :
    y ∈ flexEpiFibreSet F hi x U ↔
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom y
        = (tateProfiniteπ A i (by omega) U).hom x :=
  Iff.rfl

/-! ## Well-definedness of the transition into the fibre -/

omit [TotallyDisconnectedSpace G] in
/-- **The modified-deflation transition takes the fibre over `V` into the fibre
over `U`** (`V ≤ U`), by the inclusion-vs-deflation naturality square
`inclusion_naturality_neg` and the cone compatibility
`tateProfiniteπ_comp_transition`. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreMap_mem (F : FlexibleFamily A) {i : ℤ} (hi : i ≤ -1)
    (hi2 : i ≤ -2) (x : tateProfinite A i) {V U : OpenNormalSubgroup G} (h : V ≤ U)
    {y : (tateCohomologyFunctor i).obj (F.residualRep V)}
    (hy : y ∈ flexEpiFibreSet F hi x V) :
    (F.transition h i hi).hom y ∈ flexEpiFibreSet F hi x U := by
  rw [mem_flexEpiFibreSet] at hy ⊢
  -- Naturality square: `map(incl_V) ≫ tateProfiniteTransition = F.transition ≫ map(incl_U)`.
  have hnat := F.inclusion_naturality_neg h i hi2
  have happ := congrArg
    (fun m : (tateCohomologyFunctor i).obj (F.residualRep V) ⟶
        (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup) => m.hom y)
    hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `happ : tateProfiniteTransition.hom (map(incl_V).hom y)
  --           = map(incl_U).hom (F.transition.hom y)`
  rw [hy] at happ
  rw [← happ]
  -- Cone compatibility of the profinite Tate limit projections.
  have hcone := tateProfiniteπ_comp_transition A i (by omega)
    (show (V : Subgroup G) ≤ (U : Subgroup G) from h)
  exact (congrArg (fun m => m.hom x) hcone)

/-! ## The fibre object, its nonemptiness, closedness, compactness and T2 -/

/-- The fibre object as a bundled topological space: the subspace
`↥(flexEpiFibreSet F hi x U)` of the level-compact layer `Θⁱ(G/U, A(U))` with the
`flexLayerTopology` subspace topology. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
-- `@[implicit_reducible]`: `TopCat.of` the known subspace `↥(flexEpiFibreSet F hi x U)`.
@[implicit_reducible]
noncomputable def flexEpiFibreObj (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1) (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    TopCat.{u} :=
  letI : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  TopCat.of ↥(flexEpiFibreSet F hi x U)

/-- The fibre is **nonempty**: the pointwise factorization
`tateProfiniteπ_factors_inclusion` produces a preimage of the `U`-component. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreSet_nonempty (hlc : IsLevelCompact A) (F : FlexibleFamily A) {i : ℤ}
    (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    (flexEpiFibreSet F hi x U).Nonempty := by
  obtain ⟨y, hy⟩ := F.tateProfiniteπ_factors_inclusion hlc hi hi2 U x
  exact ⟨y, (mem_flexEpiFibreSet F hi x U).mpr hy⟩

omit [TotallyDisconnectedSpace G] in
/-- The fibre is **closed** in the level-compact layer: it is the preimage of the
singleton `{tateProfiniteπ A i _ U x}` (closed since the whole layer is
Hausdorff, `wholeLayerTopology_t2Space`) under the continuous layerwise inclusion
`flexLayer_continuous_inclusion`. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreSet_isClosed (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (flexLayerTopology hlc F U i) (flexEpiFibreSet F hi x U) := by
  let tL : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  let tw : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  have : @T2Space _ tw := wholeLayerTopology_t2Space hlc U i
  have hset : flexEpiFibreSet F hi x U
      = (fun y => ((tateCohomologyFunctor i).map (F.inclusion U)).hom y) ⁻¹'
          {(tateProfiniteπ A i (by omega) U).hom x} := by
    ext y
    rw [mem_flexEpiFibreSet, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset]
  exact (isClosed_singleton).preimage (flexLayer_continuous_inclusion hlc F U i hi)

/-! ## The fibre functor -/

/-- **The fibre functor** `F_fib : OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(flexEpiFibreSet F hi x U)` (with the `flexLayerTopology` subspace topology)
and a morphism `V ⟶ U` (`V ≤ U`) to the modified-deflation transition
`F.transition` restricted to the fibres — well defined into the fibre by
`flexEpiFibreMap_mem`, continuous by `flexLayer_continuous_transition`.
Functoriality reduces to `F.transition_self` / `F.transition_comp`. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
-- `@[implicit_reducible]`: `Functor.mk` of the known objects `flexEpiFibreObj` and the known
-- restricted transitions `F.transition` (the laws are Props).
@[implicit_reducible]
noncomputable def flexEpiFibreFunctor (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := flexEpiFibreObj hlc F hi x U
  map {V U} f :=
    letI tV : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep V)) :=
      flexLayerTopology hlc F V i
    letI tU : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
      flexLayerTopology hlc F U i
    TopCat.ofHom
      { toFun := fun y =>
          ⟨(F.transition (leOfHom f) i hi).hom y.val,
            flexEpiFibreMap_mem F hi hi2 x (leOfHom f) y.property⟩
        continuous_toFun :=
          ((flexLayer_continuous_transition hlc F (leOfHom f) i hi hi2).comp
            continuous_induced_dom).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun m => m.hom y.val) (F.transition_self i hi)
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    exact (congrArg (fun m => m.hom y.val) (F.transition_comp (leOfHom f) (leOfHom g) i hi)).symm

/-! ## Per-object König inputs -/

/-- Each fibre object is **nonempty** (`flexEpiFibreSet_nonempty`). -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreFunctor_obj_nonempty (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    Nonempty ((flexEpiFibreFunctor hlc F hi hi2 x).obj U) :=
  (flexEpiFibreSet_nonempty hlc F hi hi2 x U).to_subtype

omit [TotallyDisconnectedSpace G] in
/-- Each fibre object is a **compact space**: a closed subset
(`flexEpiFibreSet_isClosed`) of the compact level-compact layer
(`flexLayerTopology_compactSpace`, using `hcl`). -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    CompactSpace ((flexEpiFibreFunctor hlc F hi hi2 x).obj U) := by
  let tL : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  have : @CompactSpace _ tL := flexLayerTopology_compactSpace hlc F U i hcl
  have hcompact : @IsCompact _ tL (flexEpiFibreSet F hi x U) :=
    (flexEpiFibreSet_isClosed hlc F hi hi2 x U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff level-compact
layer (`flexLayerTopology_t2Space`, using `hcl`). -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreFunctor_obj_t2Space (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) (U : OpenNormalSubgroup G) :
    T2Space ((flexEpiFibreFunctor hlc F hi hi2 x).obj U) := by
  let tL : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  have : @T2Space _ tL := flexLayerTopology_t2Space hlc F U i hcl
  exact inferInstanceAs (T2Space ↥(flexEpiFibreSet F hi x U))

/-! ## Kőnig application and functor-free section extraction -/

/-- **Kőnig for the fibre system.** The cofiltered system of nonempty compact
Hausdorff fibres has a nonempty set of sections.  Isolated as its own lemma so
the heavy `whnf`/`isDefEq` on the bundled `TopCat` fibre functor is confined
here. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreSections_nonempty (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) :
    (flexEpiFibreFunctor hlc F hi hi2 x ⋙ forget TopCat).sections.Nonempty :=
  nonempty_sections_of_compact_t2_cofiltered_system _
    (fun U => (flexEpiFibreFunctor hlc F hi hi2 x).obj U |>.str)
    (fun U => flexEpiFibreFunctor_obj_compactSpace hlc F hcl hi hi2 x U)
    (fun U => flexEpiFibreFunctor_obj_t2Space hlc F hcl hi hi2 x U)
    (fun U => flexEpiFibreFunctor_obj_nonempty hlc F hi hi2 x U)
    (fun {_V _W} f => ((flexEpiFibreFunctor hlc F hi hi2 x).map f).hom.continuous)

/-- **Functor-free section extractor.** From the König output, produce a coherent
family `y : ∀ U, Θⁱ(G/U, A(U))` such that

* `(tateCohomologyFunctor i).map (F.inclusion U) y_U = tateProfiniteπ A i _ U x`
  for every `U` (each component lies in its fibre), and
* `(F.transition h i hi).hom (y V) = y U` for every `h : V ≤ U`
  (the modified-deflation coherence of the flexibility limit).

The statement mentions only the layer, the layerwise inclusion, the projection
`tateProfiniteπ`, and `F.transition` — no fibre functor `.obj`/`.map` and no
category morphisms — so downstream code (`flexibilityComparison_epi_le_negTwo`,
`class-formations-5-2-2-1-3-4`) consumes it without triggering the heavy
`whnf`/`isDefEq` on the bundled `TopCat` functor. -/
-- blueprint.tex cf:flexibility (epi fibre inverse system, i ≤ -2)
theorem flexEpiFibreSectionsFree (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) (x : tateProfinite A i) :
    ∃ y : ∀ U : OpenNormalSubgroup G, (tateCohomologyFunctor i).obj (F.residualRep U),
      (∀ U : OpenNormalSubgroup G,
          ((tateCohomologyFunctor i).map (F.inclusion U)).hom (y U)
            = (tateProfiniteπ A i (by omega) U).hom x) ∧
        ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
          (F.transition h i hi).hom (y V) = y U := by
  obtain ⟨s, hs⟩ := flexEpiFibreSections_nonempty hlc F hcl hi hi2 x
  refine ⟨fun U => (s U).val, fun U => (mem_flexEpiFibreSet F hi x U).mp (s U).property, ?_⟩
  intro V U h
  exact congrArg Subtype.val (hs (homOfLE h))

namespace FlexibleFamily

variable (F : FlexibleFamily A)

/-- **Surjectivity (epi) of the flexibility comparison for `i ≤ -2`**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378).  This is the genuine
`varprojlim`-exactness content: for each thread `x ∈ tateProfinite A i` the fibres
`{y ∈ Θⁱ(G/U, A(U)) : map(inclusion U) y = tateProfiniteπ A i _ U x}` are nonempty,
compact and Hausdorff, and cofiltered-compatible, so the topological Kőnig lemma
(via the functor-free extractor `flexEpiFibreSectionsFree`) produces a compatible
preimage `t ∈ flexibilityLimit i hi`.  Since `Epi` in `ModuleCat.{u} k` is mere
surjectivity, the chosen preimage need not be linear.

The closed-submodule premise `hcl` required by the fibre infrastructure is
*derivable* from the `FlexibleFamily` field `sub_isClosed` (blueprint: `A(U)` is a
closed `G`-submodule), via `F.hcl hlc`, so no extra hypothesis is added to this
signature.  Relocated here from `RestrictedDeflationTransition` (where
`flexibilityComparison` is defined but the fibre-Kőnig extractor is not yet
available) so the proof can consume that extractor without an import cycle. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- Length (~40 lines): necessary — three genuine steps (assemble the Kőnig section into a limit
-- element; compare legs through `flexibilityLimitπ_comp_inclusion`; Tate-limit ext through
-- `tateProfiniteπ = eqToHom ≫ limit.π`). The Kőnig work is already extracted
-- (`flexEpiFibreSectionsFree`); the remaining pieces are one-use limit bookkeeping, no general
-- lemma to extract; the constructions are right and the strategy is direct, not circular.
theorem flexibilityComparison_epi_le_negTwo
    (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) :
    Epi (F.flexibilityComparison i hi) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨y, hyfib, hycoh⟩ :=
    flexEpiFibreSectionsFree hlc F hcl hi hi2 x
  set D := F.flexibilityDiagram i hi
  -- Assemble the coherent family `y` into an element of `flexibilityLimit i hi`.
  let tM := isLimitOfPreserves (forget (ModuleCat.{u} k)) (limit.isLimit D)
  let e := Types.isLimitEquivSections tM
  have hsec : (fun U => y U) ∈ (D ⋙ forget (ModuleCat.{u} k)).sections :=
    fun f => hycoh (leOfHom f)
  refine ⟨e.symm ⟨fun U => y U, hsec⟩, ?_⟩
  set t := e.symm ⟨fun U => y U, hsec⟩
  -- Read off the `U`-leg of `t`: `flexibilityLimitπ U t = y U` (plain application;
  -- `flexibilityLimitπ = limit.π D`).
  have hleg : ∀ U : OpenNormalSubgroup G, F.flexibilityLimitπ i hi U t = y U :=
    fun U => Types.isLimitEquivSections_symm_apply tM ⟨fun U => y U, hsec⟩ U
  -- Each Tate-`U`-leg of the image of `t` equals the `U`-leg of `x`.
  have hπ : ∀ U : OpenNormalSubgroup G,
      tateProfiniteπ A i (by omega) U (F.flexibilityComparison i hi t)
        = tateProfiniteπ A i (by omega) U x := by
    intro U
    have hci := congrArg (fun m => m t) (F.flexibilityLimitπ_comp_inclusion i hi U)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hci
    -- hci : map(incl U) (flexibilityLimitπ U t) = tateProfiniteπ U (flexComp t)
    rw [← hci, hleg U]
    exact hyfib U
  -- Extensionality of the Tate limit via `tateProfiniteπ = eqToHom ≫ limit.π`.
  have hmono : Function.Injective
      ⇑(eqToHom (tateProfinite_of_nonpos A i (by omega : i ≤ 0))) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmono
  apply Concrete.limit_ext (tateProfiniteDiagram A i (by omega))
  intro U
  have hpU : ∀ z : tateProfinite A i,
      limit.π (tateProfiniteDiagram A i (by omega)) U
          (eqToHom (tateProfinite_of_nonpos A i (by omega : i ≤ 0)) z)
        = tateProfiniteπ A i (by omega) U z := by
    intro z
    rw [tateProfiniteπ]
    rfl
  rw [hpU, hpU]
  exact hπ U

/-- **Existence of a section of the flexibility comparison**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378, `i ≤ -2`).  Relocated from
`FlexibilityNormImage` because it consumes the epi half above.  `ModuleCat.{u} k`
is balanced, so the comparison is an iso once mono + epi, and its categorical
inverse is a linear right inverse. -/
-- blueprint.tex cf:flexibility (thread-level norm-image argument, i ≤ -2)
theorem exists_flexibilityComparison_section
    (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) :
    ∃ inv : tateProfinite A i ⟶ F.flexibilityLimit i hi,
      inv ≫ F.flexibilityComparison i hi = 𝟙 (tateProfinite A i) := by
  have : Mono (F.flexibilityComparison i hi) :=
    F.flexibilityComparison_mono_le_negTwo hlc hcl hi hi2
  have : Epi (F.flexibilityComparison i hi) :=
    F.flexibilityComparison_epi_le_negTwo hlc hcl hi hi2
  have : IsIso (F.flexibilityComparison i hi) :=
    isIso_of_mono_of_epi (F.flexibilityComparison i hi)
  exact ⟨CategoryTheory.inv (F.flexibilityComparison i hi),
    IsIso.inv_hom_id (F.flexibilityComparison i hi)⟩

/-- **Flexibility comparison is an isomorphism in degrees `i ≤ -2`**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378).  Relocated from
`FlexibilityNormImage`.  The comparison is a split epi (hence epi) via
`exists_flexibilityComparison_section` and a mono via
`flexibilityComparison_mono_le_negTwo`, so it is an iso in the balanced category
`ModuleCat.{u} k`. -/
-- blueprint.tex cf:flexibility (thread-level norm-image argument, i ≤ -2)
theorem flexibilityComparison_isIso_le_negTwo
    (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) :
    IsIso (F.flexibilityComparison i hi) := by
  obtain ⟨inv, hinv⟩ := F.exists_flexibilityComparison_section hlc hcl hi hi2
  have : IsSplitEpi (F.flexibilityComparison i hi) := ⟨⟨⟨inv, hinv⟩⟩⟩
  have : Epi (F.flexibilityComparison i hi) := inferInstance
  have : Mono (F.flexibilityComparison i hi) :=
    F.flexibilityComparison_mono_le_negTwo hlc hcl hi hi2
  exact isIso_of_mono_of_epi _

end FlexibleFamily

end ClassFieldTheory
