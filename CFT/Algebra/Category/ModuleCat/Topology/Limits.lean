/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# For Mathlib: the inverse-limit topology on a limit of compact modules is compact

For a diagram `D : J ⥤ ModuleCat k` whose objects carry compact Hausdorff topologies with
continuous transition maps, the initial topology `⨅ j, induced (limit.π D j) (t j)` on the
categorical limit `limit D` is compact: the projections embed `limit D` as the closed set of
compatible families (the sections of the forgetful diagram, an intersection of equalizers)
in the Tychonoff product `∀ j, D.obj j`.

No Mathlib PR yet; a candidate.  Target: next to `Mathlib/Algebra/Category/ModuleCat/Topology/`.
The topologies are explicit arguments (not instances) because the CFT consumers equip the
objects of their diagrams with non-instance layer topologies.
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Ring k] {J : Type u} [SmallCategory J]

/-- **The inverse-limit topology on a limit of compact Hausdorff modules is compact.**
For `D : J ⥤ ModuleCat k` with compact Hausdorff topologies `t j` on the objects and
continuous transition maps, the topology `⨅ j, induced (limit.π D j) (t j)` on `limit D` is
compact: `x ↦ (fun j => limit.π D j x)` is a closed embedding into the compact product. -/
theorem limit_compactSpace_iInf_induced (D : J ⥤ ModuleCat.{u} k)
    (t : ∀ j, TopologicalSpace (D.obj j)) (hc : ∀ j, @CompactSpace _ (t j))
    (ht2 : ∀ j, @T2Space _ (t j))
    (hmap : ∀ {j j' : J} (f : j ⟶ j'), @Continuous _ _ (t j) (t j') (D.map f).hom) :
    @CompactSpace (limit D : ModuleCat.{u} k)
      (⨅ j, TopologicalSpace.induced ⇑(limit.π D j).hom (t j)) := by
  -- Length (~45 lines): the standard closed-embedding-into-a-compact-product argument; each
  -- block (range = sections, sections = intersection of equalizers, inducing, injective) is a
  -- separate Mathlib fact glued together, nothing further to extract; not circular.
  let tlim : TopologicalSpace (limit D : ModuleCat.{u} k) :=
    ⨅ j, TopologicalSpace.induced ⇑(limit.π D j).hom (t j)
  let tpi : TopologicalSpace (∀ j, D.obj j) := Pi.topologicalSpace
  have hpiCompact : @CompactSpace _ tpi := @Pi.compactSpace J (fun j => D.obj j) t hc
  -- the projection embedding `e`
  let e : ↥(limit D) → ∀ j, D.obj j := fun x j => (limit.π D j).hom x
  -- the underlying-type limit is the sections of the forgetful diagram
  let tM := isLimitOfPreserves (forget (ModuleCat.{u} k)) (limit.isLimit D)
  let eqv := Types.isLimitEquivSections tM
  have hexv : ∀ x, e x = (eqv x : (D ⋙ forget (ModuleCat.{u} k)).sections).val := fun x =>
    funext fun j => (Types.isLimitEquivSections_apply tM j x).symm
  -- `range e` is the closed set of compatible families
  have hrange : Set.range e
      = ⋂ (j : J) (j' : J) (f : j ⟶ j'), {y | (D.map f).hom (y j) = y j'} := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ j j' f
      rw [hexv x]
      exact (eqv x).property f
    · intro hy
      exact ⟨eqv.symm ⟨y, fun f => hy _ _ f⟩, by rw [hexv, Equiv.apply_symm_apply]⟩
  have hclosed : IsClosed (Set.range e) := by
    rw [hrange]
    refine isClosed_iInter fun j => isClosed_iInter fun j' => isClosed_iInter fun f => ?_
    have := ht2 j'
    exact isClosed_eq ((hmap f).comp (continuous_apply j)) (continuous_apply j')
  -- `e` is inducing for the inverse-limit topology
  have hind : tlim = TopologicalSpace.induced e tpi := by
    change (⨅ j, TopologicalSpace.induced ⇑(limit.π D j).hom (t j))
      = TopologicalSpace.induced e (⨅ j, TopologicalSpace.induced (fun y => y j) (t j))
    rw [induced_iInf]
    refine iInf_congr fun j => ?_
    rw [induced_compose (f := e)]
    rfl
  -- `e` is injective (limit extensionality)
  have hinj : Function.Injective e := fun x y hxy =>
    Concrete.limit_ext D x y fun j => congrFun hxy j
  have hce : @Topology.IsClosedEmbedding _ _ tlim tpi e :=
    { toIsEmbedding := { toIsInducing := ⟨hind⟩, injective := hinj }
      isClosed_range := hclosed }
  exact @Topology.IsClosedEmbedding.compactSpace _ _ tlim tpi hpiCompact e hce

end ModuleCat
