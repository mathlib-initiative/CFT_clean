/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Cofinality of `{H ∩ U}` in the open normal subgroups of a closed subgroup

For a profinite group `G` and a (closed) subgroup `H ⊆ G`, the reindexing
`U ↦ H ∩ U` (for `U` an open normal subgroup of `G`) lands in the open normal
subgroups of `↥H` and is **cofinal** there: every open normal subgroup
`V ⊴ ↥H` contains some `H ∩ U`. Concretely, `V` is open in the subspace topology
of `↥H`, so `V = Subtype.val ⁻¹' W` for an open `W ∋ 1` in `G`; profiniteness of
`G` supplies an open normal `U ⊴ G` with `(U : Set G) ⊆ W`, whence `H ∩ U ≤ V`.

This is a prerequisite for transporting the finite-layer colimit description of
continuous cohomology (`isColimit_finiteLayerCocone`) from `G` to the closed
subgroup `H`.

## Main declarations

* `ContinuousCohomology.closedSubgroupReindex` — the monotone map
  `U ↦ H ∩ U : OpenNormalSubgroup G → OpenNormalSubgroup ↥H`.
* `ContinuousCohomology.closedSubgroupReindexFunctor` — the induced functor
  `κ : (OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup ↥H)ᵒᵖ`.
* `ContinuousCohomology.exists_reindex_le` — the key cofinality input:
  every open normal `V ⊴ ↥H` contains some `H ∩ U`.
* `ContinuousCohomology.closedSubgroupReindexFunctor_final` — `κ` is
  `CategoryTheory.Functor.Final`.

-- blueprint.tex triviality:sylow (clause (2) proof) / prop:colim-finite
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (H : Subgroup G)

/-- The intersection `H ∩ U` of a closed subgroup `H` with an open normal
subgroup `U ⊴ G`, as an open normal subgroup of `↥H`. It is `U` pulled back
along the (continuous) inclusion `H.subtype : ↥H →* G`, hence open; and the
pullback of a normal subgroup is normal. -/
@[implicit_reducible]
def closedSubgroupReindexObj (U : OpenNormalSubgroup G) : OpenNormalSubgroup ↥H where
  toOpenSubgroup := U.toOpenSubgroup.comap H.subtype continuous_subtype_val
  isNormal' := U.isNormal'.comap H.subtype

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem mem_closedSubgroupReindexObj {U : OpenNormalSubgroup G} (x : ↥H) :
    x ∈ closedSubgroupReindexObj H U ↔ (x : G) ∈ U := Iff.rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `U ↦ H ∩ U` is monotone. -/
theorem closedSubgroupReindex_monotone :
    Monotone (closedSubgroupReindexObj H) := by
  intro U U' hU x hx
  exact hU hx

/-- The reindexing map `U ↦ H ∩ U` as a monotone function
`OpenNormalSubgroup G → OpenNormalSubgroup ↥H`. -/
@[implicit_reducible]
def closedSubgroupReindex : OpenNormalSubgroup G →o OpenNormalSubgroup ↥H where
  toFun := closedSubgroupReindexObj H
  monotone' := closedSubgroupReindex_monotone H

/-- The reindexing functor `κ : (OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup ↥H)ᵒᵖ`
sending `U ↦ H ∩ U`. This is the opposite of the monotone map
`closedSubgroupReindex`, so that it goes between the *filtered* index categories
used for the finite-layer colimit. -/
@[implicit_reducible]
def closedSubgroupReindexFunctor :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup ↥H)ᵒᵖ :=
  (closedSubgroupReindex H).monotone.functor.op

/-- **Key cofinality input.** For every open normal subgroup `V` of the closed
subgroup `↥H` there is an open normal subgroup `U ⊴ G` with `H ∩ U ≤ V`.

`V` is open in the subspace topology of `↥H`, so `V = Subtype.val ⁻¹' W` for some
open `W` in `G`, with `1 ∈ W` (since `1 ∈ V`). Profiniteness of `G` yields an
open normal `U ⊴ G` with `(U : Set G) ⊆ W`; then `H ∩ U ≤ V`. -/
theorem exists_reindex_le (V : OpenNormalSubgroup ↥H) :
    ∃ U : OpenNormalSubgroup G, closedSubgroupReindexObj H U ≤ V := by
  -- `V` is open in the subspace topology, so its carrier is `Subtype.val ⁻¹' W`.
  obtain ⟨W, hWopen, hWV⟩ :=
    (isOpen_induced_iff).1 (V.toOpenSubgroup.isOpen : IsOpen (V : Set ↥H))
  -- `1 ∈ V`, hence `1 = (1 : ↥H).val ∈ W`.
  have h1W : (1 : G) ∈ W := by
    have hmem : (1 : ↥H) ∈ (V.toOpenSubgroup : Set ↥H) := one_mem _
    rw [← hWV] at hmem
    simpa using hmem
  -- Profinite `G`: an open normal `U ⊴ G` inside `W`.
  obtain ⟨U, hUW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
  refine ⟨U, ?_⟩
  intro x hx
  -- `x ∈ H ∩ U` means `(x : G) ∈ U ⊆ W`, so `x ∈ Subtype.val ⁻¹' W = V`.
  have hxW : (x : G) ∈ W := hUW ((mem_closedSubgroupReindexObj H x).1 hx)
  have hxV : x ∈ (V.toOpenSubgroup : Set ↥H) := by
    rw [← hWV]; exact hxW
  exact hxV

/-- The reindexing functor `κ` is **cofinal** (`Functor.Final`): colimits over the
`H`-indexed open-normal system may be computed over the `G`-indexed reindexing.

The domain `(OpenNormalSubgroup G)ᵒᵖ` is filtered; both index categories are thin
(preorder) categories, so the only content is the cofinality of the object map,
i.e. `exists_reindex_le`. -/
theorem closedSubgroupReindexFunctor_final :
    (closedSubgroupReindexFunctor H).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · -- for every `d = op V`, exhibit `c = op U` and a morphism `d ⟶ κ.obj c`.
    intro d
    obtain ⟨U, hU⟩ := exists_reindex_le H d.unop
    refine ⟨Opposite.op U, ⟨?_⟩⟩
    exact (homOfLE hU).op
  · -- thin categories: any two parallel morphisms are equal.
    intro d c s s'
    exact ⟨c, 𝟙 c, by rw [Subsingleton.elim s s']⟩

end ContinuousCohomology
