/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Part 7: the `H`-side finite-layer colimit (`profinite-cohom:functor-limit` clause (b), step 1)

For a **closed** subgroup `H ⊆ G` of a profinite group and a discrete `G`-module
`A`, this module identifies the continuous cohomology of the restricted module
`Rep.res H.subtype A` as the filtered colimit over the open normal subgroups
`U ⊴ G` of the finite layers `Hⁿ(H/(H∩U), A^{H∩U})`:

> `Hⁿ(H, A) = varinjlim_U Hⁿ(H/(H∩U), A^{H∩U})`,
>
> -- blueprint.tex profinite-cohom:functor-limit clause (b)

The point is that the intersections `H ∩ U = U.subgroupOf H` (over open normal
`U ⊴ G`) are **cofinal** among *all* open normal subgroups of `H`: they form a
neighbourhood basis of `1` in `H`. Hence the `H`-side finite-layer cocone
(`profinite-cohom:colim` — clause (a) — applied to `Rep.res H.subtype A`, indexed
by the open normal subgroups of `H`) may be *reindexed* along the cofinal functor
`U ↦ U.subgroupOf H` without changing its colimit.

## Main definitions

* `ContinuousCohomology.restrictionONS H U` — the open normal subgroup
  `H ∩ U = U.subgroupOf H` of `H`, for an open normal `U ⊴ G`.
* `ContinuousCohomology.restrictionIndexFunctor H` — the reindexing functor
  `(OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ`, `U ↦ U.subgroupOf H`.

## Main results

* `ContinuousCohomology.exists_subgroupOf_le` — **cofinality**: for every open
  normal `V ⊴ H` there is an open normal `U ⊴ G` with `U.subgroupOf H ≤ V`.
* `ContinuousCohomology.restrictionIndexFunctor_final` — the reindexing
  functor is `CategoryTheory.Functor.Final` (a direct consequence of cofinality,
  the coequalizer clause being automatic in a poset).
* `ContinuousCohomology.isColimit_whisker_finiteLayerCocone` — the H-side
  colimit identification: the reindexed cocone
  `(finiteLayerCocone (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H)`
  is a colimit cocone, i.e.
  `Hⁿ(H, Rep.res H.subtype A) = varinjlim_U Hⁿ(H/(H∩U), A^{H∩U})`.

## Reuse

The cofinality uses `IsTopologicalGroup.exist_openNormalSubgroup_sub_open_nhds_of_one`
(`Mathlib/Topology/Algebra/ClopenNhdofOne.lean`); the reindexing uses
`CategoryTheory.Functor.final_of_exists_of_isFiltered`
(`Mathlib/CategoryTheory/Filtered/Final.lean`) and
`CategoryTheory.Functor.Final.isColimitWhiskerEquiv`
(`Mathlib/CategoryTheory/Limits/Final.lean`). The finite-layer cocone
`finiteLayerCocone` and its colimit property `isColimit_finiteLayerCocone` are
from `CFT/ProfiniteCohomology/Colimit.lean` (clause (a)).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section Index

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The open normal subgroup `H ∩ U = U.subgroupOf H` of a subgroup `H ⊆ G`,
for an open normal subgroup `U ⊴ G`. It is open because `H.subtype` is continuous
and normal because `U` is. These intersections are cofinal among all open normal
subgroups of `H` (`exists_subgroupOf_le`).

`@[implicit_reducible]`: a transparent wrapper — the `OpenNormalSubgroup` structure on
`(U : Subgroup G).subgroupOf H`, the openness and normality fields being proofs; consumers read
membership in `restrictionONS H U` as membership in `U.subgroupOf H` without a seam. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (the layers `H ∩ U`)
@[implicit_reducible]
def restrictionONS (H : Subgroup G) (U : OpenNormalSubgroup G) : OpenNormalSubgroup H where
  toSubgroup := (U : Subgroup G).subgroupOf H
  isOpen' := by
    change IsOpen ((U : Subgroup G).subgroupOf H : Set H)
    rw [Subgroup.coe_subgroupOf]
    exact U.isOpen'.preimage continuous_subtype_val
  isNormal' := (U.isNormal').subgroupOf H

@[simp]
theorem restrictionONS_toSubgroup (H : Subgroup G) (U : OpenNormalSubgroup G) :
    (restrictionONS H U : Subgroup H) = (U : Subgroup G).subgroupOf H := rfl

/-- `restrictionONS H` is monotone in `U`. -/
theorem restrictionONS_mono (H : Subgroup G) : Monotone (restrictionONS H) := by
  intro U V h
  rw [← SetLike.coe_subset_coe] at h
  intro x hx
  have hxU : (x : G) ∈ (U : Set G) := Subgroup.mem_subgroupOf.mp hx
  exact Subgroup.mem_subgroupOf.mpr (h hxU)

/-- The reindexing functor `(OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ`
sending an open normal `U ⊴ G` to `H ∩ U = U.subgroupOf H`. Pulling the H-side
finite-layer system back along this cofinal functor produces the system indexed
by `U ⊴ G` appearing in clause (b).

`@[implicit_reducible]`: a transparent wrapper — the opposite of the monotone-map functor of
`restrictionONS_mono H`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (reindexing `U ↦ H∩U`)
@[implicit_reducible]
def restrictionIndexFunctor (H : Subgroup G) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ :=
  (restrictionONS_mono H).functor.op

end Index

section Cofinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (H : Subgroup G)

/-- **Cofinality of the intersections `H ∩ U`** (`profinite-cohom:functor-limit`
clause (b)). For a profinite group `G` and any subgroup `H`, the open normal
subgroups `U.subgroupOf H = H ∩ U` (over open normal `U ⊴ G`) are cofinal among
all open normal subgroups of `H`: every open normal `V ⊴ H` contains some
`U.subgroupOf H`. Proof: `V` is an open neighbourhood of `1` in the subspace
topology on `H`, hence `V = H ∩ W` for an open neighbourhood `W ∋ 1` in `G`;
profiniteness of `G` gives an open normal `U ⊴ G` with `U ⊆ W`, whence
`U.subgroupOf H ⊆ H ∩ W = V`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (the `H∩U` are cofinal in `H`)
theorem exists_subgroupOf_le (V : OpenNormalSubgroup H) :
    ∃ U : OpenNormalSubgroup G, restrictionONS H U ≤ V := by
  -- `V` is open in the subspace topology, so `V = Subtype.val ⁻¹' W` for `W` open in `G`.
  obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp V.isOpen'
  have einW : (1 : G) ∈ W := by
    have h1 : (1 : H) ∈ Subtype.val ⁻¹' W := by rw [hWV]; simp
    simpa using h1
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen einW
  refine ⟨U, fun x hx => ?_⟩
  -- `x ∈ H`, `(x : G) ∈ U ⊆ W`, so `x ∈ Subtype.val ⁻¹' W = V`.
  have hxU : (x : G) ∈ (U : Set G) := Subgroup.mem_subgroupOf.mp hx
  have hxW : (x : H) ∈ Subtype.val ⁻¹' W := hU hxU
  rw [hWV] at hxW
  exact hxW

end Cofinal

section Colimit

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep k G) (H : Subgroup G)

/-- The reindexing functor `U ↦ H ∩ U` is **final** (`profinite-cohom:functor-limit`
clause (b)): this is exactly the cofinality `exists_subgroupOf_le` — the second
(coequalizer) clause of the filtered-final criterion is automatic because a
preorder category has subsingleton hom-sets. Finality is what lets us reindex the
H-side finite-layer colimit along `U ⊴ G`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`{H∩U}` cofinal ⇒ reindex the colimit)
instance restrictionIndexFunctor_final : (restrictionIndexFunctor H).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · rintro ⟨V⟩
    obtain ⟨U, hUV⟩ := exists_subgroupOf_le H V
    exact ⟨Opposite.op U, ⟨(homOfLE hUV).op⟩⟩
  · intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Discreteness is preserved by restriction along `H.subtype`: if `A` is a
discrete `G`-module then `Rep.res H.subtype A` is a discrete `H`-module, because
the stabiliser in `H` of an element is the preimage under the (continuous)
inclusion `H ↪ G` of its stabiliser in `G`. -/
-- blueprint.tex sec:profinite-cohom (restriction of discrete modules is discrete)
theorem isDiscrete_res (hA : IsDiscrete A) : IsDiscrete (Rep.res H.subtype A) := by
  intro a
  have : {g : H | (Rep.res H.subtype A).ρ g a = a}
      = Subtype.val ⁻¹' {g : G | A.ρ g a = a} := by
    ext g; rfl
  rw [this]
  exact (hA a).preimage continuous_subtype_val

/-- **Profinite structure on a closed subgroup + the `H`-level finite-layer
colimit** (`profinite-cohom:functor-limit` clause (b), step 1; prerequisite for
`triviality-2-3-2-2`). For a **closed** subgroup `H ⊆ G` of a profinite group
`G`, the subtype `↥H` is again profinite: `IsTopologicalGroup ↥H` and
`TotallyDisconnectedSpace ↥H` are inherited (Mathlib instances on subgroups /
subtypes), and `CompactSpace ↥H` follows from closedness via
`isCompact_iff_compactSpace` and `IsClosed.isCompact`. Applying
`isColimit_finiteLayerCocone` (clause (a)) directly to the profinite group `↥H`
and the discrete module `Rep.res H.subtype A` (discrete by `isDiscrete_res`)
exhibits

  `Hⁿ_cont(H, res A) = varinjlim_{V ⊴ H} Hⁿ_cont(H/V, (res A)^V)`,

the filtered colimit over the open normal subgroups `V ⊴ H` themselves (as
opposed to the reindexed system `{H∩U}` over `U ⊴ G` of
`isColimit_whisker_finiteLayerCocone`). -/
-- blueprint.tex profinite-cohom:colim / prop:colim-finite (colimit at the closed subgroup `H`)
theorem isColimit_finiteLayerCocone_res (hHc : IsClosed (H : Set G)) (hA : IsDiscrete A)
    (n : ℕ) :
    Nonempty (IsColimit (finiteLayerCocone (Rep.res H.subtype A) n)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact isColimit_finiteLayerCocone (Rep.res H.subtype A) (isDiscrete_res A H hA) n

/-- **H-side colimit identification** (`profinite-cohom:functor-limit` clause (b),
step 1). For a **closed** subgroup `H ⊆ G` of a profinite group and a discrete
`G`-module `A`, the finite-layer cocone for `Rep.res H.subtype A`, reindexed along
the cofinal functor `U ↦ H ∩ U`, is a colimit cocone; i.e.
`Hⁿ(H, Rep.res H.subtype A) = varinjlim_U Hⁿ(H/(H∩U), A^{H∩U})`.

The apex is `Hⁿ(H, Rep.res H.subtype A)` and the `U`-th coprojection is the
canonical inflation `canonicalInf (Rep.res H.subtype A) (U.subgroupOf H) n`. This
is `isColimit_finiteLayerCocone` (clause (a)) for the profinite group `H`,
transported through finality of the reindexing functor. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`Hⁿ(H,A) = varinjlim_U Hⁿ(H/(H∩U),A^{H∩U})`)
theorem isColimit_whisker_finiteLayerCocone (hHc : IsClosed (H : Set G)) (hA : IsDiscrete A)
    (n : ℕ) :
    Nonempty (IsColimit ((finiteLayerCocone (Rep.res H.subtype A) n).whisker
      (restrictionIndexFunctor H))) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact (isColimit_finiteLayerCocone (Rep.res H.subtype A) (isDiscrete_res A H hA) n).map
    (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H) _).symm

end Colimit

end ContinuousCohomology
