/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels


/-!
# Part 7: continuous cohomology of a subgroup-of-a-subgroup

Reusable transport helper, factored out of `triviality-2-2-2` (the backward
direction of `triviality:sylow`(1)).

For a topological group `G`, a subgroup `H : Subgroup G`, and a subgroup
`S : Subgroup ↥H`, the two "copies" of `S` — as an abstract topological group
`↥S ⊆ ↥H ⊆ G` and as the image subgroup `S.map H.subtype : Subgroup G`,
`↥(S.map H.subtype) ⊆ G` — are the *same* topological group with the *same*
restricted coefficient. This module records that identification for continuous
cohomology, so a vanishing statement proved for one copy transfers to the other.

The underlying group iso is `Subgroup.equivMapOfInjective S H.subtype
H.subtype_injective`, promoted to a `ContinuousMulEquiv` (both directions are
(co)restrictions of `Subtype.val`, hence continuous). The coefficient iso is the
identity on the underlying discrete module: for `s : ↥S` the value of `s` in `G`
is `((s : ↥H) : G)`, which is exactly the value of its image under the group iso,
so the two restricted actions agree definitionally.

## Main results

* `ContinuousCohomology.subgroupMapContinuousMulEquiv` — the group iso
  `↥S ≃ₜ* ↥(S.map H.subtype)`.
* `ContinuousCohomology.continuousCohomology_res_subgroupMap_iso` — the induced
  isomorphism of continuous cohomologies of the two copies.
* `ContinuousCohomology.isZero_continuousCohomology_res_subgroupOf_iff` — the
  `IsZero` biconditional consumed by `triviality-2-2-2-2`.

## Reuse

* `ContinuousCohomology.continuousCohomologyTransport` /
  `continuousCohomologyResNatIso` (`ContinuousCohomologyTransport.lean`).
* `Subgroup.equivMapOfInjective`, `Subgroup.subtype`, `ContinuousMulEquiv`.

Statements follow Mathlib's `TopRep` / object-level `continuousCohomology n X` API
(Mathlib #41144; `tasks/sources/CONTCOHOM_TOPREP.md` §2): the coefficient iso lives in
`TopRep k ↥S` and restricts along `contHom (subgroupMapContinuousMulEquiv H S)`, the shape
`continuousCohomologyTransport` takes.

No closedness hypothesis is needed: continuous cohomology `continuousCohomology
n X` requires only `[Group G] [TopologicalSpace G] [IsTopologicalGroup G]`, and
the group iso is a homeomorphism regardless of whether `S` is closed. The
deliverable's `IsClosed (S : Set ↥H)` witness is therefore omitted as
unnecessary (the resulting lemma is strictly more general).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The subgroup-of-a-subgroup group iso as a `ContinuousMulEquiv`.** For a
subgroup `H : Subgroup G` and a subgroup `S : Subgroup ↥H`, the second-copy iso
`Subgroup.equivMapOfInjective S H.subtype H.subtype_injective : ↥S ≃* ↥(S.map
H.subtype)` is a homeomorphism: its forward map sends `s` to the element of `G`
`((s : ↥H) : G)` (a corestriction of `Subtype.val ∘ Subtype.val`, continuous),
and its inverse is the corestriction of `Subtype.val` back through `↥H` into
`↥S`. -/
-- blueprint.tex sec:profinite-cohom (a subgroup of `H` and its image in `G` are the same
-- topological group)
noncomputable def subgroupMapContinuousMulEquiv (H : Subgroup G) (S : Subgroup ↥H) :
    ↥S ≃ₜ* ↥(S.map H.subtype) :=
  { Subgroup.equivMapOfInjective S H.subtype H.subtype_injective with
    continuous_toFun := by
      apply continuous_induced_rng.2
      refine (continuous_subtype_val.comp continuous_subtype_val).congr (fun s => ?_)
      exact (Subgroup.coe_equivMapOfInjective_apply S H.subtype H.subtype_injective s).symm
    continuous_invFun := by
      apply continuous_induced_rng.2
      apply continuous_induced_rng.2
      refine continuous_subtype_val.congr (fun q => ?_)
      have hq := Subgroup.coe_equivMapOfInjective_apply S H.subtype H.subtype_injective
        ((Subgroup.equivMapOfInjective S H.subtype H.subtype_injective).symm q)
      rw [MulEquiv.apply_symm_apply] at hq
      exact hq }

/-- The coefficient compatibility iso for `subgroupMapContinuousMulEquiv`: the
discrete model of the twice-restricted coefficient on `↥S` agrees with the
restriction (along the group iso) of the discrete model of the once-restricted
coefficient on `↥(S.map H.subtype)`. Both underlying modules are `A` with the
discrete topology, and for `s : ↥S` the two actions coincide because
`((φ s : G)) = ((s : ↥H) : G)` definitionally — so the two objects of `TopRep k ↥S` are
definitionally equal and the iso is `Iso.refl`. -/
-- blueprint.tex sec:profinite-cohom (the coefficient is the same discrete module on both copies)
noncomputable def discreteModelResSubgroupMapIso (A : Rep.{u} k G) (H : Subgroup G)
    (S : Subgroup ↥H) :
    discreteModel (Rep.res S.subtype (Rep.res H.subtype A)) ≅
      TopRep.res ((contHom (subgroupMapContinuousMulEquiv H S) : ↥S →ₜ* ↥(S.map H.subtype)) :
          ↥S →* ↥(S.map H.subtype))
        (discreteModel (Rep.res (S.map H.subtype).subtype A)) :=
  Iso.refl _

/-- **Continuous cohomology of the two copies of `S` agree.** For a subgroup
`H : Subgroup G`, a subgroup `S : Subgroup ↥H`, `A : Rep k G` and `n : ℕ`, the
`n`-th continuous cohomology of the discrete model of the twice-restricted
coefficient on `↥S` is isomorphic to that of the once-restricted coefficient on
the image subgroup `↥(S.map H.subtype)`. -/
-- blueprint.tex sec:profinite-cohom (Hⁿ_cont depends only on the image subgroup of `G`)
noncomputable def continuousCohomology_res_subgroupMap_iso (A : Rep.{u} k G) (H : Subgroup G)
    (S : Subgroup ↥H) (n : ℕ) :
    continuousCohomology n (discreteModel (Rep.res S.subtype (Rep.res H.subtype A))) ≅
      continuousCohomology n (discreteModel (Rep.res (S.map H.subtype).subtype A)) :=
  continuousCohomologyTransport (subgroupMapContinuousMulEquiv H S) n
    (discreteModelResSubgroupMapIso A H S)

/-- **Vanishing of `Hⁿ_cont` depends only on the image subgroup of `G`**
(the deliverable of `triviality-2-2-2-1`). For `H : Subgroup G`, `S : Subgroup ↥H`,
`A : Rep k G` and `n : ℕ`, the `n`-th continuous cohomology of the discrete model
of the twice-restricted coefficient on `↥S` vanishes iff the same holds for the
once-restricted coefficient on the image subgroup `↥(S.map H.subtype)`.

No closedness hypothesis is required (see the module docstring). -/
-- blueprint.tex triviality:sylow (1), backward direction (transport helper)
theorem isZero_continuousCohomology_res_subgroupOf_iff (A : Rep.{u} k G) (H : Subgroup G)
    (S : Subgroup ↥H) (n : ℕ) :
    IsZero (continuousCohomology n (discreteModel (Rep.res S.subtype (Rep.res H.subtype A)))) ↔
      IsZero (continuousCohomology n (discreteModel (Rep.res (S.map H.subtype).subtype A))) :=
  (continuousCohomology_res_subgroupMap_iso A H S n).isZero_iff

end ContinuousCohomology
