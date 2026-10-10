/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: the deflation ↔ norm-transition bridge (crux prerequisite)

For `A : Rep k G` (level-compact) and `V ≤ U` open normal, the degree-`(≤ -2)`
restricted deflation clause (`\label{cf:flexibility}` /
`\label{profinite-cohom:deflation}` clause (i)) is assembled over the layer
`B := Rep.quotientToInvariants A V` with the finite normal subgroup `Q := quotOfQuot V U ⊆ G/V`.
Its coefficient norm is `ContinuousCohomology.normEndo B Q`, whereas the
restricted-deflation compatibility hypothesis is phrased with the Part-9 layer
norm-transition map `ClassFieldTheory.layerNormTransition`
(blueprint's `N_{U/V}`).

This module provides the **norm-membership bridge** identifying the two on
underlying vectors:

  `(normEndo (Rep.quotientToInvariants A V) (quotOfQuot V U) v : A)`
  `  = (layerNormTransition h v : A)`,

both being the finite sum `∑_{σ ∈ U/V} σ · v`.  This converts the norm-transition
compatibility `(S_V).map (layerNormTransition h) ≤ S_U` into the
image-lands-in-`S_U` obligation for the restricted `coeffNorm`.

## Reconciling the two index frameworks

The two sides sum over different (but canonically isomorphic) index sets:

* `layerNormTransition_coe_sum` (`UniversalNormLimits`) sums over
  `U ⧸ V.subgroupOf U`, via `Representation.norm (resQuotRep A V U)`;
* `normEndo` sums over `↥(quotOfQuot V U) ⊆ G/V`.

They agree through `TateCohomology.quotEquivQuotOfQuot V U :
U ⧸ V.subgroupOf U ≃* ↥(quotOfQuot V U)` (Noether's first isomorphism theorem),
mirroring the finite-group `normEndo_layer_coe` in
`CFT/ProfiniteCohomology/Deflation.lean`.  This is the topological/level-compact
counterpart of that (`[Finite G]`-only) lemma, phrased for
`OpenNormalSubgroup G` so that the assembly child can `rw` with it directly.

## Note on placement

The originating task requested this lemma "in `Deflation.lean`", but
`layerNormTransition` lives in `ClassFormations` (which imports
`ProfiniteCohomology`); placing a lemma mentioning it inside `Deflation.lean`
would create a cyclic import.  It therefore lives here, in `ClassFormations`,
where both `normEndo` (via `Tate → Deflation`) and `layerNormTransition` are in
scope.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Deflation ↔ norm-transition bridge** (crux prerequisite of the restricted
degrees-`(≤ -2)` deflation clause, blueprint `\label{cf:flexibility}` /
`\label{profinite-cohom:deflation}` clause (i)).

On underlying vectors, the layer deflation norm endomorphism
`ContinuousCohomology.normEndo (Rep.quotientToInvariants A V) (quotOfQuot V U)` agrees with the
Part-9 layer norm transition `layerNormTransition h` (blueprint's `N_{U/V}`); both
are the finite sum `∑_{σ ∈ U/V} σ · v`.

The two sides are indexed differently — `normEndo` over `↥(quotOfQuot V U) ⊆ G/V`,
`layerNormTransition` over `U ⧸ V.subgroupOf U` — and are matched by the group
identification `TateCohomology.quotEquivQuotOfQuot V U` (Noether's first isomorphism
theorem), transporting each coset class to the action of a coset representative
`(Quotient.out s : U) : G` on `v`. -/
-- blueprint.tex profinite-cohom:def-comp-def / cf:universal-norms
-- (layer deflation norm = norm transition `N_{U/V}` on underlying vectors)
theorem normEndo_quotOfQuot_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
    (v : (Rep.quotientToInvariants A V.toSubgroup).V) :
    (((normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup) v)
        : (Rep.quotientToInvariants A V.toSubgroup).V) : A)
      = ((layerNormTransition (A := A) h v : Rep.quotientToInvariants A U.toSubgroup) : A) := by
  classical
  let : Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
    Fintype.ofFinite _
  -- Expand the transition norm as a sum over `U ⧸ V.subgroupOf U`.
  rw [layerNormTransition_coe_sum, normEndo_apply, AddSubmonoidClass.coe_finsetSum]
  -- Reindex the `↥(quotOfQuot V U)`-sum by the group identification
  -- `quotEquivQuotOfQuot V U : U ⧸ V.subgroupOf U ≃* ↥(quotOfQuot V U)`.
  refine (Fintype.sum_bijective
    (quotEquivQuotOfQuot V.toSubgroup U.toSubgroup)
    (quotEquivQuotOfQuot V.toSubgroup U.toSubgroup).bijective
    (fun s => A.ρ ((Quotient.out s : U.toSubgroup) : G) (v : A))
    (fun τ => (((Rep.quotientToInvariants A V.toSubgroup).ρ
        ((τ : quotOfQuot V.toSubgroup U.toSubgroup) : G ⧸ V.toSubgroup)) v : A))
    (fun s => ?_)).symm
  -- Termwise: the class of `[out s]` under the iso lands on `[out s]` in `G/V`.
  have hmk : ((quotEquivQuotOfQuot V.toSubgroup U.toSubgroup s
        : quotOfQuot V.toSubgroup U.toSubgroup) : G ⧸ V.toSubgroup)
      = (((Quotient.out s : U.toSubgroup) : G) : G ⧸ V.toSubgroup) := by
    conv_lhs => rw [← Quotient.out_eq' s]
    exact quotEquivQuotOfQuot_coe_mk V.toSubgroup U.toSubgroup (Quotient.out s)
  rw [hmk, fixedRep_ρ_mk_coe]

end ClassFieldTheory
