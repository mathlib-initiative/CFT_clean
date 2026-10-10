/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreement

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation


/-!
# Part 7 infrastructure: the index kills a finite continuous-cohomology layer

For an open normal subgroup `U ≤ G` the quotient `G ⧸ U` is a **finite discrete**
group, so its continuous cohomology `Hⁿ_cont(G ⧸ U, A^U)` agrees with the
ordinary group cohomology `Hⁿ(G ⧸ U, A^U)`. Consequently the finite-group
annihilation statement `foundations:annihilation` applies to the finite group
`G ⧸ U` (with its trivial open subgroup): the order `#(G ⧸ U) = [G : U]`
annihilates `Hⁿ_cont(G ⧸ U, A^U)` for every `n ≥ 1`.

This is the finite-layer input to the torsion proposition
`profinite-cohom:torsion` (`Torsion.lean`, proof task `profinite-cohom-1-4-1`):
after extracting a preimage `ξ_U` of a class `ξ ∈ Hⁿ_cont(G, A)` in some finite
layer, this lemma provides `[G : U] • ξ_U = 0`, which then inflates to
`[G : U] • ξ = 0`.

> -- blueprint.tex profinite-cohom:torsion (Prop; "Torsion") — finite-layer step

## Status

The **statement** `index_smul_layer_eq_zero` is delivered here faithfully; its
proof is deferred to follow-up children because it rests on the
continuous-vs-ordinary cohomology *agreement* for the finite discrete group
`G ⧸ U`, which is a genuine theory gap (Mathlib itself lists "show that
`continuousCohomology` coincides with `groupCohomology` for discrete groups" as a
TODO in `Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`, and no such
API exists in CFT yet). The two covering children are:

* `profinite-cohom-1-4-1-2-1` — the agreement isomorphism
  `continuousCohomology n ((relInvariantsFunctor k U).obj (discreteModel A)) ≅ groupCohomology
  (Rep.quotientToInvariants A U) n` for the finite discrete group `G ⧸ U`;
* `profinite-cohom-1-4-1-2-2` — transport of `foundations-12`'s sharp
  `#(G ⧸ U) = [G : U]` annihilation of `groupCohomology (Rep.quotientToInvariants A U) n`
  (`n ≥ 1`) across that isomorphism to close `index_smul_layer_eq_zero`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **The index annihilates a finite continuous-cohomology layer**
(`profinite-cohom:torsion`, finite-layer step). For an open normal subgroup
`U ≤ G` (so that `G ⧸ U` is finite) and `n ≥ 1`, the index `[G : U]` annihilates
every class in the continuous cohomology layer
`Hⁿ_cont(G ⧸ U, A^U) =
continuousCohomology n ((relInvariantsFunctor k U).obj (discreteModel A))`.

Since `G ⧸ U` is finite (discrete), this continuous cohomology agrees with the
ordinary `groupCohomology (Rep.quotientToInvariants A U) n` (`layerContAgreementIso`), on
which the finite-group annihilation `foundations:annihilation` gives that the order
`#(G ⧸ U) = [G : U]` kills `Hⁿ` for `n ≥ 1`. -/
-- blueprint.tex profinite-cohom:torsion (Prop; "Torsion") — `[G:U]` kills layer `Hⁿ(G/U,A^U)`
theorem index_smul_layer_eq_zero (A : Rep.{u} k G) (U : OpenNormalSubgroup G)
    {n : ℕ} (hn : 1 ≤ n)
    (ξU : continuousCohomology n
      ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) :
    (U : Subgroup G).index • ξU = 0 := by
  classical
  -- `G ⧸ U` is finite since `U` is an open subgroup of the compact group `G`.
  have : NeZero n := ⟨by omega⟩
  -- Agreement iso (`profinite-cohom-1-4-1-2-1`): transport `ξU` to a class
  -- `η ∈ Hⁿ(G ⧸ U, A^U)` in ordinary group cohomology of the finite quotient.
  set iso := layerContAgreementIso A U n with hisodef
  set η : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n := iso.hom.hom ξU with hη
  -- `#(G ⧸ U)` annihilates `η` (`foundations-12`, sharp `card` form): transport the
  -- `#(G ⧸ U)`-annihilation of Tate cohomology across `Ĥⁿ ≅ Hⁿ` (`n ≥ 1`).
  -- pin `Fintype (G ⧸ U)` to `ofFinite` so the goal's `Fintype.card` matches the
  -- instance baked into `card_smul_tateCohomology` (a higher-priority quotient
  -- `Fintype` instance would otherwise win here and break `assumption`)
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  have hcard : Fintype.card (G ⧸ (U : Subgroup G)) • η = 0 := by
    set tiso := TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (U : Subgroup G)) n with htiso
    have hz := TateCohomology.card_smul_tateCohomology
      (Rep.quotientToInvariants A (U : Subgroup G)) (n : ℤ) (tiso.inv.hom η)
    have hpush := congrArg (fun y => tiso.hom.hom y) hz
    simp only [map_nsmul, map_zero] at hpush
    have hinv : tiso.hom.hom (tiso.inv.hom η) = η := by
      have h := tiso.inv_hom_id
      exact congrArg
        (fun f : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n ⟶
            groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n => f.hom η) h
    rwa [hinv] at hpush
  -- `#(G ⧸ U) = [G : U]`.
  have hci : Fintype.card (G ⧸ (U : Subgroup G)) = (U : Subgroup G).index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  rw [hci] at hcard
  -- Push back through the (linear, hence `nsmul`-preserving) agreement iso:
  -- `iso.hom.hom ([G:U] • ξU) = [G:U] • η = 0`, and `iso.hom.hom` is injective.
  have hlin : iso.hom.hom ((U : Subgroup G).index • ξU) = 0 := by
    rw [map_nsmul, ← hη]; exact hcard
  have hib : iso.inv.hom (iso.hom.hom ((U : Subgroup G).index • ξU))
      = (U : Subgroup G).index • ξU := by
    have h := iso.hom_inv_id
    exact congrArg (fun f => f.hom ((U : Subgroup G).index • ξU)) h
  rw [← hib, hlin, map_zero]

end ContinuousCohomology
