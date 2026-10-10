/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.JointSurjectivity

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAnnihilation

public import Mathlib.GroupTheory.Torsion

/-!
# Part 7: torsion of profinite cohomology

This module states the **torsion** proposition for the continuous cohomology of a
profinite group `G` with discrete coefficients `A`:

> For every `n ≥ 1` the group `Hⁿ(G, A)` is torsion; in fact every class is
> annihilated by the index `[G : U]` of some open normal subgroup `U`. If moreover
> each finite layer `Hⁿ(G ⧸ U, A^U)` is finite, then `Hⁿ(G, A)` is the colimit of
> finite groups, hence torsion.
>
> -- blueprint.tex profinite-cohom:torsion (Prop; "Torsion")

## Proof outline (blueprint)

By the colimit description `profinite-cohom:colim`
(`isColimit_finiteLayerCocone`), any class `ξ ∈ Hⁿ(G, A)` is the image under the
canonical inflation `canonicalInf` of a class `ξ_U ∈ Hⁿ(G ⧸ U, A^U)` for some
open normal `U`. The finite group `G ⧸ U` has order `[G : U]`, so by the
finite-group annihilation statement `foundations:annihilation` (applied to the
trivial open subgroup of `G ⧸ U`) the order `#(G ⧸ U) = [G : U]` kills
`Hⁿ(G ⧸ U, A^U)` for `n ≥ 1`. Hence `[G : U] • ξ_U = 0`, and inflating gives
`[G : U] • ξ = 0`. The supplementary statement is immediate from the colimit
presentation.

The proof consumes the joint surjectivity of the inflation legs
(`exists_layer_continuousInf_eq`, from the colimit description) and the layer
annihilation `index_smul_layer_eq_zero` (from `foundations:annihilation`).

Statements follow Mathlib's object-level continuous cohomology
`continuousCohomology n (discreteModel A)` (Mathlib #41144; see
`tasks/sources/CONTCOHOM_TOPREP.md` §2), and the finite layer `A^U` is
`Rep.quotientToInvariants A U`.

## Scoping (binding)

Note that **no finiteness of `Hⁿ(G, A)` itself is claimed** — the supplementary
statement only exposes `Hⁿ(G, A)` as a colimit of the (assumed finite) layers,
matching the blueprint exactly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
-- `Rep.{u} k G` (universe pinned explicitly): leaving the `Rep` universe as a
-- metavariable makes the `isDefEq` check against `exists_layer_continuousInf_eq`
-- (whose statement fixes `continuousCohomology.{u,u,u}`) blow past the heartbeat
-- limit; pinning it keeps the layer-object defeq syntactic and fast.
  (A : Rep.{u} k G)

/-- **Annihilation by the index** (`profinite-cohom:torsion`, main clause).
For profinite `G`, a discrete `G`-module `A`, and every `n ≥ 1`, each class
`ξ ∈ Hⁿ(G, A)` is annihilated by the index `[G : U]` of some open normal
subgroup `U` of `G`. -/
-- blueprint.tex profinite-cohom:torsion (Prop; "Torsion" — every class killed by some `[G:U]`)
theorem exists_index_smul_eq_zero (hA : IsDiscrete A) {n : ℕ} (hn : 1 ≤ n)
    (ξ : continuousCohomology n (discreteModel A)) :
    ∃ U : OpenNormalSubgroup G, ((U : Subgroup G).index) • ξ = 0 := by
  classical
  -- Joint surjectivity of the inflation legs (`profinite-cohom-1-4-1-1`):
  -- `ξ` is inflated from a class `ξU` in a single finite layer `G ⧸ U`.
  obtain ⟨U, ξU, hξ⟩ := exists_layer_continuousInf_eq A hA n ξ
  -- `[G : U]` kills the finite layer (`profinite-cohom-1-4-1-2`), and inflation
  -- is additive, so it also kills the inflated class.
  refine ⟨U, ?_⟩
  rw [← hξ, ← map_nsmul, index_smul_layer_eq_zero A U hn ξU, map_zero]

/-- **Torsion of profinite cohomology** (`profinite-cohom:torsion`).
For profinite `G`, a discrete `G`-module `A`, and every `n ≥ 1`, the cohomology
group `Hⁿ(G, A)` is torsion: every element has finite additive order. This
follows from `exists_index_smul_eq_zero` together with the positivity of the
index `[G : U]` of an open subgroup of a compact group. -/
-- blueprint.tex profinite-cohom:torsion (Prop; "Torsion" — `Hⁿ(G,A)` is torsion for `n ≥ 1`)
theorem isTorsion_groupCohomology (hA : IsDiscrete A) {n : ℕ} (hn : 1 ≤ n) :
    IsAddTorsion (continuousCohomology n (discreteModel A)) := by
  intro ξ
  -- Every class is killed by the index `[G : U]` of some open normal `U`.
  obtain ⟨U, hU⟩ := exists_index_smul_eq_zero A hA hn ξ
  -- `G ⧸ U` is finite (open subgroup of a compact group), so `[G : U] ≠ 0`.
  have : (U : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hpos : 0 < (U : Subgroup G).index :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hpos, hU⟩

/-- **Supplementary colimit-of-finite-groups statement** (`profinite-cohom:torsion`).
If moreover each finite layer `Hⁿ(G ⧸ U, A^U)` is finite, then `Hⁿ(G, A)` is
exhibited by the inflation cocone `finiteLayerCocone` as the filtered colimit of
these finite groups. (This re-exposes the colimit description
`isColimit_finiteLayerCocone` under the extra finiteness hypothesis; **no
finiteness of `Hⁿ(G, A)` itself is claimed**, matching the blueprint scoping.) -/
-- blueprint.tex profinite-cohom:torsion (Prop; "Torsion" — supplementary colimit-of-finite-groups)
theorem isColimit_finiteLayerCocone_of_layers_finite (hA : IsDiscrete A) {n : ℕ}
    (_hn : 1 ≤ n)
    (_hfin : ∀ U : OpenNormalSubgroup G,
      Finite (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n)) :
    Nonempty (IsColimit (finiteLayerCocone A n)) :=
  isColimit_finiteLayerCocone A hA n

end ContinuousCohomology
