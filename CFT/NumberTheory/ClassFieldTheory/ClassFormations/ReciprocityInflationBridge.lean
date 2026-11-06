/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation

public import CFT.RepresentationTheory.Homological.ContCohomology.Abelianization


/-!
# Part 9: group bridge for the reciprocity inflation square (`cf:rec`)

This module provides the purely group-theoretic bridge lemmas that let the
finite-layer inflation proposition
`ClassFieldTheory.finrec_rec_inflation` (`FiniteReciprocity/Inflation.lean`,
`prop:finrec-inflation`) be applied to a pair of open-normal layers of a
profinite group `G` in the reciprocity assembly
(`ClassFormations/Reciprocity.lean`).

Setting: `U K : OpenNormalSubgroup G` with a poset morphism `π : U ⟶ K` (so
`U ≤ K`).  Put `Γ := G ⧸ U.toSubgroup` and, as `Δ`, the image `K/U` of `K` in
`Γ`,
`reciprocityDelta U K = (K.toSubgroup).map (QuotientGroup.mk' U.toSubgroup)`,
a normal subgroup of `Γ` of finite index with
`Γ ⧸ Δ ≃* G ⧸ K.toSubgroup` (Noether's third isomorphism theorem,
`QuotientGroup.quotientQuotientEquivQuotient`).

## Deliverables

* `reciprocityDelta` — the subgroup `Δ = K/U ≤ Γ`, with `Δ.Normal`,
  `Finite (Γ ⧸ Δ)`, `Fintype (Γ ⧸ Δ)`, `DecidableEq (Γ ⧸ Δ)` available.
* `reciprocityQuotientEquiv` — the iso `Γ ⧸ Δ ≃* G ⧸ K.toSubgroup`.
* `reciprocityQuotientEquiv_mk` — its action `⟦⟦g⟧⟧ ↦ ⟦g⟧`, i.e. the underlying
  hom equals `QuotientGroup.map U K id (leOfHom π)`.
* `abelianizationMap_reciprocityQuotientEquiv_comp_pr` — the commuting square
  identifying `ClassFieldTheory.pr Δ`
  (`Group.Abelianization.map (mk' Δ)`) with `(abelianizedDiagram G).map π`
  (`Group.Abelianization.map (QuotientGroup.map U K id (leOfHom π))`), transported along
  `Group.Abelianization.map` of `reciprocityQuotientEquiv`.
* `abelianizedDiagram_map_apply` — unfolds the application of the inverse-system
  transition map `(abelianizedDiagram G).map π` to the underlying
  `Group.Abelianization.map`.

These are reusable bridge lemmas; they depend only on Mathlib and Part-6/Part-7
declarations, never on the reciprocity proof task `class-formations-9-1`.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The normal subgroup `Δ = K/U ≤ Γ = G ⧸ U`, i.e. the image of `K` under the
quotient projection `G ⧸ U`.  For `π : U ⟶ K` (so `U ≤ K`) this is the `Δ` of the
inflation setup `prop:finrec-inflation` with `Γ = G ⧸ U`. -/
-- blueprint.tex prop:finrec-inflation (Δ = K/U inside Γ = G/U)
def reciprocityDelta (U K : OpenNormalSubgroup G) : Subgroup (G ⧸ U.toSubgroup) :=
  (K.toSubgroup).map (QuotientGroup.mk' U.toSubgroup)

-- A transparent wrapper (the image subgroup `K.map (mk' U)`): tagged so consumers see
-- `reciprocityDelta U K` as `K.map (mk' U)` at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] reciprocityDelta

instance (U K : OpenNormalSubgroup G) : (reciprocityDelta U K).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- The third-isomorphism iso `Γ ⧸ Δ ≃* G ⧸ K` for `Γ = G ⧸ U`, `Δ = K/U`
(`QuotientGroup.quotientQuotientEquivQuotient`, needing `U ≤ K = leOfHom π`). -/
-- blueprint.tex prop:finrec-inflation (Γ/Δ ≃ G/K, third isomorphism theorem)
noncomputable def reciprocityQuotientEquiv (U K : OpenNormalSubgroup G) (π : U ⟶ K) :
    (G ⧸ U.toSubgroup) ⧸ (reciprocityDelta U K) ≃* G ⧸ K.toSubgroup :=
  QuotientGroup.quotientQuotientEquivQuotient _ _ (leOfHom π)

-- A transparent wrapper (a relabel of `QuotientGroup.quotientQuotientEquivQuotient`): tagged so
-- consumers unfold it at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] reciprocityQuotientEquiv

omit [IsTopologicalGroup G] in
/-- The action of `reciprocityQuotientEquiv` on a double coset `⟦⟦g⟧⟧`: it is
`⟦g⟧ ∈ G ⧸ K`, matching `QuotientGroup.map U K id (leOfHom π)` on `⟦g⟧`. -/
theorem reciprocityQuotientEquiv_mk (U K : OpenNormalSubgroup G) (π : U ⟶ K) (g : G) :
    reciprocityQuotientEquiv U K π
        (QuotientGroup.mk' (reciprocityDelta U K) (QuotientGroup.mk' U.toSubgroup g))
      = QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (leOfHom π)
          (QuotientGroup.mk' U.toSubgroup g) := by
  rfl

omit [IsTopologicalGroup G] in
/-- The underlying homomorphism of `reciprocityQuotientEquiv`, precomposed with
the projection `Γ ↠ Γ ⧸ Δ`, equals `QuotientGroup.map U K id (leOfHom π) : Γ → G ⧸ K`.
This is the group-hom identity underlying the inflation square. -/
theorem reciprocityQuotientEquiv_comp_mk' (U K : OpenNormalSubgroup G) (π : U ⟶ K) :
    (reciprocityQuotientEquiv U K π).toMonoidHom.comp
        (QuotientGroup.mk' (reciprocityDelta U K))
      = QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (leOfHom π) := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ g => exact reciprocityQuotientEquiv_mk U K π g

omit [IsTopologicalGroup G] in
/-- **The inflation commuting square, on abelianizations.**  The finite-layer
projection `pr Δ = Group.Abelianization.map (mk' Δ) : Γᵃᵇ → (Γ ⧸ Δ)ᵃᵇ` of
`ClassFieldTheory.pr`, transported along `Group.Abelianization.map` of the third-iso
`reciprocityQuotientEquiv`, coincides with the inverse-system transition map
`Group.Abelianization.map (QuotientGroup.map U K id (leOfHom π)) : (G ⧸ U)ᵃᵇ → (G ⧸ K)ᵃᵇ`
(the underlying map of `(abelianizedDiagram G).map π`).  This is the rec-form
identification `pr Δ ↔ (abelianizedDiagram G).map π`. -/
-- blueprint.tex prop:finrec-inflation (inflation square: pr Δ ↔ transition map)
theorem abelianizationMap_reciprocityQuotientEquiv_comp_pr
    (U K : OpenNormalSubgroup G) (π : U ⟶ K) :
    (Group.Abelianization.map (reciprocityQuotientEquiv U K π).toMonoidHom).comp
        (Group.Abelianization.map (QuotientGroup.mk' (reciprocityDelta U K)))
      = Group.Abelianization.map
          (QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (leOfHom π)) := by
  rw [Group.Abelianization.map_comp, reciprocityQuotientEquiv_comp_mk']

omit [IsTopologicalGroup G] in
/-- The same square evaluated at an element `z : Γᵃᵇ = (G ⧸ U)ᵃᵇ`. -/
theorem abelianizationMap_reciprocityQuotientEquiv_pr_apply
    (U K : OpenNormalSubgroup G) (π : U ⟶ K)
    (z : Group.Abelianization (G ⧸ U.toSubgroup)) :
    Group.Abelianization.map (reciprocityQuotientEquiv U K π).toMonoidHom
        (Group.Abelianization.map (QuotientGroup.mk' (reciprocityDelta U K)) z)
      = Group.Abelianization.map
          (QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (leOfHom π)) z :=
  DFunLike.congr_fun (abelianizationMap_reciprocityQuotientEquiv_comp_pr U K π) z

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `Γ ⧸ Δ` is finite: `Γ = G ⧸ U` is finite (open `U` in compact `G`), and
`Γ ⧸ Δ` is a quotient of it. -/
instance (U K : OpenNormalSubgroup G) :
    Finite ((G ⧸ U.toSubgroup) ⧸ (reciprocityDelta U K)) :=
  Quotient.finite _

omit [TotallyDisconnectedSpace G] in
/-- The application of the inverse-system transition map `(abelianizedDiagram G).map π`
to an element `z : (G ⧸ U)ᵃᵇ`, unfolded to the underlying `Group.Abelianization.map`
of the quotient transition `QuotientGroup.map U K id (leOfHom π)`. -/
-- blueprint.tex cf:rec (transition map of the abelianized inverse system)
theorem abelianizedDiagram_map_apply (U K : OpenNormalSubgroup G) (π : U ⟶ K)
    (z : Group.Abelianization (G ⧸ U.toSubgroup)) :
    (ContinuousCohomology.profiniteAbelianization.abelianizedDiagram G).map π z
      = Group.Abelianization.map
          (QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (leOfHom π)) z :=
  rfl

end ClassFieldTheory
