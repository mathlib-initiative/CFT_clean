/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalResidualQuotConjugation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTRecon

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# `tateSurjInflation` naturality across a compatible pair of intertwined surjections

Task `class-formations-8-…-3-3-3-2-2` (reusable crux A for `hgamma`-at-`q̄`).

The genuine single hard step isolated by the three prior `-3-3-3-2` sessions is
a **naturality of `tateSurjInflation` across two different group isomorphisms**:
`tateCohomologyIsoOfCompatiblePair_naturality` (`TateGroupIso.lean`) only slides
a coefficient morphism at a *fixed* group iso, and does not move a change-of-group
surjection `groupCohomology.map π` across two *distinct* group isos `eCod`, `eDom`.

The general (non-residual) form proved here is
`tateSurjInflation_natural_of_compatible`: for two surjections
`π₁ : H₁' →* H₁`, `π₂ : H₂' →* H₂` intertwined by group isos
`eCod : H₁ ≃* H₂`, `eDom : H₁' ≃* H₂'` (`eCod ∘ π₁ = π₂ ∘ eDom`) together with a
coefficient iso `φ : Res eCod M₂ ≅ M₁` and a domain-side coefficient iso
`ψ : Res eDom (Res π₂ M₂) ≅ Res π₁ M₁` whose underlying linear map agrees with
`φ`'s, the square

  `(iso eCod φ 2).hom ≫ tateSurjInflation π₁ M₁ 2`
    `= tateSurjInflation π₂ M₂ 2 ≫ (iso eDom ψ 2).hom`

commutes, where `iso = tateCohomologyIsoOfCompatiblePair`.

The proof reduces both `tateSurjInflation`s and both compatible-pair Tate isos to
ordinary `groupCohomology.map` (via
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`), where the square
is `groupCohomology.map_comp` on both diagonals collapsed by `groupCohomology.map_congr`
(`TateCohomology.ChangeOfGroup`) using the group-hom equality `eCod ∘ π₁ = π₂ ∘ eDom`
and the linear-map agreement of `φ`, `ψ`.

The residual instance (`eCod = cofinalResidualQuotientEquiv U`,
`eDom = cofinalResidualQuotientEquiv K`, `π₁ = q̄ = homReducedQuot U K U K`,
`π₂ = reciprocitySurj K U`) is exposed as the corollary
`residualTateSurjInflation_transport`; its group-hom hypothesis is exactly the
group crux `homReducedQuot_conj_reciprocitySurj`.

blueprint.tex: `foundations:inf-res` (Prop. 1.29), `eq:finrec-infl-gamma`.
-/

@[expose] public section

open CategoryTheory Rep
open TateCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

set_option linter.unusedDecidableInType false in
/-- **`tateSurjInflation` naturality across a compatible pair of intertwined
surjections.**  Given group isos `eCod : H₁ ≃* H₂`, `eDom : H₁' ≃* H₂'`,
surjections (or arbitrary group homs) `π₁ : H₁' →* H₁`, `π₂ : H₂' →* H₂`
intertwined by `eCod ∘ π₁ = π₂ ∘ eDom`, a coefficient iso `φ : Res eCod M₂ ≅ M₁`
and a domain-side coefficient iso `ψ : Res eDom (Res π₂ M₂) ≅ Res π₁ M₁` whose
underlying linear map agrees with `φ`'s, the degree-2 `tateSurjInflation` maps of
`π₁` and `π₂` commute across the compatible-pair Tate isos of `eCod` (codomain)
and `eDom` (domain). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tateSurjInflation compatible-pair naturality
theorem tateSurjInflation_natural_of_compatible
    {H₁ H₂ H₁' H₂' : Type}
    [Group H₁] [Group H₂] [Group H₁'] [Group H₂']
    [Finite H₁] [Finite H₂] [Finite H₁'] [Finite H₂']
    [DecidableEq H₁] [DecidableEq H₂] [DecidableEq H₁'] [DecidableEq H₂']
    (eCod : H₁ ≃* H₂) (eDom : H₁' ≃* H₂')
    (π₁ : H₁' →* H₁) (π₂ : H₂' →* H₂)
    (M₂ : Rep ℤ H₂) {M₁ : Rep ℤ H₁}
    (φ : Rep.res eCod.toMonoidHom M₂ ≅ M₁)
    (ψ : Rep.res eDom.toMonoidHom (Rep.res π₂ M₂) ≅ Rep.res π₁ M₁)
    (hg : eCod.toMonoidHom.comp π₁ = π₂.comp eDom.toMonoidHom)
    (hψ : ∀ x, φ.hom.hom x = ψ.hom.hom x) :
    (tateCohomologyIsoOfCompatiblePair eCod φ 2).hom
        ≫ tateSurjInflation π₁ M₁ 2 (by norm_num)
      = tateSurjInflation π₂ M₂ 2 (by norm_num)
        ≫ (tateCohomologyIsoOfCompatiblePair eDom ψ 2).hom := by
  -- Unfold both honest inflations to ordinary `groupCohomology.map` transported
  -- through the positive-range comparison isos.
  have hdef₁ : tateSurjInflation π₁ M₁ 2 (by norm_num)
      = (tateCohomologyIsoGroupCohomology M₁ 2).hom
          ≫ groupCohomology.map π₁ (𝟙 (Rep.res π₁ M₁)) 2
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res π₁ M₁) 2).inv := by
    rw [tateSurjInflation]
    simp only [Int.reduceToNat, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hdef₂ : tateSurjInflation π₂ M₂ 2 (by norm_num)
      = (tateCohomologyIsoGroupCohomology M₂ 2).hom
          ≫ groupCohomology.map π₂ (𝟙 (Rep.res π₂ M₂)) 2
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res π₂ M₂) 2).inv := by
    rw [tateSurjInflation]
    simp only [Int.reduceToNat, eqToHom_refl, Category.id_comp, Category.comp_id]
  -- Compatible-pair Tate isos in the ordinary range are `groupCohomology.map`.
  have hcod := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology eCod φ 2
  have hdom := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology eDom ψ 2
  have hcod' := (Iso.eq_comp_inv (tateCohomologyIsoGroupCohomology M₁ 2)).2 hcod
  have hdom' := (Iso.eq_comp_inv (tateCohomologyIsoGroupCohomology (Rep.res π₁ M₁) 2)).2 hdom
  simp only [Nat.cast_ofNat] at hcod' hdom'
  -- The group-cohomology-level square: both diagonals are one `map` of the
  -- common group hom `eCod ∘ π₁ = π₂ ∘ eDom` at agreeing coefficient linear maps.
  have hkey : groupCohomology.map eCod.toMonoidHom φ.hom 2
        ≫ groupCohomology.map π₁ (𝟙 (Rep.res π₁ M₁)) 2
      = groupCohomology.map π₂ (𝟙 (Rep.res π₂ M₂)) 2
        ≫ groupCohomology.map eDom.toMonoidHom ψ.hom 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr hg (LinearMap.ext hψ) 2
  rw [hdef₁, hdef₂, hcod', hdom']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hkey]

/-! ## Residual instance -/

section Residual

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

set_option linter.unusedDecidableInType false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Residual `⊥`-collapse instance of the compatible-pair `tateSurjInflation`
transport** (crux A for `hgamma`-at-`q̄`).  Specialises
`tateSurjInflation_natural_of_compatible` to the residual data
`eCod = cofinalResidualQuotientEquiv U`, `eDom = cofinalResidualQuotientEquiv K`,
`π₁ = q̄ = homReducedQuot U K U K`, `π₂ = reciprocitySurj K U`,
`M₂ = Rep.quotientToInvariants C U`, `φ = (cofinalResidualLayerCollapseIso C U).symm`, with the
group-hom hypothesis discharged by the group crux
`homReducedQuot_conj_reciprocitySurj`.

The domain coefficient iso `ψ` is left to the caller (`-3-3-3-2` will supply the
composite of `residualCoeffReconIsoC` and `cofinalResidualLayerCollapseIso C K`,
which is a vector-identity, so `hψ` is discharged by
`residualCoeffReconIso_hom_coe` / the collapse `@[simp]` lemmas).  The two admissible
`ψ`s agree up to `tateCohomologyIsoOfCompatiblePair_congr_group` because both are
vector-identities, so the exact choice does not affect the transported class. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / eq:finrec-infl-gamma
theorem residualTateSurjInflation_transport
    (C : Rep ℤ G) (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    (ψ : Rep.res (cofinalResidualQuotientEquiv K).toMonoidHom
            (Rep.res (reciprocitySurj K U hKU) (Rep.quotientToInvariants C (U : Subgroup G)))
          ≅ Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
              (reciprocity_le_toSubgroup K U hKU))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
    (hψ : ∀ x, ((cofinalResidualLayerCollapseIso C U).symm).hom.hom x = ψ.hom.hom x) :
    (tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso C U).symm 2).hom
        ≫ tateSurjInflation (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 (by norm_num)
      = tateSurjInflation (reciprocitySurj K U hKU) (Rep.quotientToInvariants C (U : Subgroup G)) 2
          (by norm_num)
        ≫ (tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K) ψ 2).hom :=
  tateSurjInflation_natural_of_compatible (cofinalResidualQuotientEquiv U)
    (cofinalResidualQuotientEquiv K)
    (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
      (reciprocity_le_toSubgroup K U hKU))
    (reciprocitySurj K U hKU) (Rep.quotientToInvariants C (U : Subgroup G))
    (cofinalResidualLayerCollapseIso C U).symm ψ
    (homReducedQuot_conj_reciprocitySurj U K hKU) hψ

end Residual

end ClassFieldTheory
