/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocitySurjInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerReducedInflation


/-!
# The residual reduced surjection `q̄` is the reciprocity surjection, conjugated by
the `⊥`-collapse isos

Task `class-formations-8-…-3-3-3-2` (crux group-level input, session 3).

For the residual clause the reduced quotient surjection
`q̄ = homReducedQuot U K U K` (`HomLayerReducedInflation.lean`) goes
`Q_K = (G ⧸ K) ⧸ N_K ↠ Q_U = (G ⧸ U) ⧸ N_U` with `N_U = U.map (mk' U)`,
`N_K = K.map (mk' K)` (both `= ⊥` at the collapse level, `QuotientGroup.map_mk'_self`).
Under the residual `⊥`-collapse group isos
`cofinalResidualQuotientEquiv U : Q_U ≃* G ⧸ U` and
`cofinalResidualQuotientEquiv K : Q_K ≃* G ⧸ K`
(`CofinalLayerF2Collapse.lean`, the `reciprocityQuotientEquiv _ _ (𝟙 _)` instances),
`q̄` is conjugate to the plain reciprocity surjection
`reciprocitySurj K U : G ⧸ K ↠ G ⧸ U` (`QuotientGroup.map K U id`,
`ReciprocitySurjInflGamma.lean`).

This is the **group-level crux** of the residual-clause `hgamma`-at-`q̄` assembly:
it is the identity that lets the delivered fm-canonical inflation compatibility
`tateSurjInflation_fixedIncl_inflGammaRel` (stated at `reciprocitySurj`) be
transported to the `q̄` presentation.  Both sides send the double coset `⟦⟦g⟧⟧`
to `⟦g⟧ ∈ G ⧸ U`, so the identity is definitional after the two
`QuotientGroup.induction_on` reductions.

blueprint.tex: `foundations:inf-res` (Prop. 1.29), `eq:finrec-infl-gamma`.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The residual reduced surjection is the reciprocity surjection conjugated by
the `⊥`-collapse group isos.**  For `hKU : K ⟶ U` (so `K ≤ U`),
`(cofinalResidualQuotientEquiv U) ∘ q̄ = reciprocitySurj K U ∘ (cofinalResidualQuotientEquiv K)`
as monoid homs `Q_K →* G ⧸ U`, where `q̄ = homReducedQuot U K U K`.

Both sides carry `⟦⟦g⟧_K⟧_{N_K} : Q_K` to `⟦g⟧_U : G ⧸ U`:

* the LHS pushes `⟦⟦g⟧_K⟧` down `q̄` to `⟦⟦g⟧_U⟧_{N_U}` and then collapses to `⟦g⟧_U`;
* the RHS collapses `⟦⟦g⟧_K⟧` to `⟦g⟧_K` and then maps to `⟦g⟧_U` under the map
  `reciprocitySurj K U = QuotientGroup.map K U id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / eq:finrec-infl-gamma
-- (q̄ ≅ reciprocitySurj under the ⊥-collapse conjugation)
theorem homReducedQuot_conj_reciprocitySurj (U K : OpenNormalSubgroup G) (hKU : K ⟶ U) :
    (cofinalResidualQuotientEquiv U).toMonoidHom.comp
        (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
      = (reciprocitySurj K U hKU).comp
          (cofinalResidualQuotientEquiv K).toMonoidHom := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ y =>
    induction y using QuotientGroup.induction_on with
    | _ g => rfl

end ClassFieldTheory
