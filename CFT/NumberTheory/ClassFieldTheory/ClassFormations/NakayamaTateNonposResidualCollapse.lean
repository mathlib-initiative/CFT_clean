/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap


/-!
# Noether-III collapse of the canonical residual layer fundamental class

This module supplies the single reusable **collapse identity** underlying the
nonpos residual `hgamma` core (`class-formations-…-3-2-3-1-1`): the residual layer
`(C^U)^{N_U}` over `Q_U = (G/U)/N_U` (with `N_U = U.map (mk' U) = ⊥`) is transported
back to the honest finite layer `C^U` over `G/U` by the Noether-III relabel
`map ēU.symm (infTransCoeffIso C U U).hom`, and this relabel carries the
`H2π`-representative of the CANONICAL residual fundamental class
`cofinalResidualCocycleLayer fm U` to the honest layer fundamental class
`fundamentalClassLayer fm U`.

The point is that both the reduced-quotient iso `reciprocityQuotientEquiv U U (𝟙 U)`
(used to *build* `cofinalResidualCocycleLayer fm U = reciprocityCocycleLayer fm U U`)
and the inflation-transitivity iso `infTransEquiv U U` are the *same* third-iso
`quotientQuotientEquivQuotient U U`, so the two transports cancel and only the
honest layer fundamental class survives.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
noncomputable local instance instFintypeOfFiniteNakayamaTateNonposResidualCollapse
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Generic injective-cancellation stripper** for the nonpos residual `hgamma`
core.  Abstracts the residual inflation square `k ≫ P ≫ JW = JV ≫ infl` (with `k`
the divergent `map q̄` double-`Rep.res` term kept fully opaque, so this lemma never
forces its whnf) together with the two Noether-III collapses (`JV a = aE`,
`JW bW = dD`), the fundamental-class inflation relation (`infl aE = m • dD`) and the
transported-class fold (`P rhs = m • bW`): if `JW` and `P` are injective, then
`k a = rhs`.  The whole nonpos residual core is `k a = rhs` with
`rhs = m • (transported class)`. -/
-- blueprint.tex eq:finrec-infl-gamma — abstract injective cancellation of the residual square
theorem stripCancel {A B B' D E : ModuleCat ℤ}
    (k : A ⟶ B) (P : B ⟶ B') (JW : B' ⟶ D) (JV : A ⟶ E) (infl : E ⟶ D)
    (hsq : k ≫ P ≫ JW = JV ≫ infl)
    (hJW : Function.Injective JW.hom) (hP : Function.Injective P.hom)
    (a : A) (aE : E) (dD : D) (m : ℕ) (bW : B') (rhs : B)
    (hJVa : JV.hom a = aE)
    (hinfl : infl.hom aE = m • dD)
    (hJWb : JW.hom bW = dD)
    (hPrhs : P.hom rhs = m • bW) :
    k.hom a = rhs := by
  apply hP
  apply hJW
  have hs := congrArg (fun (t : A ⟶ D) => t.hom a) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hs
  rw [hs, hJVa, hinfl, hPrhs, map_nsmul, hJWb]

omit [TotallyDisconnectedSpace G] in
-- Declared seam: needs `layerQuotientInvariantsIso`/`layerQuotientInvariantsLinearEquiv`
-- (verdicts: api-lemma; see dashboard/annotations.json).
set_option backward.isDefEq.respectTransparency false in
/-- **Noether-III collapse of the canonical residual layer fundamental class.**
For `U : OpenNormalSubgroup G`, the Noether-III relabel
`map ēU.symm (infTransCoeffIso C U U).hom 2` (with `ēU = infTransEquiv U U`) carries
the `H2π` class of the canonical residual layer cocycle
`cofinalResidualCocycleLayer fm U` on `C_U = (C^U)^{N_U}` back to the honest layer
fundamental class `fundamentalClassLayer fm U` in `H²(G/U, C^U)`.

Proof: `cofinalResidualCocycleLayer fm U = reciprocityCocycleLayer fm U U (𝟙 U)`,
whose `H2π` class is `(map e φ.inv 2) γ_U` (functoriality of `H2π`/`mapCocycles₂`,
`reciprocityLayer_isFundamental`'s `hc'`), with `e = reciprocityQuotientEquiv U U`,
`φ = layerQuotientInvariantsIso C`.  Composing with the relabel and folding via
`map_comp`, the two third-isos `e` and `ēU` cancel (both are
`quotientQuotientEquivQuotient U U`) and the coefficient composite is the identity
on underlying `C`-vectors, so `map_hom_congr`/`map_id` leaves `γ_U`. -/
-- blueprint.tex eq:finrec-infl-gamma; foundations:inf (Def. 1.15) — residual collapse
-- Long proof (≈40 lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: identify the cocycle (`hc'`), fold two `map`s, cancel the
--   two third-isos; each step one rewrite with its stated intermediate.
-- * Extract / fix a construction?  The final coefficient step is a seam through
--   `layerQuotientInvariantsIso` (declared; its apply lemmas are the interface).
-- * Suboptimal or circular?  No.
theorem cofinalResidualLayer_collapse (C : Rep ℤ G) (fm : FormationModule C)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ (U : Subgroup G))] :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    (groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
            (le_refl _)).symm.toMonoidHom
          (infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _)).hom 2).hom
        ((groupCohomology.H2π
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom
          (cofinalResidualCocycleLayer fm U))
      = fundamentalClassLayer fm U.toOpenSubgroup := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Fintype ((G ⧸ (U : Subgroup G)) ⧸ reciprocityDelta U U) := Fintype.ofFinite _
  set ēU := QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
    (le_refl _) with hēU
  set φ := layerQuotientInvariantsIso C (reciprocity_le_toSubgroup U U (𝟙 U)) with hφ
  set infU := infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _) with hinfU
  -- (1) `[cofinalResidualCocycleLayer] = (map ēU φ.inv 2) γ_U`.  We phrase the
  -- reciprocity third-iso `e = reciprocityQuotientEquiv U U (𝟙 U)` through the
  -- *defeq* inflation-transitivity iso `ēU = infTransEquiv U U`, so the coefficient
  -- middle object `C_U` matches the `Subgroup.map` form used by `infU` downstream.
  have hc' : (groupCohomology.H2π
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom
          (cofinalResidualCocycleLayer fm U)
      = (groupCohomology.map ēU.toMonoidHom φ.inv 2).hom
          (fundamentalClassLayer fm U.toOpenSubgroup) := by
    have hcomp := groupCohomology.H2π_comp_map_apply ēU.toMonoidHom φ.inv
      (fundamentalCocycleLayer fm U.toOpenSubgroup)
    rw [fundamentalCocycleLayer_H2π fm U.toOpenSubgroup] at hcomp
    rw [cofinalResidualCocycleLayer, reciprocityCocycleLayer_eq]
    exact hcomp.symm
  rw [hc']
  -- (2) Fold the two `map`s and cancel the two third-isos.
  have hmc := groupCohomology.map_comp ēU.toMonoidHom ēU.symm.toMonoidHom φ.inv infU.hom 2
  rw [← ModuleCat.comp_apply, ← hmc]
  -- Identify the folded `map` with `map id 𝟙 = 𝟙`.
  have hf : ēU.toMonoidHom.comp ēU.symm.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
    exact ēU.apply_symm_apply x
  rw [groupCohomology.map_congr (ψ := 𝟙 (Rep.quotientToInvariants C (U : Subgroup G))) hf ?_ 2,
    groupCohomology.map_id,
    ModuleCat.id_apply]
  -- coefficient composite is identity on underlying `C`-vectors
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The Noether-III relabel `JU = map ēU.symm (infTransCoeffIso C U U).hom` is
injective.**  It admits the right inverse
`map ēU ((resFunctor ēU).map (infTransCoeffIso C U U).inv)`: the two fold (via
`map_comp`) to `map (ēU.symm.comp ēU) coeff = map id 𝟙 = 𝟙`, since `ēU.symm ∘ ēU =
id` on `Q_U` and the coefficient composite is the identity on underlying vectors.
This is what makes the assembly transport of the residual `hgamma` core injective. -/
-- blueprint.tex foundations:inf (Def. 1.15) — residual relabel is split mono (injective)
-- Long proof (≈50 lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Half of it is the `Rep.res` congruence `hres`, restated in full
--   because the nested `quotientToInvariants` coefficients have no short name here.
-- * Extract / fix a construction?  The general fact is "`groupCohomology.map e.symm φ n` is
--   injective for a `MulEquiv` `e` and an iso `φ`"; extracting it is the right fix and is left to
--   a debt task (noted in the task's Lessons), since this port keeps port-source's statement set.
-- * Suboptimal or circular?  No: an explicit retraction via `map_comp`/`map_id`.
theorem infTransRelabel_injective (C : Rep ℤ G) (U : OpenNormalSubgroup G) (n : ℕ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    Function.Injective
      (groupCohomology.map
        (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm.toMonoidHom
        (infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _)).hom n).hom := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  set ēU := QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
    (le_refl _) with hēU
  set infU := infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _) with hinfU
  -- `JU = map ēU.symm infU.hom n` is (split) mono: it admits the retraction
  -- `retr = map ēU ψ n` for a coefficient `ψ : res ēU C^U ⟶ C_U` inverse to
  -- `infU.hom` on underlying vectors.  `map_comp` folds `JU ≫ retr` to
  -- `map (ēU.symm.comp ēU) (·) = map id 𝟙 = 𝟙`, which makes `JU.hom` injective.
  -- The group-hom cancellation `ēU.symm ∘ ēU = id` on `Q_U`.
  have hf : ēU.symm.toMonoidHom.comp ēU.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
    exact ēU.symm_apply_apply x
  -- `Rep.res` congruence transporting the codomain back *literally* to `C_U`:
  -- `res ēU (res ēU.symm C_U) = res (ēU.symm.comp ēU) C_U` (rfl) `= res id C_U = C_U`.
  have hres : Rep.res ēU.toMonoidHom
        (Rep.res ēU.symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
      = Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) := by
    rw [show Rep.res ēU.toMonoidHom (Rep.res ēU.symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
          = Rep.res (ēU.symm.toMonoidHom.comp ēU.toMonoidHom)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) from rfl, hf]
    rfl
  -- The retraction coefficient `ψ : res ēU C^U ⟶ C_U`, identity on underlying vectors.
  set ψ : Rep.res ēU.toMonoidHom (Rep.quotientToInvariants C (U : Subgroup G))
      ⟶ Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) :=
    (Rep.resFunctor ēU.toMonoidHom).map infU.inv ≫ eqToHom hres with hψ
  -- `JU ≫ retr = 𝟙`, via `map_comp` folding the two third-isos then `map_id`.
  have hcomp : groupCohomology.map ēU.symm.toMonoidHom infU.hom n
        ≫ groupCohomology.map ēU.toMonoidHom ψ n
      = 𝟙 _ := by
    have hmc := groupCohomology.map_comp ēU.symm.toMonoidHom ēU.toMonoidHom infU.hom ψ n
    -- the coefficient composite folds to `eqToHom hres` (since `infU.hom ≫ infU.inv = 𝟙`)
    have hcoeff : (Rep.resFunctor ēU.toMonoidHom).map infU.hom ≫ ψ = eqToHom hres := by
      rw [hψ, ← Category.assoc, ← Functor.map_comp, infU.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← hmc, hcoeff]
    -- `map (ēU.symm.comp ēU) (eqToHom hres) n = map id (𝟙 C_U) n = 𝟙`
    convert groupCohomology.map_id
      (B := Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) n using 2
    exact eqToHom_heq_id_cod _ _ _
  -- injectivity from the left inverse `retr.hom ∘ JU.hom = id`
  have hli : Function.LeftInverse (groupCohomology.map ēU.toMonoidHom ψ n).hom
      (groupCohomology.map ēU.symm.toMonoidHom infU.hom n).hom := by
    intro x
    rw [← ModuleCat.comp_apply, hcomp, ModuleCat.id_apply]
  exact hli.injective

end ClassFieldTheory
