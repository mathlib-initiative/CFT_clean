/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflationBridge

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation


/-!
# Part 9: the degree-`0` domain-identification bridge (`cf:rec`)

Deliverable of `class-formations-9-1-3`.

`recLayerHom fm U` (`ClassFormations/Reciprocity.lean`) reads the finite
reciprocity map on `C^G = classInv A` via the domain identification
`cohH0FixedIsoInvariants A U : groupCohomology.H0 (Rep.quotientToInvariants A U) ≅ C^G`
(`ReciprocityLayerData.lean`).  The finite inflation proposition
`ClassFieldTheory.finrec_rec_inflation` instead identifies the two domains
`H⁰(Γ, B)` and `H⁰(Γ/Δ, B^Δ)` via
`ClassFieldTheory.invariantsQuotientId B Δ` (`Inflation.lean`), with
`Γ := G ⧸ U`, `Δ := K/U ≤ Γ`, `B := Rep.quotientToInvariants A U`.

This file supplies the compatibility triangle relating the two identifications:

* `recDomainInvEquiv` / `recDomainTransport` — the transport iso
  `H⁰(Γ/Δ, B^Δ) ≅ H⁰(G/K, C^K)` induced (on invariants) by the layer-rep iso
  `layerQuotientInvariantsIso` of `class-formations-9-1-2-1`, identity on the
  underlying `A`-vectors.
* `cohH0FixedIsoInvariants_recDomain` — the commuting triangle: on `C^G`, going
  through `(cohH0FixedIsoInvariants A K).inv` equals going through
  `(cohH0FixedIsoInvariants A U).inv`, then `(invariantsQuotientId B Δ).inv`, then
  the transport `recDomainTransport`.

All of the maps involved are the identity on the underlying vectors of `A`, so
the triangle is a `Subtype`/`ModuleCat.hom_ext` computation.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

universe u

section InvEquiv

variable {k G : Type u} [CommRing k] [Group G]
variable (A : Rep k G) {U K : Subgroup G} [U.Normal] [K.Normal]

/-- Forward membership for the transport on invariants: if `y ∈ ((A^U)^Δ)^{Γ/Δ}`
(with `Γ = G⧸U`, `Δ = K/U`) then its underlying `A`-vector, viewed in `A^K`, is
fixed by all of `G/K`.  Both `Γ/Δ`- and `G/K`-actions reduce to `A.ρ g` on
representatives, so this is the underlying `A`-vector reading of `y`'s
`Γ/Δ`-invariance. -/
-- blueprint.tex cf:rec (domain-transport forward membership `((A^U)^Δ)^{Γ/Δ} → (A^K)^{G/K}`)
lemma recDomain_fwd_mem (h : U ≤ K)
    (y : ((Rep.quotientToInvariants A U).quotientToInvariants
          (K.map (QuotientGroup.mk' U))).ρ.invariants) :
    (layerQuotientInvariantsLinearEquiv A h y.val : (Rep.quotientToInvariants A K).V) ∈
      (Rep.quotientToInvariants A K).ρ.invariants := by
  intro g'
  induction g' using QuotientGroup.induction_on with
  | _ g =>
    apply Subtype.ext
    have hy := congrArg (fun z => (z.val.val : A))
      (y.property (QuotientGroup.mk (QuotientGroup.mk' U g)))
    simp only [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply] at hy ⊢
    rw [layerQuotientInvariantsLinearEquiv_coe]
    exact hy

/-- Backward membership for the transport on invariants: if `z ∈ (A^K)^{G/K}` then
its underlying `A`-vector, viewed in `((A^U)^Δ)`, is fixed by all of `Γ/Δ`. -/
-- blueprint.tex cf:rec (domain-transport backward membership `(A^K)^{G/K} → ((A^U)^Δ)^{Γ/Δ}`)
lemma recDomain_bwd_mem (h : U ≤ K)
    (z : (Rep.quotientToInvariants A K).ρ.invariants) :
    ((layerQuotientInvariantsLinearEquiv A h).symm z.val :
        ((Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U))).V) ∈
      ((Rep.quotientToInvariants A U).quotientToInvariants
        (K.map (QuotientGroup.mk' U))).ρ.invariants := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ q0 =>
    induction q0 using QuotientGroup.induction_on with
    | _ g =>
      apply Subtype.ext
      apply Subtype.ext
      have hz := congrArg (fun w => (w.val : A)) (z.property (QuotientGroup.mk g))
      simp only [Rep.quotientToInvariants, Representation.ofQuotient_coe_apply,
        Representation.subrepresentation_apply, LinearMap.coe_restrict_apply] at hz ⊢
      rw [layerQuotientInvariantsLinearEquiv_symm_coe]
      exact hz

/-- **The degree-`0` transport on invariants** `((A^U)^Δ)^{Γ/Δ} ≃ₗ (A^K)^{G/K}`,
induced by the layer-rep iso `layerQuotientInvariantsIso` (`class-formations-9-1-2-1`);
identity on the underlying `A`-vectors. -/
-- blueprint.tex cf:rec (degree-0 domain transport, invariants level)
noncomputable def recDomainInvEquiv (h : U ≤ K) :
    ((Rep.quotientToInvariants A U).quotientToInvariants
        (K.map (QuotientGroup.mk' U))).ρ.invariants ≃ₗ[k]
      (Rep.quotientToInvariants A K).ρ.invariants where
  toFun y := ⟨layerQuotientInvariantsLinearEquiv A h y.val, recDomain_fwd_mem A h y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨(layerQuotientInvariantsLinearEquiv A h).symm z.val, recDomain_bwd_mem A h z⟩
  left_inv y := by
    apply Subtype.ext
    exact (layerQuotientInvariantsLinearEquiv A h).left_inv y.val
  right_inv z := by
    apply Subtype.ext
    exact (layerQuotientInvariantsLinearEquiv A h).right_inv z.val

@[simp]
lemma recDomainInvEquiv_coe (h : U ≤ K)
    (y : ((Rep.quotientToInvariants A U).quotientToInvariants
          (K.map (QuotientGroup.mk' U))).ρ.invariants) :
    ((recDomainInvEquiv A h y : (Rep.quotientToInvariants A K).ρ.invariants) : A) =
      (y.val.val.val : A) :=
  rfl

/-- **The degree-`0` domain transport** `H⁰(Γ/Δ, B^Δ) ≅ H⁰(G/K, C^K)`, transported
along the layer-rep iso of `class-formations-9-1-2-1` through the invariants
identifications `groupCohomology.H0Iso`.  Identity on underlying `A`-vectors. -/
-- blueprint.tex cf:rec (degree-0 domain transport `H⁰(Γ/Δ, B^Δ) ≅ H⁰(G/K, C^K)`)
noncomputable def recDomainTransport (h : U ≤ K) :
    groupCohomology.H0
        ((Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U))) ≅
      groupCohomology.H0 (Rep.quotientToInvariants A K) :=
  groupCohomology.H0Iso
      ((Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U))) ≪≫
    (recDomainInvEquiv A h).toModuleIso ≪≫
      (groupCohomology.H0Iso (Rep.quotientToInvariants A K)).symm

-- A transparent wrapper (the iso composite `H0Iso ≪≫ toModuleIso ≪≫ H0Iso.symm`): tagged so
-- consumers read its components at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] recDomainTransport

/-- Underlying-`A`-vector computation of `(cohH0FixedIsoInvariants A U).inv` through the
`H0Iso` identification: it preserves the underlying vector of `A`. -/
-- blueprint.tex cf:rec (domain identification `H⁰(C^U) ≅ C^G`, underlying-vector computation)
lemma cohH0FixedIsoInvariants_inv_H0Iso_coe (x : A.ρ.invariants) :
    (((groupCohomology.H0Iso (Rep.quotientToInvariants A U)).hom.hom
        ((cohH0FixedIsoInvariants A U).inv.hom x)).val.val : A) = (x.val : A) := by
  simp only [cohH0FixedIsoInvariants, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  rw [ModuleCat.hom_inv_apply, fixedInvariantsEquiv_symm_apply_coe_coe]

/-- Underlying-`A`-vector computation of the transport `recDomainTransport` through the
`H0Iso` identifications: it preserves the underlying vector of `A`. -/
-- blueprint.tex cf:rec (degree-0 domain transport, underlying-vector computation)
lemma recDomainTransport_hom_coe (h : U ≤ K)
    (w : groupCohomology.H0
      ((Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U)))) :
    (((groupCohomology.H0Iso (Rep.quotientToInvariants A K)).hom.hom
        ((recDomainTransport A h).hom.hom w)).val.val : A)
      = (((groupCohomology.H0Iso
          ((Rep.quotientToInvariants A U).quotientToInvariants
            (K.map (QuotientGroup.mk' U)))).hom.hom w).val.val.val : A) := by
  simp only [recDomainTransport, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  rw [ModuleCat.hom_inv_apply, recDomainInvEquiv_coe]

end InvEquiv

section Bridge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep ℤ G) (U K : OpenNormalSubgroup G) (π : U ⟶ K)

-- Linter kept off: the two `[DecidableEq …]` binders are part of the port-source statement;
-- dropping them would change the signature (PORT_STANDARD rule 5).
set_option linter.unusedDecidableInType false in
omit [IsTopologicalGroup G] in
/-- **The degree-`0` domain-identification bridge** (`class-formations-9-1-3`).
With `Γ = G⧸U`, `Δ = K/U`, `B = Rep.quotientToInvariants A U`, the domain identification
`cohH0FixedIsoInvariants A K : H⁰(C^K) ≅ C^G` used by `recLayerHom fm K` factors
through the `U`-identification `cohH0FixedIsoInvariants A U`, the finite inflation
domain identification `invariantsQuotientId B Δ` of
`ClassFieldTheory.finrec_rec_inflation`, and the layer-rep domain transport
`recDomainTransport` (`class-formations-9-1-2-1`).  All maps are the identity on
the underlying vectors of `A`, so the triangle commutes on the shared
representative `x : C^G`. -/
-- blueprint.tex cf:rec / prop:finrec-inflation (degree-0 domain-identification triangle)
theorem cohH0FixedIsoInvariants_recDomain (h : U.toSubgroup ≤ K.toSubgroup)
    [Finite (G ⧸ U.toSubgroup)] [DecidableEq (G ⧸ U.toSubgroup)]
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)]
    [DecidableEq ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)] :
    (cohH0FixedIsoInvariants A U.toSubgroup).inv ≫
        (ClassFieldTheory.invariantsQuotientId
          (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)).inv ≫
        (recDomainTransport A h).hom
      = (cohH0FixedIsoInvariants A K.toSubgroup).inv := by
  -- Length (~55 lines, about half of it the wrapped `invariantsQuotientId` spellings): necessary —
  -- invert `invariantsQuotientId` through `inf_zero_eq`, reduce to `H0Iso`-injectivity, and chase
  -- the underlying `A`-vector. The vector chase is already in the API lemmas
  -- (`cohH0FixedIsoInvariants_inv_H0Iso_coe`, `recDomainTransport_hom_coe`). Strategy direct.
  -- Inverse of `invariantsQuotientId` via `inf_zero_eq` (mirrors `normSubmodule_infl_le`).
  have hinv : (ClassFieldTheory.invariantsQuotientId
        (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)).inv =
      (groupCohomology.H0Iso (Rep.quotientToInvariants A U.toSubgroup)).hom ≫
        (ClassFieldTheory.invariantsQuotientIso
          (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)).inv ≫
          (groupCohomology.H0Iso ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
            (reciprocityDelta U K))).inv := by
    have hE : ClassFieldTheory.invariantsQuotientId
          (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K) =
        groupCohomology.H0Iso ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
            (reciprocityDelta U K)) ≪≫
          (ClassFieldTheory.invariantsQuotientIso
            (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)) ≪≫
            (groupCohomology.H0Iso (Rep.quotientToInvariants A U.toSubgroup)).symm := by
      apply Iso.ext
      change TateCohomology.inf (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K) 0 = _
      simp only [Iso.trans_hom, Iso.symm_hom]
      exact ClassFieldTheory.inf_zero_eq (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K)
    rw [hE, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  -- Injectivity of the `H0Iso` on the `K`-side, to reduce to the invariants module.
  have hinj : Function.Injective
      (groupCohomology.H0Iso (Rep.quotientToInvariants A K.toSubgroup)).hom.hom := by
    intro a b hab
    have := congrArg (groupCohomology.H0Iso (Rep.quotientToInvariants A K.toSubgroup)).inv.hom hab
    simpa using this
  refine ModuleCat.hom_ext ?_
  refine DFunLike.ext _ _ fun x => ?_
  change (recDomainTransport A h).hom.hom
        ((ClassFieldTheory.invariantsQuotientId (Rep.quotientToInvariants A U.toSubgroup)
            (reciprocityDelta U K)).inv.hom
          ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x))
      = (cohH0FixedIsoInvariants A K.toSubgroup).inv.hom x
  apply hinj
  apply Subtype.ext
  apply Subtype.ext
  -- The `Δ`-chain, distributed through `hinv`.
  have hchain : (ClassFieldTheory.invariantsQuotientId
          (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)).inv.hom
        ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x)
      = (groupCohomology.H0Iso ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
            (reciprocityDelta U K))).inv.hom
          ((ClassFieldTheory.invariantsQuotientIso
              (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K)).inv.hom
            ((groupCohomology.H0Iso (Rep.quotientToInvariants A U.toSubgroup)).hom.hom
              ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x))) := by
    rw [hinv]; rfl
  rw [recDomainTransport_hom_coe, cohH0FixedIsoInvariants_inv_H0Iso_coe, hchain]
  simp only [reciprocityDelta]
  rw [ModuleCat.hom_inv_apply]
  -- Remaining `A`-vector: `(invariantsQuotientIso.inv u).1.1.1 = u.1.1`, then the
  -- `U`-identification.
  exact cohH0FixedIsoInvariants_inv_H0Iso_coe A (U := U.toSubgroup) x

end Bridge

end ClassFieldTheory
