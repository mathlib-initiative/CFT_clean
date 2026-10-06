/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.Reciprocity
import CFT.Foundations.TateCorNaturality
import CFT.Foundations.CorestrictionTransferAssembly
import CFT.Foundations.TateResCorBridge

/-!
# Part 6: naturality of the Nakayama map — setup (`prop:finrec-naturality`)

For a finite group `G`, a class module `C : Rep ℤ G` with fundamental class
`γ = [c] ∈ Ĥ²(G, C)`, and a subgroup `H ⊆ G`, `prop:finrec-naturality` compares
the Nakayama maps `ρ_G, ρ_H` (and the reciprocity homomorphisms `rec_G, rec_H`)
attached to `γ` and to the restricted class `γ_H = res^G_H γ`.

This file is the **setup / definitions** task (`finrec-4-1`): it provides the data
needed to *state* clauses 1 and 2 of `prop:finrec-naturality`.  The clause
statements and their proofs live in `finrec-4-2`, `finrec-4-4`, `finrec-4-5`.

## The cocycle representative for `γ_H`

`rho`/`rec` (`NakayamaMap.lean`, `Reciprocity.lean`) are parameterized by a
*cocycle* `c : cocycles₂ C` together with
`hγ : IsFundamentalClass C (tateClassOfCocycle C c)`.  For a subgroup `H` the
restricted class `γ_H = (tateRes C H 2).hom γ` is a fundamental class for `↥H`
(`CFT.TateNakayama.tateRes_isFundamentalClass`), but it is not literally of the
form `tateClassOfCocycle (Rep.res H.subtype C) cH`.  We therefore *choose* a
cocycle representative `resClassCocycle` (via the surjectivity/`Epi` of
`groupCohomology.H2π` and the Tate–group comparison), and prove
`resClassCocycle_spec`:
`tateClassOfCocycle (Rep.res H.subtype C) (resClassCocycle …) = γ_H`.
This lets `ρ_H := rho (Rep.res H.subtype C) (resClassCocycle …) …` and
`rec_H := rec (Rep.res H.subtype C) (resClassCocycle …) …` be formed for `↥H`
(both `rho`/`rec` are polymorphic in the group).

## The four vertical maps (reuse; no fresh cohomology)

1. `verticalVer` — `Ver : Gᵃᵇ → Hᵃᵇ` (transfer), reusing `CFT.Foundations.verLinear`.
2. `verticalPi` — `π : Hᵃᵇ → Gᵃᵇ` induced by `H ↪ G`, reusing
   `Abelianization.map H.subtype`.
3. `verticalInclNorm` — `C^G/N_G C → C^H/N_H C` induced by `C^G ↪ C^H`: the
   degree-`0` Tate restriction `tateRes C H 0` transported through
   `tateCohomologyIsoNormQuotient` on both ends.
4. `verticalCorNorm` — `cor^H_G : Ĥ⁰(H,C) → Ĥ⁰(G,C)` on the norm quotients: the
   degree-`0` Tate corestriction `tateCor C H 0` transported the same way.

All four are transports of existing named maps; no new cohomology is introduced.

## Clause 3 (change of fundamental class)

This file also formalizes clause `\label{it:finrec-nat-gamma}` of
`prop:finrec-naturality`: the dependence of the Nakayama map `ρ_G` on the choice
of fundamental class.

* **Characterization of fundamental classes.**  Since the class module `C` has
  `Ĥ²(G, C)` cyclic of order `#G` (`natCard_tateCohomology_two`), its
  fundamental classes are exactly the generators; hence any two fundamental
  classes `γ, γ'` differ by an integer scalar `m` coprime to `#G`
  (`exists_coprime_smul_of_isFundamentalClass`).
* **Rescaling of the Nakayama map.**  If `[c'] = m • [c]` with `gcd(m, #G) = 1`
  then `ρ'_G = m · ρ_G` (`rho_smul_of_tateClass_smul`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNaturality (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

/-! ## The cocycle representative of the restricted fundamental class -/

/-- A **cocycle representative** `cH : cocycles₂ (Rep.res H.subtype C)` of the
restricted class `γ_H = (tateRes C H 2).hom γ`, obtained from the surjectivity
(`Epi`) of `groupCohomology.H2π` applied to the image of `γ_H` under the
Tate–group comparison `Ĥ²(H,C) ≅ H²(H,C)`.  Its defining property is
`resClassCocycle_spec`. -/
-- blueprint.tex prop:finrec-naturality (γ_H = res^G_H γ; cocycle representative)
noncomputable def resClassCocycle (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    cocycles₂ (Rep.res H.subtype C) :=
  letI : Fintype ↥H := Fintype.ofFinite _
  ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (Rep.res H.subtype C))).1 inferInstance
    ((tateCohomologyIsoGroupCohomology (Rep.res H.subtype C) 2).hom.hom
      ((tateRes C H 2).hom (tateClassOfCocycle C c)))).choose

omit [DecidableEq G] in
/-- `H2π`-level defining property of `resClassCocycle`: its class in `H²(H, C)`
is the image of `γ_H` under the Tate–group comparison. -/
-- blueprint.tex prop:finrec-naturality (choice of cocycle for γ_H)
theorem resClassCocycle_H2π (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    (groupCohomology.H2π (Rep.res H.subtype C)).hom (resClassCocycle C c H)
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype C) 2).hom.hom
          ((tateRes C H 2).hom (tateClassOfCocycle C c)) := by
  let : Fintype ↥H := Fintype.ofFinite _
  exact ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (Rep.res H.subtype C))).1 inferInstance
    ((tateCohomologyIsoGroupCohomology (Rep.res H.subtype C) 2).hom.hom
      ((tateRes C H 2).hom (tateClassOfCocycle C c)))).choose_spec

omit [DecidableEq G] in
/-- **Defining identity for the restricted cocycle**: the Tate class of
`resClassCocycle` is exactly `γ_H = res^G_H γ`. -/
-- blueprint.tex prop:finrec-naturality (tateClassOfCocycle cH = res γ)
theorem resClassCocycle_spec (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    tateClassOfCocycle (Rep.res H.subtype C) (resClassCocycle C c H)
      = (tateRes C H 2).hom (tateClassOfCocycle C c) := by
  let : Fintype ↥H := Fintype.ofFinite _
  have hdef : tateClassOfCocycle (Rep.res H.subtype C) (resClassCocycle C c H)
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype C) 2).inv.hom
          ((groupCohomology.H2π (Rep.res H.subtype C)).hom (resClassCocycle C c H)) := rfl
  rw [hdef, resClassCocycle_H2π C c H]
  -- `(e.inv.hom (e.hom.hom x)) = x` for the Tate–group comparison iso `e`.
  simp

/-! ## `ρ_H` and `rec_H` for the subgroup `H` -/

omit [DecidableEq G] in
/-- The **restricted class module** hypothesis `hC_H : IsClassModule (Rep.res
H.subtype C)`, reused from `CFT.TateNakayama.isClassModule_restrict`. -/
-- blueprint.tex tn:class-module-restriction (Remark)
theorem isClassModuleRes (hC : IsClassModule C) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsClassModule (Rep.res H.subtype C) :=
  isClassModule_restrict C hC H

omit [DecidableEq G] in
/-- The **restricted fundamental class** hypothesis
`hγ_H : IsFundamentalClass (Rep.res H.subtype C) (tateClassOfCocycle … cH)`,
transported from `tateRes_isFundamentalClass` through `resClassCocycle_spec`. -/
-- blueprint.tex tn:class-module-restriction (Remark), prop:finrec-naturality
theorem isFundamentalClassRes (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsFundamentalClass (Rep.res H.subtype C)
      (tateClassOfCocycle (Rep.res H.subtype C) (resClassCocycle C c H)) := by
  let : Fintype ↥H := Fintype.ofFinite _
  rw [resClassCocycle_spec C c H]
  exact tateRes_isFundamentalClass C hC (tateClassOfCocycle C c) hγ H

/-- **The subgroup Nakayama map** `ρ_H : Hᵃᵇ ≅ Ĥ⁰(H, C)`, the whole-group
`rho` construction applied to `↥H` with the chosen cocycle representative
`resClassCocycle` of `γ_H`. -/
-- blueprint.tex prop:finrec-naturality (ρ_H attached to γ_H)
noncomputable def rhoH (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    ModuleCat.of ℤ (Additive (Abelianization ↥H)) ≅
      tateCohomology (Rep.res H.subtype C) 0 :=
  letI : Fintype ↥H := Fintype.ofFinite _
  rho (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
    (isFundamentalClassRes C c hC hγ H)

/-- The `C^H/N_H C` packaging `ρ_H : Hᵃᵇ ≅ C^H/N_H C` of the subgroup Nakayama
map. -/
-- blueprint.tex prop:finrec-naturality (ρ_H : Hᵃᵇ ≅ C^H/N_H C)
@[implicit_reducible] noncomputable def rhoHNormQuot (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    ModuleCat.of ℤ (Additive (Abelianization ↥H)) ≅
      cokernel (tateH0Norm (Rep.res H.subtype C)) :=
  letI : Fintype ↥H := Fintype.ofFinite _
  -- Canonicalise `DecidableEq ↥H` to `Classical.decEq` to match the instance used
  -- inside `naturality_cor_square`'s factor lemmas (`tnZeroDual_naturality_cor_resDual`,
  -- `key`), so unfolding `rhoHNormQuot` there yields syntactically identical
  -- `rho (res C)` terms (avoids an instance-diamond defeq blowup).
  letI : DecidableEq ↥H := Classical.decEq _
  rhoNormQuot (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
    (isFundamentalClassRes C c hC hγ H)

omit [DecidableEq G] in
/-- `ρ_H` on the norm quotient is `rho` of the restricted module followed by the norm-quotient
description (with the canonical `Classical.decEq` used by `rhoHNormQuot`).  The API lemma
consumers rewrite with instead of unfolding `rhoHNormQuot`. -/
theorem rhoHNormQuot_hom (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    (rhoHNormQuot C c hC hγ H).hom
      = (rho (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).hom
          ≫ (tateCohomologyIsoNormQuotient (Rep.res H.subtype C)).hom := rfl

/-- **The subgroup reciprocity homomorphism** `rec_H : C^H → Hᵃᵇ`, the whole-group
`rec` construction applied to `↥H` with the chosen cocycle representative of
`γ_H`. -/
-- blueprint.tex prop:finrec-naturality (rec_H attached to γ_H)
noncomputable def recH (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    groupCohomology.H0 (Rep.res H.subtype C) ⟶
      ModuleCat.of ℤ (Additive (Abelianization ↥H)) :=
  letI : Fintype ↥H := Fintype.ofFinite _
  rec (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
    (isFundamentalClassRes C c hC hγ H)

/-! ## The four vertical maps of the naturality squares -/

/-- **Vertical map 1** — the transfer `Ver : Gᵃᵇ → Hᵃᵇ`, reusing
`CFT.Foundations.verLinear`.  This is the left vertical of clause 1
(`it:finrec-nat-ver`). -/
-- blueprint.tex prop:finrec-naturality (1), foundations:transfer
@[implicit_reducible] noncomputable def verticalVer (H : Subgroup G) :
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    ModuleCat.of ℤ (Additive (Abelianization G)) ⟶
      ModuleCat.of ℤ (Additive (Abelianization ↥H)) :=
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  ModuleCat.ofHom (verLinear G H)

/-- **Vertical map 2** — `π : Hᵃᵇ → Gᵃᵇ` induced by the inclusion `H ↪ G`, i.e.
abelianization functoriality `Abelianization.map H.subtype` (as a `ℤ`-linear map
on the `Additive`-abelianizations).  This is the left vertical of clause 2
(`it:finrec-nat-cor`). -/
-- blueprint.tex prop:finrec-naturality (2) (π induced by H ↪ G)
@[implicit_reducible] noncomputable def verticalPi (H : Subgroup G) :
    ModuleCat.of ℤ (Additive (Abelianization ↥H)) ⟶
      ModuleCat.of ℤ (Additive (Abelianization G)) :=
  ModuleCat.ofHom (MonoidHom.toAdditive (Abelianization.map H.subtype)).toIntLinearMap

omit [Finite G] [DecidableEq G] in
/-- `verticalPi` is the `ModuleCat` image of `CFT.Foundations.piLinear`: the API lemma
consumers rewrite with instead of unfolding `piLinear`. -/
theorem verticalPi_eq_ofHom_piLinear (H : Subgroup G) :
    verticalPi H = ModuleCat.ofHom (piLinear G H) := rfl

/-- **Vertical map 3** — the inclusion `C^G/N_G C → C^H/N_H C` induced by
`C^G ↪ C^H`: the degree-`0` Tate restriction `tateRes C H 0` transported through
`tateCohomologyIsoNormQuotient` on both ends.  This is the right vertical of
clause 1 (`it:finrec-nat-ver`). -/
-- blueprint.tex prop:finrec-naturality (1) (inclusion C^G ↪ C^H on norm quotients)
@[implicit_reducible] noncomputable def verticalInclNorm (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    cokernel (tateH0Norm C) ⟶ cokernel (tateH0Norm (Rep.res H.subtype C)) :=
  letI : Fintype ↥H := Fintype.ofFinite _
  (tateCohomologyIsoNormQuotient C).inv ≫ tateRes C H 0 ≫
    (tateCohomologyIsoNormQuotient (Rep.res H.subtype C)).hom

/-- **Vertical map 4** — the corestriction/norm `cor^H_G : Ĥ⁰(H,C) → Ĥ⁰(G,C)` on
the norm quotients: the degree-`0` Tate corestriction `tateCor C H 0` transported
through `tateCohomologyIsoNormQuotient` on both ends.  This is the right vertical
of clause 2 (`it:finrec-nat-cor`). -/
-- blueprint.tex prop:finrec-naturality (2) (cor^H_G on norm quotients)
noncomputable def verticalCorNorm (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    cokernel (tateH0Norm (Rep.res H.subtype C)) ⟶ cokernel (tateH0Norm C) :=
  letI : Fintype ↥H := Fintype.ofFinite _
  (tateCohomologyIsoNormQuotient (Rep.res H.subtype C)).inv ≫ tateCor C H 0 ≫
    (tateCohomologyIsoNormQuotient C).hom

omit [DecidableEq G] in
/-- Unfolding equation of `verticalCorNorm`: the API lemma consumers rewrite with. -/
theorem verticalCorNorm_eq (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    verticalCorNorm C H = (tateCohomologyIsoNormQuotient (Rep.res H.subtype C)).inv ≫
      tateCor C H 0 ≫ (tateCohomologyIsoNormQuotient C).hom := rfl

/-! ## Source-end degree-`0` naturality glue (`finrec-4-5-1`)

Naturality of the Tate corestriction `tateCor` in the *module* argument, and its
specialization to the degree-`0` evaluation-unit iso `tateZeroEvalIso`.  This is
the source-end glue lemma of `rem:finrec-naturality-lean`: on `Ĥ⁰(-, Hom(ℤ,C))`
the corestriction of `Hom(ℤ,C)` transported through `tateZeroEvalIso` on both
ends is the corestriction of `C`, because `evalZC` is natural in the group and
`tateCor` is natural in the coefficient module. -/

omit [DecidableEq G] in
/-- **Deliverable (`finrec-4-5-1`): source-end degree-`0` glue.**  On
`Ĥ⁰(-, Hom(ℤ,C))` the Tate corestriction of `Hom(ℤ,C) = (ihom ℤ).obj C`
transported through the degree-`0` evaluation-unit iso `tateZeroEvalIso`
(the `G`-level end) and its `H`-level analogue equals the Tate corestriction of
`C`.  Immediate from `tateCor_naturality` at `ψ = evalZC C`, since
`tateZeroEvalIso C = Ĥ⁰(evalZC C)` and `evalZC` is natural in the group.  This is
the source-end half feeding `verticalCorNorm` in the cor/norm square
(`it:finrec-nat-cor`, `rem:finrec-naturality-lean`). -/
-- blueprint.tex rem:finrec-naturality-lean — degree-0 source-end cor naturality glue
lemma tateCor_tateZeroEvalIso_naturality (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    ((tateCohomologyFunctor (R := ℤ) (G := ↥H) 0).mapIso
          ((Rep.resFunctor H.subtype).mapIso (evalZC C))).inv
        ≫ tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0
        ≫ (tateZeroEvalIso C).hom
      = tateCor C H 0 := by
  let : Fintype ↥H := Fintype.ofFinite _
  have hnat := tateCor_naturality (evalZC C).hom H 0
  rw [Iso.inv_comp_eq]
  -- `tateZeroEvalIso C = (tateCohomologyFunctor 0).mapIso (evalZC C)`, so both
  -- `.hom`s are the corresponding functor images; the goal is exactly `hnat`.
  exact hnat

/-! ## Clauses 1 and 2 of `prop:finrec-naturality` (statements) -/

/-! **Clause 1 — transfer/verlagerung square** (`it:finrec-nat-ver`) and its
reciprocity-homomorphism form are `naturality_ver_square` / `naturality_ver_rec`
in `CFT/FiniteReciprocity/NakayamaMapNaturality.lean` (task `finrec-4-4-4`): they
assemble the three factor-naturality lemmas `tateZeroEvalIso_tateRes`,
`tnZeroDual_naturality_res_corDual` (both defined there) and
`tnTargetDual_dual_tateCor_eq_verLinear` (below).  They live downstream because
two of the three factors do; the statements only mention data introduced here
(`verticalVer`, `rhoHNormQuot`, `rhoNormQuot`, `verticalInclNorm`,
`reciprocityIso`). -/

/-! ## Factor 3 (`finrec-4-4-3`) -/

/-- The forward `eqToIso` on `ModuleCat ℤ` (mediating a `Subsingleton` `Module ℤ`
diamond on a fixed carrier) is the identity on elements. -/
private theorem eqToIso_hom_apply {A : Type} [AddCommGroup A] {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).hom) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

/-- The inverse `eqToIso` on `ModuleCat ℤ` is the identity on elements. -/
private theorem eqToIso_inv_apply {A : Type} [AddCommGroup A] {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).inv) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

/-- Abbreviation for the degree-`2` Tate–group comparison iso on the trivial
`ℤ`-module of the group `K`, as a `ℤ`-linear equivalence
`Ĥ²(K, ℤ) ≃ₗ H²(K, ℤ)`. -/
@[implicit_reducible] private noncomputable def compZ (K : Type) [Group K] [Finite K] :
    tateCohomology (Zrep (G := K)) 2 ≃ₗ[ℤ]
      groupCohomology (Zrep (G := K)) 2 :=
  (tateCohomologyIsoGroupCohomology (Zrep (G := K)) 2).toLinearEquiv

/-- Unfolding of `tnTargetDual` as a `ℤ`-linear map: on a character `w` of
`Ĥ²(K, ℤ)` it is `hTwoZDualIsoAbelianization` applied to `w ∘ (compZ K).symm`
(the `CharacterModule.congr` of the comparison iso). -/
private theorem tnTargetDual_toLinearEquiv_apply (K : Type) [Group K] [Finite K]
    (w : CharacterModule (tateCohomology (Zrep (G := K)) 2)) :
    (tnTargetDual (G := K)).toLinearEquiv w
      = (hTwoZDualIsoAbelianization K).toLinearEquiv
          (CharacterModule.dual (compZ K).symm.toLinearMap w) := by
  rw [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
  simp only [tnTargetDual, CategoryTheory.Iso.trans_hom]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    eqToIso_hom_apply, eqToIso_hom_apply]
  rfl

/-- The `symm` form of `tnTargetDual_toLinearEquiv_apply`. -/
private theorem tnTargetDual_toLinearEquiv_symm_apply (K : Type) [Group K] [Finite K]
    (a : Additive (Abelianization K)) :
    (tnTargetDual (G := K)).toLinearEquiv.symm a
      = CharacterModule.dual (compZ K).toLinearMap
          ((hTwoZDualIsoAbelianization K).toLinearEquiv.symm a) := by
  apply (tnTargetDual (G := K)).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, tnTargetDual_toLinearEquiv_apply]
  have hxy : (CharacterModule.dual (compZ K).symm.toLinearMap)
      ((CharacterModule.dual (compZ K).toLinearMap)
        ((hTwoZDualIsoAbelianization K).toLinearEquiv.symm a))
      = (hTwoZDualIsoAbelianization K).toLinearEquiv.symm a := by
    apply CharacterModule.ext; intro t
    change ((hTwoZDualIsoAbelianization K).toLinearEquiv.symm a)
        (compZ K ((compZ K).symm t)) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hxy, LinearEquiv.apply_symm_apply]

omit [DecidableEq G] in
-- BUMP: A.1 (`respectTransparency.types`): `compZ` / `Rep.res H.subtype Zrep ≡ Zrep ↥H`
-- carrier seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- The conjugate of the degree-`2` Tate corestriction by the Tate–group
comparison isos is the ordinary degree-`2` corestriction on the trivial module. -/
private theorem compZ_tateCor_compZ_symm (H : Subgroup G) [Finite ↑H]
    [Finite (G ⧸ H)] :
    (compZ G).toLinearMap.comp
        ((tateCor (Zrep (G := G)) H 2).hom.comp (compZ ↑H).symm.toLinearMap)
      = (cor (Rep.trivial ℤ G ℤ) H 2).hom := by
  have h := tateCor_comp_iso_hom (Zrep (G := G)) H 2
  have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
  apply LinearMap.ext; intro y
  have hx := key ((compZ ↑H).symm y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
  simp only [LinearMap.comp_apply, compZ]
  -- `compZ ↑H ((compZ ↑H).symm y) = y` collapses the right–hand side.
  have hy : (ConcreteCategory.hom
      (tateCohomologyIsoGroupCohomology (Rep.res H.subtype (Zrep (G := G))) 2).hom)
        ((compZ ↑H).symm y) = y := by
    change (compZ ↑H) ((compZ ↑H).symm y) = y
    rw [LinearEquiv.apply_symm_apply]
  rw [hy] at hx
  exact hx

/-- The dual corestriction `cor∨` on the Tate target `(Ĥ²(-, ℤ))ᵛ`: the Pontryagin
dual of the degree-`2` Tate corestriction `tateCor`. -/
@[implicit_reducible] noncomputable def corDualTate (H : Subgroup G) [Finite ↑H] :
    CharacterModule (tateCohomology (Zrep (G := G)) 2) →ₗ[ℤ]
      CharacterModule (tateCohomology
        (Rep.res H.subtype (Zrep (G := G))) 2) :=
  CharacterModule.dual (tateCor (Zrep (G := G)) H 2).hom

omit [DecidableEq G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Factor 3 of the Nakayama-map naturality** (`finrec-4-4-3`).
The target-end isomorphism `tnTargetDual : (Ĥ²(-, ℤ))ᵛ ≅ (-)ᵃᵇ` sends the dual
corestriction `cor∨` (the Pontryagin dual of the degree-`2` Tate corestriction
`tateCor`) to the transfer `Ver = verLinear`, i.e. the square

    (Ĥ²(G,ℤ))ᵛ --tnTargetDual--> Gᵃᵇ
        | (cor)∨                    | Ver
    (Ĥ²(H,ℤ))ᵛ --tnTargetDual--> Hᵃᵇ

commutes.  This is `CFT.Foundations.cor_dual_eq_transfer` (`foundations:transfer`)
transported through the degree-`2` Tate–group comparison
(`tateCor_comp_iso_hom`). -/
-- blueprint.tex prop:finrec-naturality it:finrec-nat-ver (factor 3),
-- foundations:transfer (cor∨ = Ver)
theorem tnTargetDual_dual_tateCor_eq_verLinear (H : Subgroup G) [H.FiniteIndex]
    [Finite ↑H] [Finite (G ⧸ H)] :
    ((tnTargetDual (G := ↑H)).toLinearEquiv.toLinearMap ∘ₗ corDualTate H ∘ₗ
          (tnTargetDual (G := G)).toLinearEquiv.symm.toLinearMap)
      = verLinear G H := by
  apply LinearMap.ext; intro a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [tnTargetDual_toLinearEquiv_symm_apply, tnTargetDual_toLinearEquiv_apply]
  -- Reduce to `cor_dual_eq_transfer` at `a`, peeling the common `hTwoZ_H` factor
  -- and collapsing the middle `dual(compZ_H.symm) ∘ cor∨ ∘ dual(compZ_G)` to `corDual`.
  have hcdt := congrFun (congrArg (⇑) (cor_dual_eq_transfer (G := G) H)) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcdt
  rw [corDual_def] at hcdt
  rw [← hcdt]
  congr 1
  apply CharacterModule.ext; intro t
  simp only [corDualTate, CharacterModule.dual_apply]
  exact congrArg _ (LinearMap.congr_fun (compZ_tateCor_compZ_symm H) t)

/-! ## Restriction / `π` mirror (target-end glue for clause 2)

The restriction-side analog of the corestriction factor-3 lemma above
(`finrec-4-5-2`).  It transports the foundations lemma
`CFT.Foundations.res_dual_eq_pi` (`foundations:H-2-ab`, the restriction mirror of
`cor_dual_eq_transfer`) from ordinary group cohomology `H²(-, ℤ)` to Tate
cohomology `Ĥ²(-, ℤ)` through the degree-`2` Tate–group comparison iso, whose
*restriction* compatibility is `CFT.Foundations.tateRes_comp_iso_hom`. -/

omit [DecidableEq G] in
/-- The conjugate of the degree-`2` Tate restriction by the Tate–group comparison
isos is the ordinary degree-`2` restriction on the trivial module.  Mirror of
`compZ_tateCor_compZ_symm`, using `tateRes_comp_iso_hom` in place of
`tateCor_comp_iso_hom`.  (The `Rep.res H.subtype (Zrep G)` vs `Zrep ↥H`
identification — restriction of the trivial module is trivial — is definitional,
so `compZ ↑H` lines up with the comparison iso on the restricted module.) -/
private theorem compZ_tateRes_compZ_symm (H : Subgroup G) [Finite ↑H]
    [Finite (G ⧸ H)] :
    (compZ ↑H).toLinearMap.comp
        ((tateRes (Zrep (G := G)) H 2).hom.comp (compZ G).symm.toLinearMap)
      = (res (Rep.trivial ℤ G ℤ) H 2).hom := by
  have h := tateRes_comp_iso_hom (Zrep (G := G)) H 2
  have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
  apply LinearMap.ext; intro x
  have hx := key ((compZ G).symm x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
  simp only [compZ]
  -- `compZ G ((compZ G).symm x) = x` collapses the right-hand side.
  have hgx : (ConcreteCategory.hom
      (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).hom)
        ((compZ G).symm x) = x := by
    change (compZ G) ((compZ G).symm x) = x
    rw [LinearEquiv.apply_symm_apply]
  rw [hgx] at hx
  exact hx

/-- The dual restriction `res∨` on the Tate target `(Ĥ²(-, ℤ))ᵛ`: the Pontryagin
dual of the degree-`2` Tate restriction `tateRes`. -/
@[implicit_reducible] noncomputable def resDualTate (H : Subgroup G) [Finite ↑H] :
    CharacterModule (tateCohomology
        (Rep.res H.subtype (Zrep (G := G))) 2) →ₗ[ℤ]
      CharacterModule (tateCohomology (Zrep (G := G)) 2) :=
  CharacterModule.dual (tateRes (Zrep (G := G)) H 2).hom

/-! ## Bridge lemmas for the middle factor (`finrec-4-5-4-1-1`)

The clause-(2) middle-factor proof `finrec-4-5-4-1-2` and the clause-(1) mirror
`finrec-4-4-2-2` both need to translate the *H-group* value of
`tnZeroDual_hom_apply` — stated in terms of the `↥H`-group `nakayamaPairing` and
the `↥H`-group `invTop` of the *restricted* module — into the objects used by
`CFT.TateNakayama.tn_nakayama_tate_naturality` clause (2) and
`zmodQZ_invTop_tateCor` (`finrec-4-5-3`), namely `nakayamaPairingRes` and
`inv C c hC hγ H`.  Both reconciliations rest on the canonical source/target
identifications, which hold *definitionally* (`Rep.res H.subtype (Zrep G)` is
`Zrep ↥H`, and `Rep.res H.subtype ((Rep.ihom (Zrep G)).obj C)` is
`(Rep.ihom (Zrep ↥H)).obj (Rep.res H.subtype C)` — both compute `Hom(ℤ, res C)`
with the conjugation-by-`res` action). -/

omit [DecidableEq G] in
/-- **Pairing bridge** (`finrec-4-5-4-1-1`, lemma 1).  At `i = 0, A = Zrep`, the
`↥H`-group Tate–Nakayama cup pairing `nakayamaPairing (Rep.res H.subtype C)
(Zrep ↥H) 0` of the restricted module coincides with the `H`-restricted pairing
`nakayamaPairingRes C (Zrep G) H 0`.  The domains agree definitionally under the
source identifications `Rep.res H.subtype ((Rep.ihom (Zrep G)).obj C) =
(Rep.ihom (Zrep ↥H)).obj (Rep.res H.subtype C)` (= `Hom(ℤ, res C)`) and
`Rep.res H.subtype (Zrep G) = Zrep ↥H`; both sides are `tateCup` of the same
evaluation pairing (`nakayamaPairingRes = tateCup … (resFunctor.map
(evalPairing A C))` vs `nakayamaPairing = tateCup … (evalPairing (res A)
(res C))`), and `resFunctor.map (evalPairing Zrep C) = evalPairing (Zrep ↥H)
(Rep.res H.subtype C)`. -/
-- blueprint.tex tn:nakayama-tate-naturality (i = 0, A = ℤ): H-group pairing ↔ nakayamaPairingRes
theorem nakayamaPairing_res_eq_nakayamaPairingRes (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    nakayamaPairing (Rep.res H.subtype C) (Zrep (G := ↥H)) 0
      = nakayamaPairingRes C (Zrep (G := G)) H 0 := by
  let : Fintype ↥H := Fintype.ofFinite _
  rfl

/-- **Invariant-map bridge** (`finrec-4-5-4-1-1`, lemma 2).  The `↥H`-group
`⊤`-instance invariant map `invTop (Rep.res H.subtype C) (resClassCocycle C c H)
…` (an `≃+ ZMod (#↥H)` on `Ĥ²(↥H, res_H C)`) coincides with the `G`-level
invariant map at the subgroup, `inv C c hC hγ H` (also an `≃+ ZMod (#↥H)` on the
same object `Ĥ²(↥H, res_H C)`).  This is the compatibility of the `⊤`-instance
of `CFT.TateNakayama.inv` (over the group `↥H`, module `Rep.res H.subtype C`)
with `inv` over `G` at `H`, transported along the canonical
`Ĥ²(⊤, res_H C) ≅ Ĥ²(↥H, res_H C)` identification and `#(⊤ : Subgroup ↥H) =
#↥H` — exactly the data packaged into `invTop` (`NakayamaMap.lean:105`). -/
-- blueprint.tex tn:cup-delta-gamma (inv): H-group invTop of res module ↔ inv C c hC hγ H
theorem invTop_res_eq_inv (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G)
    (x : letI : Fintype ↥H := Fintype.ofFinite _
      ↥(tateCohomology (Rep.res H.subtype C) 2)) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    invTop (Rep.res H.subtype C) (resClassCocycle C c H)
        (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H) x
      = inv C c hC hγ H x := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  classical
  -- Both sides are `≃+ ZMod (#↥H)` on the cyclic group `Ĥ²(↥H, res_H C)`, which
  -- is generated by the restricted fundamental class
  -- `γ_H = (tateRes C H 2) γ`.  An additive map out of a cyclic group is fixed
  -- by its value on a generator, so it suffices to check both maps send `γ_H`
  -- to the same value — and both send it to `1` by the fundamental-class
  -- normalisations `invTop_tateClass` / `inv_tateRes_class`.
  set γH : ↥(tateCohomology (Rep.res H.subtype C) 2) :=
    (tateRes C H 2).hom (tateClassOfCocycle C c) with hγH
  -- LHS normalisation: `invTop (res C) …  γ_H = 1`.
  have hf : invTop (Rep.res H.subtype C) (resClassCocycle C c H)
      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H) γH = 1 := by
    have h := invTop_tateClass (Rep.res H.subtype C) (resClassCocycle C c H)
      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)
    rw [resClassCocycle_spec C c H] at h
    rw [hγH]; exact h
  -- RHS normalisation: `inv C c hC hγ H γ_H = 1`.
  have hg : inv C c hC hγ H γH = 1 := by
    rw [hγH]; exact inv_tateRes_class C c hC hγ H
  -- `γ_H` generates `Ĥ²(↥H, res_H C)` (fundamental class), so `x = m • γ_H`.
  have hfH := tateRes_isFundamentalClass C hC (tateClassOfCocycle C c) hγ H
  -- (FACT-1/P4) dead: with `[Finite ↥H]` + uniform `Fintype.ofFinite` both witnesses coincide.
  have hx : x ∈ AddSubgroup.zmultiples γH := by
    rw [IsFundamentalClass] at hfH
    rw [hγH, hfH]; exact AddSubgroup.mem_top x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [← hm, map_zsmul, map_zsmul, hf, hg]

omit [DecidableEq G] in
/-- **Target-end glue for clause 2** (`finrec-4-5-2`).
The target-end isomorphism `tnTargetDual : (Ĥ²(-, ℤ))ᵛ ≅ (-)ᵃᵇ` sends the dual
restriction `res∨` (the Pontryagin dual of the degree-`2` Tate restriction
`tateRes`) to the inclusion-induced map `π = piLinear` (= `verticalPi`), i.e. the
square

    (Ĥ²(H,ℤ))ᵛ --tnTargetDual--> Hᵃᵇ
        | (res)∨                    | π
    (Ĥ²(G,ℤ))ᵛ --tnTargetDual--> Gᵃᵇ

commutes.  This is `CFT.Foundations.res_dual_eq_pi` (`foundations:H-2-ab`)
transported through the degree-`2` Tate–group comparison
(`tateRes_comp_iso_hom`).  Mirror of
`tnTargetDual_dual_tateCor_eq_verLinear`. -/
-- blueprint.tex prop:finrec-naturality (2) it:finrec-nat-cor (target-end glue),
-- foundations:H-2-ab (res∨ = π)
theorem tnTargetDual_dual_tateRes_eq_piLinear (H : Subgroup G) [H.FiniteIndex]
    [Finite ↑H] [Finite (G ⧸ H)]
    (a : Additive (Abelianization ↑H)) :
    (tnTargetDual (G := G)).toLinearEquiv
        ((resDualTate H) ((tnTargetDual (G := ↑H)).toLinearEquiv.symm a))
      = piLinear G H a := by
  rw [tnTargetDual_toLinearEquiv_symm_apply, tnTargetDual_toLinearEquiv_apply]
  -- Reduce to `res_dual_eq_pi` at `a`, peeling the common `hTwoZ_G` factor
  -- and collapsing the middle `dual(compZ_G.symm) ∘ res∨ ∘ dual(compZ_H)` to `resDual`.
  have hrdp := congrFun (congrArg (⇑) (res_dual_eq_pi (G := G) H)) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hrdp
  rw [resDual_def] at hrdp
  rw [← hrdp]
  congr 1
  apply CharacterModule.ext; intro t
  simp only [resDualTate, CharacterModule.dual_apply]
  exact congrArg _ (LinearMap.congr_fun (compZ_tateRes_compZ_symm H) t)

omit [DecidableEq G] in
/-- **Degree-cast compatibility of `tateCor`.**  The `eqToHom` transport along a
degree equality `h : m = n` commutes with the Tate corestriction `tateCor A H`.
Used in `tnZeroDual_naturality_cor_resDual` to reconcile the `0 + (2 - 0)` degree
of the Nakayama cup pairings with the literal `2` of the `tnZeroDual` invariant
map. -/
private theorem tateCor_hom_eqToHom_deg {A : Rep ℤ G} (H : Subgroup G) [Finite ↥H]
    {m n : ℤ} (h : m = n)
    (x : tateCohomology (Rep.res H.subtype A) m) :
    (eqToHom (congrArg (tateCohomology A) h)).hom ((tateCor A H m).hom x)
      = (tateCor A H n).hom
          ((eqToHom (congrArg (tateCohomology (Rep.res H.subtype A)) h)).hom x) := by
  subst h
  simp only [eqToHom_refl, ModuleCat.id_apply]

/-! ## Factor 2, clause-(2) mirror (`finrec-4-5-4-1`) -/

/-- **Factor-2 naturality square, clause-(2) mirror** (`prop:finrec-naturality`,
middle factor; `finrec-4-5-4-1`).  The Tate–Nakayama specialisation `tnZeroDual`
(`Ĥ⁰(-, Hom(ℤ,C)) ≅ (Ĥ²(-,ℤ))ᵛ`) intertwines the source-side Tate
*corestriction* `cor` (on `Ĥ⁰(-, Hom(ℤ,C))`) with the dual restriction
`res∨ = resDualTate = CharacterModule.dual (tateRes ℤ)` on the character-module
target `(Ĥ²(-,ℤ))ᵛ`:

    Ĥ⁰(H,Hom(ℤ,C)) --tnZeroDual--> (Ĥ²(H,ℤ))ᵛ
        | tateCor                       | (res)∨ = resDualTate
    Ĥ⁰(G,Hom(ℤ,C)) --tnZeroDual--> (Ĥ²(G,ℤ))ᵛ

This is the clause-(2) mirror of `tnZeroDual_naturality_res_corDual`
(`finrec-4-4-2`): it is clause (2) — the `cor` / `res∨` square — of
`CFT.TateNakayama.tn_nakayama_tate_naturality` at `i = 0, A = ℤ = Zrep`
(the fully-proved `cor(α̂ ∪ res y) = cor α̂ ∪ y` identity), transported through the
pieces of `tnZeroDual` (`tnZeroDual_hom_apply`) and reconciled with the
invariant-map compatibility `zmodQZ_invTop_tateCor` (`finrec-4-5-3`).

The two canonical identifications making the square typecheck hold definitionally,
exactly as in `tnZeroDual_naturality_res_corDual`. -/
-- blueprint.tex prop:finrec-naturality (factor 2) / tn:nakayama-tate-naturality (2)
-- rem:finrec-naturality-lean (route)
theorem tnZeroDual_naturality_cor_resDual (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫
        (tnZeroDual C c hC hγ).hom
      = (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
            (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).hom
          ≫ ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap := by
  -- Length (~70 lines): necessary — most of it is the two displayed character values
  -- `hL`/`hR` (instances of `tnZeroDual_hom_apply`, restated because the norm-quotient
  -- packaging needs them at the `≫`-composite spelling) and the degree-cast bookkeeping
  -- `keyeq`; the mathematics is `tn_nakayama_tate_naturality` (2). No further general lemma:
  -- the restatements are the API calls themselves. Strategy direct, not circular.
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  refine ModuleCat.hom_ext (LinearMap.ext (fun α => ?_))
  refine DFunLike.ext _ _ (fun y => ?_)
  -- LHS character value at `y`, via `tnZeroDual_hom_apply` for the `G`-side
  -- (source-side `cor` applied to `α` before the pairing).
  have hL :
      ((tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫
          (tnZeroDual C c hC hγ).hom).hom α) y
        = qModAddCircleEquiv
            (zmodQZ (G := G)
              (invTop C c hC hγ
                ((eqToHom (show tateCohomology C (0 + (2 - 0)) =
                    tateCohomology C 2 from by norm_num)).hom
                  ((nakayamaPairing C (Zrep (G := G)) 0).hom
                    ((tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0).hom α ⊗ₜ[ℤ] y))))) := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, tnZeroDual_hom_apply]
  -- RHS character value at `y`, via `tnZeroDual_hom_apply` for the `H`-side
  -- (`resDualTate = dual (tateRes ℤ)` pushes `y` to `tateRes y` on the `ℤ`-factor).
  have hR :
      (((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
            (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).hom ≫
          ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap).hom α) y
        = qModAddCircleEquiv
            (zmodQZ (G := ↥H)
              (invTop (Rep.res H.subtype C) (resClassCocycle C c H)
                  (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)
                ((eqToHom (show tateCohomology (Rep.res H.subtype C) (0 + (2 - 0)) =
                    tateCohomology (Rep.res H.subtype C) 2 from by norm_num)).hom
                  ((nakayamaPairing (Rep.res H.subtype C) (Zrep (G := ↥H)) 0).hom
                    (α ⊗ₜ[ℤ] (tateRes (Zrep (G := G)) H 2).hom y))))) := by
    -- `res∨ L = L ∘ tateRes` (Mathlib's `CharacterModule.dual`), across the definitional
    -- identification `Rep.res H.subtype (Zrep G) = Zrep ↥H` of the character's source.
    refine Eq.trans (b := (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
        (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).hom.hom α
          ((tateRes (Zrep (G := G)) H 2).hom y)) rfl ?_
    exact tnZeroDual_hom_apply (Rep.res H.subtype C) (resClassCocycle C c H)
      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H) α
      ((tateRes (Zrep (G := G)) H 2).hom y)
  -- The clause-(2) cup identity at `i = 0, A = ℤ` (`cor(α̂ ∪ res y) = cor α̂ ∪ y`).
  have key := (CFT.TateNakayama.tn_nakayama_tate_naturality C c hC hγ
    (Zrep (G := G)) H 0).2 α y
  -- Middle-factor reconciliation: all degree literals `2 - 0`, `0 + (2 - 0)` are
  -- definitionally `2`, so the `eqToHom` degree casts commute with `tateCor`
  -- (`tateCor_hom_eqToHom_deg`) and the corestricted pairing values coincide.
  have keyeq :
      (eqToHom (show tateCohomology C (0 + (2 - 0)) =
          tateCohomology C 2 from by norm_num)).hom
        ((nakayamaPairing C (Zrep (G := G)) 0).hom
          ((tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0).hom α ⊗ₜ[ℤ] y))
      = (tateCor C H 2).hom
          ((eqToHom (show tateCohomology (Rep.res H.subtype C) (0 + (2 - 0)) =
              tateCohomology (Rep.res H.subtype C) 2 from by norm_num)).hom
            ((nakayamaPairingRes C (Zrep (G := G)) H 0).hom
              (α ⊗ₜ[ℤ] (tateRes (Zrep (G := G)) H 2).hom y))) := by
    rw [← key]
    exact tateCor_hom_eqToHom_deg (A := C) H (by norm_num : (0 : ℤ) + (2 - 0) = 2) _
  -- Assemble: reduce both `tnZeroDual` values to character values (`hL`, `hR`),
  -- translate the `H`-group pieces of the RHS to the `res`-of-`G` pieces via the
  -- two bridge lemmas (`finrec-4-5-4-1-1`), move the corestriction across the
  -- invariant map with `zmodQZ_invTop_tateCor` (`finrec-4-5-3`), and finish with
  -- the clause-(2) reconciliation `keyeq`.
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [keyeq, zmodQZ_invTop_tateCor, nakayamaPairing_res_eq_nakayamaPairingRes]
  -- Remaining goal is `qMod(zmodQZ(inv C c hγ H ARG)) = qMod(zmodQZ(invTop (res C) ARG))`
  -- for the same argument `ARG`, i.e. `(invTop_res_eq_inv C c hC hγ H ARG).symm`
  -- wrapped by `qModAddCircleEquiv ∘ zmodQZ`.  After main's definition changes the
  -- kernel `whnf` check of this identical-shaped defeq blows up (see
  -- finrec-4-5-4-1-2-1); deferring the last reconciliation step.
  refine congrArg (fun z => qModAddCircleEquiv (zmodQZ z)) ?_
  exact (invTop_res_eq_inv C c hC hγ H _).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- **Middle + source squares of `naturality_cor_square`, combined** (`finrec-4-5-4-1`,
`finrec-4-5-1`): `res∨ ≫ tnZeroDual_G⁻¹ ≫ tateZeroEvalIso_G = tnZeroDual_H⁻¹ ≫
tateZeroEvalIso_H ≫ cor`, obtained from `tnZeroDual_naturality_cor_resDual` and
`tateCor_tateZeroEvalIso_naturality` by cancelling the iso `tnZeroDual_H`.  The gluing is
done in term mode (`Category.assoc`, `congrArg`): the composites cross the
`Rep.res H.subtype (Zrep G) = Zrep ↥H` identification, which is only definitional. -/
private theorem resDualTate_tnZeroDual_inv_tateZeroEvalIso (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap
        ≫ (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom
      = (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).inv
          ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom ≫ tateCor C H 0 := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have : H.FiniteIndex := inferInstance
  have hmid := tnZeroDual_naturality_cor_resDual C c hC hγ H
  -- Source-end square (`finrec-4-5-1`).  `tateZeroEvalIso (res C)` is *definitionally*
  -- the restricted `mapIso` occurring in `hsrc`.
  have hsrc := tateCor_tateZeroEvalIso_naturality C H
  have hmapeq :
      ((tateCohomologyFunctor (R := ℤ) (G := ↥H) 0).mapIso
            ((Rep.resFunctor H.subtype).mapIso (evalZC C))).hom
        = (tateZeroEvalIso (Rep.res H.subtype C)).hom := rfl
  have e_src : tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫ (tateZeroEvalIso C).hom
      = (tateZeroEvalIso (Rep.res H.subtype C)).hom ≫ tateCor C H 0 := by
    have h := hsrc
    rw [Iso.inv_comp_eq] at h
    rw [hmapeq] at h
    exact h
  refine (Iso.cancel_iso_hom_left
    (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
      (isFundamentalClassRes C c hC hγ H)) _ _).1 ?_
  rw [Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ e_src
  calc (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).hom
          ≫ (ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap
              ≫ (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)
      = ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).hom
            ≫ ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap)
          ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        (Category.assoc
          (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).hom
          (ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap)
          ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)).symm
    _ = (tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫ (tnZeroDual C c hC hγ).hom)
          ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        congrArg (fun f => f ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)) hmid.symm
    _ = tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0
          ≫ ((tnZeroDual C c hC hγ).hom ≫ (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        Category.assoc (tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0)
          (tnZeroDual C c hC hγ).hom
          ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)
    _ = tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫ (tateZeroEvalIso C).hom :=
        congrArg (tateCor ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫ ·)
          (Iso.hom_inv_id_assoc (tnZeroDual C c hC hγ) (tateZeroEvalIso C).hom)

omit [DecidableEq G] in
/-- **Target-end square of `naturality_cor_square`** (`finrec-4-5-2`):
`π ≫ tD_G⁻¹ = tD_H⁻¹ ≫ res∨`. -/
private theorem verticalPi_tnTargetDual_inv (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    verticalPi H ≫ (tnTargetDual (G := G)).inv
      = (tnTargetDual (G := ↥H)).inv
          ≫ ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  rw [verticalPi_eq_ofHom_piLinear]
  refine ModuleCat.hom_ext (LinearMap.ext (fun a => ?_))
  have hpt := tnTargetDual_dual_tateRes_eq_piLinear (G := G) H a
  have h2 := congrArg (tnTargetDual (G := G)).toLinearEquiv.symm hpt
  rw [LinearEquiv.symm_apply_apply] at h2
  simp only at h2 ⊢
  exact h2.symm

/-- **The rho square of `naturality_cor_square`**: `π ≫ ρ_G = ρ_H ≫ cor` on `Ĥ⁰`, chaining
the target square `verticalPi_tnTargetDual_inv` with the combined middle + source square
`resDualTate_tnZeroDual_inv_tateZeroEvalIso`. -/
private theorem verticalPi_rho_hom (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    verticalPi H ≫ (rho C c hC hγ).hom
      = (rho (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
            (isFundamentalClassRes C c hC hγ H)).hom ≫ tateCor C H 0 := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  have e_target := verticalPi_tnTargetDual_inv (G := G) H
  have e_combined := resDualTate_tnZeroDual_inv_tateZeroEvalIso C c hC hγ H
  simp only [rho, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  calc verticalPi H
          ≫ ((tnTargetDual (G := G)).inv
              ≫ (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)
      = (verticalPi H ≫ (tnTargetDual (G := G)).inv)
          ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        (Category.assoc _ _ _).symm
    _ = ((tnTargetDual (G := ↥H)).inv
            ≫ ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap)
          ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        congrArg (· ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom)) e_target
    _ = (tnTargetDual (G := ↥H)).inv
          ≫ (ModuleCat.ofHom (resDualTate H).toAddMonoidHom.toIntLinearMap
              ≫ (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom) :=
        Category.assoc _ _ _
    _ = (tnTargetDual (G := ↥H)).inv
          ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom ≫ tateCor C H 0) :=
        congrArg ((tnTargetDual (G := ↥H)).inv ≫ ·) e_combined

/-- **Clause 2 — corestriction/norm square** (`it:finrec-nat-cor`).  For a
subgroup `H ⊆ G` the square

    Hᵃᵇ ---- ρ_H ----> C^H/N_H C
     |                   |
    π                cor^H_G
     v                   v
    Gᵃᵇ ---- ρ_G ----> C^G/N_G C

commutes, i.e. `ρ_G ∘ π = cor^H_G ∘ ρ_H`, where `π = verticalPi` is induced by
`H ↪ G` and `cor^H_G = verticalCorNorm` is the corestriction on the norm
quotients.  Stated at `i = 0, A = ℤ`. -/
-- blueprint.tex prop:finrec-naturality it:finrec-nat-cor (cor/norm square)
theorem naturality_cor_square (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    verticalPi H ≫ (rhoNormQuot C c hC hγ).hom
      = (rhoHNormQuot C c hC hγ H).hom ≫ verticalCorNorm C H := by
  -- Assembly of the target (`finrec-4-5-2`), middle (`finrec-4-5-4-1`) and source
  -- (`finrec-4-5-1`) squares into the rho square `verticalPi_rho_hom`, then cancel the
  -- `tateCohomologyIsoNormQuotient` isos.  No fresh cohomology.
  -- `rhoHNormQuot` canonicalises `DecidableEq ↥H` to `Classical.decEq`, matching the factor
  -- lemmas, so the two `rho (res C)` terms are syntactically equal.  The API lemmas
  -- `rhoHNormQuot_hom` / `verticalCorNorm_eq` are used instead of `simp only [rhoHNormQuot,
  -- verticalCorNorm]`, whose recorded unfolding made the proof term a default-transparency seam.
  rw [rhoHNormQuot_hom, verticalCorNorm_eq, rhoNormQuot, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc, reassoc_of% verticalPi_rho_hom C c hC hγ H]

/-- **Clause 2 — reciprocity-homomorphism form** (`it:finrec-nat-cor`).
Equivalent to `naturality_cor_square` via the inverse isomorphisms: the
reciprocity isomorphisms intertwine the corestriction/norm `cor^H_G` and `π`,
i.e. `rec_G(N_H^G α) = π(rec_H α)` (reading `cor` on norm quotients as the norm
`N_H^G`). -/
-- blueprint.tex prop:finrec-naturality it:finrec-nat-cor (rec_G(N_H^G α) = π(rec_H α))
theorem naturality_cor_rec (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    verticalCorNorm C H ≫ (reciprocityIso C c hC hγ).hom
      = (rhoHNormQuot C c hC hγ H).symm.hom ≫ verticalPi H := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- Equivalent to the square `naturality_cor_square` by cancelling the
  -- isomorphisms `ρ_G = rhoNormQuot` (whose inverse is `reciprocityIso`) and
  -- `ρ_H = rhoHNormQuot`.  Left-composing the goal with the iso `ρ_H.hom` and
  -- using the square turns it into `ρ_G.hom ≫ ρ_G.inv = id`.
  have hsq := naturality_cor_square C c hC hγ H
  refine (CategoryTheory.Iso.cancel_iso_hom_left (rhoHNormQuot C c hC hγ H) _ _).1 ?_
  rw [← Category.assoc, ← hsq]
  simp [reciprocityIso]

/-! ## Characterization of fundamental classes -/

omit [DecidableEq G] in
/-- **Change of fundamental class, characterization** (clause `it:finrec-nat-gamma`
of `prop:finrec-naturality`).  The fundamental classes of a class module `C` are
exactly the generators of the cyclic group `Ĥ²(G, C)` of order `#G`
(`natCard_tateCohomology_two`).  Consequently any two fundamental classes `γ, γ'`
differ by an integer scalar `m` coprime to `#G`: `γ' = m • γ`.

The coprimality side condition is essential and is stated exactly: `m` is coprime
to `#G` (as `m.natAbs.Coprime (Nat.card G)`), matching `\gcd(m, \#G) = 1`. -/
-- blueprint.tex prop:finrec-naturality, it:finrec-nat-gamma (γ' = mγ, gcd(m,#G)=1)
theorem exists_coprime_smul_of_isFundamentalClass
    (hC : IsClassModule C)
    {γ γ' : ↥(tateCohomology C 2)}
    (hγ : IsFundamentalClass C γ) (hγ' : IsFundamentalClass C γ') :
    ∃ m : ℤ, Nat.Coprime m.natAbs (Nat.card G) ∧ γ' = m • γ := by
  -- Length (~45 lines): necessary — generator ⇒ multiple (`hmem`), equal orders (`hordγ`,
  -- `hordγ'`), then the coprimality from `addOrderOf_nsmul`; each step is one Mathlib lemma
  -- on cyclic groups. No construction issue; strategy direct, not circular.
  classical
  -- `Ĥ²(G,C)` is finite of cardinality `#G` (`natCard_tateCohomology_two`).
  have hcardA : Nat.card ↥(tateCohomology C 2) = Nat.card G :=
    natCard_tateCohomology_two C hC
  have : Finite ↥(tateCohomology C 2) :=
    Nat.finite_of_card_ne_zero (by rw [hcardA]; exact Nat.card_pos.ne')
  -- `γ` generates the whole group, so `γ' ∈ zmultiples γ`: `γ' = m • γ` for some `m`.
  have hmem : γ' ∈ AddSubgroup.zmultiples γ := by
    rw [(isFundamentalClass_iff _ _).1 hγ]; exact AddSubgroup.mem_top _
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  refine ⟨m, ?_, hm.symm⟩
  -- Both generators have additive order `#(Ĥ²) = #G`.
  have hordγ : addOrderOf γ = Nat.card G := by
    rw [← Nat.card_zmultiples γ, (isFundamentalClass_iff _ _).1 hγ, AddSubgroup.card_top, hcardA]
  have hordγ' : addOrderOf γ' = Nat.card G := by
    rw [← Nat.card_zmultiples γ', (isFundamentalClass_iff _ _).1 hγ', AddSubgroup.card_top, hcardA]
  -- `addOrderOf (m • γ) = addOrderOf (m.natAbs • γ)` (sign is irrelevant).
  have habs : addOrderOf (m • γ) = addOrderOf (m.natAbs • γ) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [natCast_zsmul]
    · conv_lhs => rw [h]
      rw [neg_zsmul, addOrderOf_neg, natCast_zsmul]
  -- `addOrderOf (n • γ) = addOrderOf γ / gcd (addOrderOf γ) n`.
  have hnsmul : addOrderOf (m.natAbs • γ)
      = addOrderOf γ / Nat.gcd (addOrderOf γ) m.natAbs := addOrderOf_nsmul γ
  -- Combine: `#G = #G / gcd(#G, m.natAbs)`.
  have hkey : Nat.card G = Nat.card G / Nat.gcd (Nat.card G) m.natAbs := by
    have h1 : addOrderOf γ' = addOrderOf γ / Nat.gcd (addOrderOf γ) m.natAbs := by
      rw [← hm, habs, hnsmul]
    rw [hordγ', hordγ] at h1
    exact h1
  -- With `#G > 0` and `gcd ∣ #G`, `#G = #G / gcd` forces `gcd = 1`.
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hdvd : Nat.gcd (Nat.card G) m.natAbs ∣ Nat.card G := Nat.gcd_dvd_left _ _
  have hmul : Nat.card G * Nat.gcd (Nat.card G) m.natAbs = Nat.card G := by
    nth_rewrite 1 [hkey]
    exact Nat.div_mul_cancel hdvd
  have hg1 : Nat.gcd (Nat.card G) m.natAbs = 1 := by
    have : Nat.card G * Nat.gcd (Nat.card G) m.natAbs = Nat.card G * 1 := by
      rw [mul_one]; exact hmul
    exact Nat.eq_of_mul_eq_mul_left hpos this
  -- `Nat.Coprime m.natAbs (#G)` is `gcd m.natAbs (#G) = 1`.
  rw [Nat.Coprime, Nat.gcd_comm]
  exact hg1

/-! ## Rescaling of the Nakayama map -/

variable (c c' : cocycles₂ C)

-- blueprint.tex prop:finrec-naturality, it:finrec-nat-gamma (inv = m·inv')
/-- **Invariant-map rescaling under change of fundamental class.**  If the classes
of `c, c'` are both fundamental with `[c'] = m • [c]` and `gcd(m, #G) = 1`, then the
whole-group invariant maps `invTop` attached to `c` and `c'` rescale by `m`:
`inv = m · inv'` on all of `Ĥ²(G, C)` (equivalently `inv' = m⁻¹ inv`, using that
`m` is a unit in `ZMod (#G)` by coprimality).  This is the reciprocity content of
`it:finrec-nat-gamma`: `inv` sends the fundamental class to `1 ∈ ZMod (#G)`, so
replacing `γ` by `γ' = m • γ` multiplies the invariant map by `m⁻¹`. -/
lemma invTop_smul_of_tateClass_smul
    (hC : IsClassModule C) (m : ℤ)
    (hm : Nat.Coprime m.natAbs (Nat.card G))
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (hγ' : IsFundamentalClass C (tateClassOfCocycle C c'))
    (hcc' : tateClassOfCocycle C c' = m • tateClassOfCocycle C c)
    (x : tateCohomology C 2) :
    invTop C c hC hγ x = m • invTop C c' hC hγ' x := by
  -- `hm` is part of the blueprint statement but not needed: the identity holds for every `m`
  -- (binder kept for the statement; `have _ := hm` silences the linter, TechDebt.md §21).
  have _ := hm
  -- `γ = [c]` generates `Ĥ²(G,C)` (`hγ`), so `x = k • γ` for some `k : ℤ`.
  have hxmem : x ∈ AddSubgroup.zmultiples (tateClassOfCocycle C c) := by
    rw [(isFundamentalClass_iff _ _).1 hγ]; exact AddSubgroup.mem_top _
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hxmem
  -- Key normalisation: `m • invTop c' (γ) = invTop c' (m • γ) = invTop c' (γ') = 1`.
  have hkey : m • invTop C c' hC hγ' (tateClassOfCocycle C c) = 1 := by
    rw [← map_zsmul, ← hcc', invTop_tateClass]
  -- Reduce to `γ` using `x = k • γ` and additivity of both invariant maps.
  rw [← hk, map_zsmul, map_zsmul, invTop_tateClass, smul_comm m k, hkey]

-- blueprint.tex thm:finrec-nakayama-map (Tate pairing non-degenerate over χ)
/-- **Non-degeneracy of the Tate pairing over the character variable.**  Two
classes `a, b ∈ Ĥ⁰(G, C)` that pair identically against every character
`χ ∈ H¹(G, ℚ/ℤ)` through `inv (a ∪ δχ)` (`invTop`/`nakayamaCup`/`deltaIso`) are
equal.  This is perfectness of the Tate–Nakayama pairing
`Ĥ⁰(G,C) × Ĥ²(G,ℤ) → ZMod (#G)` in the `Ĥ⁰` variable, transported through the
duality `H¹(G,ℚ/ℤ) ≅ Ĥ²(G,ℤ)` (`deltaIso`). -/
lemma nakayamaCup_invTop_injective
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (a b : tateCohomology C 0)
    (h : ∀ χ : groupCohomology (QZMod (G := G)) 1,
        invTop C c hC hγ
            ((nakayamaCup C).hom (a ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ))
          = invTop C c hC hγ
            ((nakayamaCup C).hom (b ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ))) :
    a = b := by
  classical
  -- The pairing hypothesis, transported from characters `χ` to arbitrary classes
  -- `β ∈ Ĥ²(G, ℤ)` via surjectivity of the duality iso `δ = deltaIso`.
  have hβ : ∀ β : tateCohomology (Zrep (G := G)) 2,
      invTop C c hC hγ ((nakayamaCup C).hom (a ⊗ₜ[ℤ] β))
        = invTop C c hC hγ ((nakayamaCup C).hom (b ⊗ₜ[ℤ] β)) := by
    intro β
    have hχ := h ((deltaIso (G := G)).toLinearEquiv.symm β)
    have hδ : (deltaIso (G := G)).hom.hom ((deltaIso (G := G)).toLinearEquiv.symm β) = β :=
      (deltaIso (G := G)).toLinearEquiv.apply_symm_apply β
    rwa [hδ] at hχ
  -- Round-trip identity for the degree-`0` evaluation-unit iso.
  have hrt : ∀ x : tateCohomology C 0,
      (tateZeroEvalIso C).hom.hom ((tateZeroEvalIso C).toLinearEquiv.symm x) = x :=
    fun x => (tateZeroEvalIso C).toLinearEquiv.apply_symm_apply x
  -- Value of the Tate–Nakayama duality iso `tnZeroDual` on the class
  -- `α = tateZeroEvalIso⁻¹ x`, re-expressed through the Nakayama cup pairing.
  have hval : ∀ (x : tateCohomology C 0)
      (β : tateCohomology (Zrep (G := G)) 2),
      (tnZeroDual C c hC hγ).hom.hom ((tateZeroEvalIso C).toLinearEquiv.symm x) β
        = qModAddCircleEquiv (zmodQZ (G := G)
            (invTop C c hC hγ ((nakayamaCup C).hom (x ⊗ₜ[ℤ] β)))) := by
    intro x β
    rw [tnZeroDual_hom_apply]
    have hcup := nakayamaCup_eq_evalPairing C ((tateZeroEvalIso C).toLinearEquiv.symm x) β
    rw [hrt] at hcup
    rw [hcup]
  -- `tnZeroDual` is an isomorphism, hence injective: the characters attached to
  -- `α_a := tateZeroEvalIso⁻¹ a` and `α_b := tateZeroEvalIso⁻¹ b` agree.
  have hchar : (tnZeroDual C c hC hγ).hom.hom ((tateZeroEvalIso C).toLinearEquiv.symm a)
      = (tnZeroDual C c hC hγ).hom.hom ((tateZeroEvalIso C).toLinearEquiv.symm b) := by
    ext β
    rw [hval, hval, hβ]
  have hαab : (tateZeroEvalIso C).toLinearEquiv.symm a
      = (tateZeroEvalIso C).toLinearEquiv.symm b :=
    (tnZeroDual C c hC hγ).toLinearEquiv.injective hchar
  exact (tateZeroEvalIso C).toLinearEquiv.symm.injective hαab

/-- **Change of fundamental class, rescaling of the Nakayama map** (clause
`it:finrec-nat-gamma` of `prop:finrec-naturality`).  If the classes of the
cocycles `c, c'` are both fundamental and related by `[c'] = m • [c]` with `m`
coprime to `#G`, then the Nakayama maps rescale by `m`:

    ρ'_G = m · ρ_G,

i.e. `(rho C c' hC hγ').hom.hom = (m : ℤ) • (rho C c hC hγ).hom.hom` as ℤ-linear
maps `Gᵃᵇ → Ĥ⁰(G, C)`.

Blueprint proof: the invariant maps rescale as `inv' = m⁻¹ inv` on the image
`(1/#G)ℤ/ℤ` (`invTop_smul_of_tateClass_smul`), and the characterizing identity
`finrec_nakayama_map_spec` (`χ(σ) = inv(ρ(σ) ∪ δχ)`, bilinear in `ρ`) together
with non-degeneracy of the Tate pairing (`nakayamaCup_invTop_injective`) forces
`ρ'_G = m ρ_G`.  The scalar `m` is only determined modulo the exponent of `Gᵃᵇ`,
but the displayed equation holds for the given integer `m`. -/
-- blueprint.tex prop:finrec-naturality, it:finrec-nat-gamma (ρ'_G = m ρ_G)
theorem rho_smul_of_tateClass_smul
    (hC : IsClassModule C) (m : ℤ)
    (hm : Nat.Coprime m.natAbs (Nat.card G))
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (hγ' : IsFundamentalClass C (tateClassOfCocycle C c'))
    (hcc' : tateClassOfCocycle C c' = m • tateClassOfCocycle C c) :
    (rho C c' hC hγ').hom.hom = (m : ℤ) • (rho C c hC hγ).hom.hom := by
  -- Reduce to a pointwise identity `ρ'(σ) = m · ρ(σ)` in `Ĥ⁰(G, C)`.
  ext σ
  change (rho C c' hC hγ').hom.hom σ = m • (rho C c hC hγ).hom.hom σ
  -- By non-degeneracy of the Tate pairing (over `χ`) it suffices to check that
  -- `ρ'(σ)` and `m · ρ(σ)` pair identically against every character.
  apply nakayamaCup_invTop_injective C c hC hγ
  intro χ
  -- The characterizing identity `χ(σ) = inv(ρ(σ) ∪ δχ)` for both `c` and `c'`.
  have hspec := finrec_nakayama_map_spec C c hC hγ σ χ
  have hspec' := finrec_nakayama_map_spec C c' hC hγ' σ χ
  -- LHS: rescale `inv = m·inv'` and use the identity for `c'` (same `χ(σ)`).
  rw [invTop_smul_of_tateClass_smul C c c' hC m hm hγ hγ' hcc', ← hspec']
  -- RHS: pull the scalar `m` out of `(m • ρ(σ)) ⊗ δχ` and use the identity for `c`.
  have hcup : (nakayamaCup C).hom
        ((m • (rho C c hC hγ).hom.hom σ) ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ)
      = m • (nakayamaCup C).hom
          ((rho C c hC hγ).hom.hom σ ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ) := by
    rw [← map_zsmul (nakayamaCup C).hom]
    congr 1
  rw [hcup, map_zsmul, ← hspec]

end CFT.FiniteReciprocity
