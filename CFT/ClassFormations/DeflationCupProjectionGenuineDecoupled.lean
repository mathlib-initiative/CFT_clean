/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationCupProjectionGenuine
import CFT.ClassFormations.DeflationCupProjection

/-!
# The DECOUPLED genuine deflation–cup projection predicate

For a **surjection of finite groups** `π : Γ' ↠ Γ` with `H := π.ker ⊴ Γ'`
and `kerQuotEquiv π hπ : Γ'⧸H ≃* Γ`, this module supplies the **decoupled**
analogue of `CFT.ClassFormations.DeflCupGenuineAt`
(`DeflationCupProjectionGenuine.lean`).

The coupled predicate `DeflCupGenuineAt` is uniform in a *single* `Γ`-module `A`
that appears in **both** cup slots — the deflated first slot as `ihom(res π A, D)`
(contravariant) and the inflated second slot as `res π A` (covariant).  That
single shared `A` admits *no* first-slot dimension shift compatible with its own
induction hypothesis (twice refuted; see the parent task notes), so the coupled
ladder cannot reach the consumer bidegrees `(i, 2 - i)`, `i ≤ 0`.

`DeflCupGenuineAt'` decouples the two cup slots, mirroring
`CFT.ClassFormations.DeflCupAt`
(`DeflationCupProjection.lean`, uniform over independent `X Y Z` + a general
pairing `φ : X ⊗ Y ⟶ Z`).  It is uniform over:

* a genuine first slot `B : Rep ℤ Γ'` with a base-side `Γ`-module `Bbar` and a
  compatible-pair iso `χ : Rep.res (kerQuotEquiv) Bbar ≅ Rep.quotientToInvariants B H` (its own
  genuine-deflation datum);
* an inflated second slot `A : Rep ℤ Γ` (`ℤ`-free f.g.), inflated via
  `tateSurjInflation`;
* a genuine target `D : Rep ℤ Γ'` with base-side `Dbar : Rep ℤ Γ` and compatible
  pair `chiD : Rep.res (kerQuotEquiv) Dbar ≅ Rep.quotientToInvariants D H`;
* a downstairs pairing `phibar : Bbar ⊗ A ⟶ Dbar` (over `Γ`) and an upstairs pairing
  `φ' : B ⊗ Rep.res π A ⟶ D` (over `Γ'`);
* a **pairing-compatibility** datum `hcompat` linking `φ'`, `phibar`, `χ`, `chiD` on
  the `H`-fixed layer (the analogue of what `genuinePhiOfPsi` bakes in for the
  coupled evaluation pairing).

Because each slot carries an *independent* module, each admits an independent
dimension shift — `B` over `Γ'`-native (its `ihom` middle is `Γ'`-induced, hence
Tate-acyclic) and `A` over `Γ` — which is what the sibling STEP tasks (`-3`)
exploit to traverse the `p + q = 2` diagonal to `(i, 2 - i)`.

## Main definitions

* `genuineDeflation` — the generic genuine quotient deflation
  `Ĥᵖ(Γ', B) ⟶ Ĥᵖ(Γ, Bbar)` for a compatible-pair datum `χ`; the generic form of
  `finiteHeartHomDeflationGenuine`.
* `DeflCupGenuineAt'` — the decoupled genuine deflation–cup projection predicate.

## Main statements

* `finiteHeartHomDeflationGenuine_eq_genuineDeflation` — the `rfl` reconciliation
  of `finiteHeartHomDeflationGenuine` with the generic `genuineDeflation`.
* `evalPairing_genuineFixed_bridge` — the fixed-layer pairing reconciliation
  (`tensorCoeff ≫ fixedRepMap (evalPairing (res π A) D)` equals the genuine-fine
  evaluation pairing through `genuineResIhomFixedIso`); the module-level content
  that lets the coupled evaluation instance satisfy the decoupled `hcompat`.
* `deflCupGenuineAt'_coupled` — the **bridge lemma**: instantiating
  `DeflCupGenuineAt'` at the coupled evaluation instance
  (`B := ihom(res π A) D`, `Bbar := ihom A C`, `χ := genuinePhiOfPsi ψ`,
  `Dbar := C`, `chiD := ψ`, `phibar := evalPairing A C`, `φ' := evalPairing (res π A) D`)
  recovers the coupled `DeflCupGenuineAt`.  This is what the combinator re-scope
  (`-4`) consumes.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`tn:nakayama-tate` (dual form), `cf:inv-map` (ii).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology CFT.Cup

namespace CFT.ClassFormations

/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `Fintype.ofFinite` local instance (rule 1). -/
private noncomputable local instance instFintypeOfFiniteDeflCupGenuineDecoupled
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## The generic genuine quotient deflation -/

-- blueprint.tex tn:nakayama-tate (dual form) — generic genuine deflation (norm over ker π)
/-- **Generic genuine quotient deflation.**  For a surjection `π : Γ' ↠ Γ`, a
genuine `Γ'`-module `B`, a base-side `Γ`-module `Bbar`, and a compatible-pair iso
`χ : Rep.res (kerQuotEquiv π hπ) Bbar ≅ Rep.quotientToInvariants B π.ker`, this is the genuine
quotient **deflation** `Ĥᵖ(Γ', B) ⟶ Ĥᵖ(Γ, Bbar)` (`p ≤ 0`): the honest Tate
deflation `CFT.ProfiniteCohomology.deflation B π.ker p` over the normal subgroup
`π.ker`, transported back to `Γ` along the compatible pair `(kerQuotEquiv π hπ, χ)`.

This is the generic form of `finiteHeartHomDeflationGenuine`
(`FiniteNakayamaTatePontryaginNatDeflGenuine.lean`), which is exactly this with
`B := ihom(res π A) D`, `Bbar := ihom A C`, `χ := φ` — see
`finiteHeartHomDeflationGenuine_eq_genuineDeflation`. -/
noncomputable def genuineDeflation (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (B : Rep ℤ Γ') (Bbar : Rep ℤ Γ)
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    (p : ℤ) (hp : p ≤ 0) :
    tateCohomology B p ⟶ tateCohomology Bbar p :=
  ProfiniteCohomology.deflation B π.ker p hp ≫
    (Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) χ p).inv

-- Transparent wrapper (PORT_STANDARD rule 3): the composite of the honest Tate deflation with the
-- inverse compatible-pair iso. Tagged so consumers see the composite at `.implicit`; see
-- `dashboard/definitions/CFT.ClassFormations.genuineDeflation.json`.
attribute [implicit_reducible] genuineDeflation

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- `finiteHeartHomDeflationGenuine` is the coupled `ihom`-instance of the generic
`genuineDeflation` (with `B := ihom(res π A) D`, `Bbar := ihom A C`, `χ := φ`).
Definitionally equal. -/
-- blueprint.tex tn:nakayama-tate (dual form) — reconciliation with the generic genuine deflation
theorem finiteHeartHomDeflationGenuine_eq_genuineDeflation (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (i : ℤ) (hi : i ≤ 0) :
    finiteHeartHomDeflationGenuine π hπ A D C φ i hi
      = genuineDeflation π hπ ((Rep.ihom (Rep.res π A)).obj D) ((Rep.ihom A).obj C) φ i hi :=
  rfl

/-! ## The decoupled genuine deflation–cup projection predicate -/

-- blueprint.tex eq:finrec-infl-cup — DECOUPLED genuine deflation–cup projection identity
/-- **`DeflCupGenuineAt' π hπ p q hp hq hpq`** asserts the *decoupled* genuine
Tate deflation–cup projection identity at integer bidegree `(p, q)`
(`p ≤ 0`, `2 ≤ q`, `2 ≤ p + q`), *uniformly* over an independent genuine first
slot `(B, Bbar, χ)`, an inflated `ℤ`-free f.g. second slot `A`, a genuine target
`(D, Dbar, chiD)`, and a pair of pairings `phibar : Bbar ⊗ A ⟶ Dbar` (over `Γ`),
`φ' : B ⊗ Rep.res π A ⟶ D` (over `Γ'`) satisfying the fixed-layer pairing
compatibility `hcompat`:

  `(χ.hom ⊗ (resFixedTrivIso).hom) ≫ tensorCoeff B (res π A) H ≫ fixedRepMap φ' H`
    `= (resFunctor e).map phibar ≫ chiD.hom`      (`e := kerQuotEquiv π hπ`, `H := π.ker`).

The identity asserted (for `x : Ĥᵖ(Γ', B)`, `y : Ĥ^q(Γ, A)`) is:

  `inf_D^H ( chiD-transport ( phibar-cup ( defl_χ(x) ∪_Γ y ) ) )
      = φ'-cup ( x ∪_{Γ'} inf_A(y) )`   in `Ĥ^{p+q}(Γ', D)`,

where `defl_χ = genuineDeflation π hπ B Bbar χ p`, `inf_A = tateSurjInflation π A q`,
`chiD-transport = tateCohomologyIsoOfCompatiblePair (kerQuotEquiv) chiD (p+q)`, and
`inf_D^H = RelativeInflation.tateInflation π.ker D (p+q).toNat`.

Mirrors `DeflCupGenuineAt` slot-for-slot (the coupled instance being
`B := ihom(res π A) D`, `Bbar := ihom A C`, `χ := genuinePhiOfPsi ψ`, `Dbar := C`,
`chiD := ψ`, `phibar := evalPairing A C`, `φ' := evalPairing (res π A) D`; see
`deflCupGenuineAt'_coupled`), but the two slots are now **independent** so each
admits an independent dimension shift. -/
-- `@[implicit_reducible]`: a transparent predicate wrapper (a `def` whose body is the
-- ∀-statement); consumers apply hypotheses of it (precedent: `DeflCupAt`).
@[implicit_reducible]
def DeflCupGenuineAt' (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    (p q : ℤ) (hp : p ≤ 0) (hq : 2 ≤ q) (hpq : 2 ≤ p + q) : Prop :=
  ∀ (B : Rep ℤ Γ') (Bbar : Rep ℤ Γ)
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (D : Rep ℤ Γ') (Dbar : Rep ℤ Γ)
    (chiD : Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar ≅ Rep.quotientToInvariants D π.ker)
    (phibar : Bbar ⊗ A ⟶ Dbar) (φ' : B ⊗ Rep.res π A ⟶ D)
    (_hcompat :
      MonoidalCategory.tensorHom χ.hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff B (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar ≫ chiD.hom)
    (x : tateCohomology B p)
    (y : tateCohomology A q),
    haveI : NeZero (p + q).toNat := ⟨by omega⟩
    (RelativeInflation.tateInflation π.ker D (p + q).toNat).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) chiD
            ((p + q).toNat : ℤ)).hom
          ((eqToHom (show tateCohomology Dbar (p + q)
              = tateCohomology Dbar ((p + q).toNat : ℤ) from by
                rw [Int.toNat_of_nonneg (by omega)])).hom
            ((CFT.Cup.tateCup Bbar A Dbar phibar p q).hom
              ((genuineDeflation π hπ B Bbar χ p hp).hom x ⊗ₜ[ℤ] y))))
      = (eqToHom (show tateCohomology D (p + q)
            = tateCohomology D ((p + q).toNat : ℤ) from by
              rw [Int.toNat_of_nonneg (by omega)])).hom
          ((CFT.Cup.tateCup B (Rep.res π A) D φ' p q).hom
            (x ⊗ₜ[ℤ] (tateSurjInflation π A q (by omega)).hom y))

/-! ## The fixed-layer pairing reconciliation and the coupled bridge lemma -/

-- blueprint.tex tn:nakayama-tate (dual form) — genuine fixed-layer evaluation pairing
omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Genuine fixed-layer evaluation pairing reconciliation.**  For a surjection
`π : Γ' ↠ Γ`, `A : Rep ℤ Γ`, `D : Rep ℤ Γ'`, the finite-layer coefficient leg
`tensorCoeff ≫ fixedRepMap (evalPairing (res π A) D)` on the `π.ker`-fixed layer —
with the second (inflated) factor identified via `resFixedTrivIso` — equals the
genuine-fine evaluation pairing `evalPairing (res e A) (Rep.quotientToInvariants D π.ker)` on the
first factor identified via `genuineResIhomFixedIso` (`e := kerQuotEquiv π hπ`).

This is the genuine analogue of `CFT.Duality.evalPairing_fixedLayer_coeff_square`
(which handles the pulled-back coarse case `res π C`); here the coefficient is the
genuine module `D`.  On underlying vectors both send `g ⊗ₜ a₀` to `g a₀`
(evaluation of the `π.ker`-invariant homomorphism at `a₀`): the tmul case rewrites
through the apply lemmas of `fixedRepMap`'s functor, `tensorCoeff`, `genuineResIhomFixedIso`
and `resFixedTrivIso`, the tensor-product factors carrying `Rep.hV2` explicitly. -/
theorem evalPairing_genuineFixed_bridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) (D : Rep ℤ Γ') :
    MonoidalCategory.tensorHom
          (genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).inv
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff ((Rep.ihom (Rep.res π A)).obj D) (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap
            (((Rep.ihom (Rep.res π A)).obj D) ⊗ Rep.res π A) D
            (CFT.TateNakayama.evalPairing (Rep.res π A) D) π.ker
      = CFT.TateNakayama.evalPairing (Rep.res (kerQuotEquiv π hπ).toMonoidHom A)
          (Rep.quotientToInvariants D π.ker) := by
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul g a₀ =>
    apply Subtype.ext
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    have hfix : ∀ z, ((fixedRepMap (((Rep.ihom (Rep.res π A)).obj D) ⊗ Rep.res π A) D
        (CFT.TateNakayama.evalPairing (Rep.res π A) D) π.ker).hom z).1
          = (CFT.TateNakayama.evalPairing (Rep.res π A) D).hom z.1 := fun _ => rfl
    have ht : (Rep.Hom.hom
        ((genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).inv ⊗ₘ
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom)) (g ⊗ₜ[ℤ] a₀)
        = @TensorProduct.tmul ℤ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _)
          ((genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).inv.hom g)
          ((resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom.hom a₀) := rfl
    rw [hfix, ht, tensorCoeff_hom_apply_tmul]
    change (show (Rep.res π A).V →ₗ[ℤ] D.V from
        ((genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).inv.hom g).1)
        ((resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom.hom a₀).1 = _
    rw [genuineResIhomFixedIso_inv_hom_apply_coe, resFixedTrivIso_hom_hom_apply]
    rfl

-- blueprint.tex eq:finrec-infl-cup — coupled-instance bridge for the decoupled predicate
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Coupled-instance bridge lemma.**  The decoupled predicate `DeflCupGenuineAt'`
implies the coupled predicate `DeflCupGenuineAt`: instantiating the decoupled
uniformity at the coupled evaluation instance
(`B := ihom(res π A) D`, `B̄ := ihom A C`, `χ := genuinePhiOfPsi ψ`,
`D̄ := C`, `χ_D := ψ`, `φ̄ := evalPairing A C`, `φ' := evalPairing (res π A) D`)
recovers the coupled deflation–cup identity.  The genuine deflation matches by
`finiteHeartHomDeflationGenuine_eq_genuineDeflation`, the cups/transports match
definitionally, and the pairing-compatibility hypothesis is discharged from the
genuine pairing bridge `genuinePhiOfPsi_evalPairing_bridge` combined with the
fixed-layer reconciliation `evalPairing_genuineFixed_bridge`.

This is the reduction that the combinator re-scope (`-4`) consumes to retire the
coupled predicate in favour of the decoupled engine. -/
theorem deflCupGenuineAt'_coupled (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] (p q : ℤ) (hp : p ≤ 0) (hq : 2 ≤ q) (hpq : 2 ≤ p + q)
    (H : DeflCupGenuineAt' π hπ p q hp hq hpq) :
    DeflCupGenuineAt π hπ p q hp hq hpq := by
  classical
  intro A _ _ C D ψ x y
  -- The pairing-compatibility hypothesis at the coupled evaluation instance.
  have hcompat :
      MonoidalCategory.tensorHom (genuinePhiOfPsi π hπ A D C ψ).hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff ((Rep.ihom (Rep.res π A)).obj D) (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap
            (((Rep.ihom (Rep.res π A)).obj D) ⊗ Rep.res π A) D
            (CFT.TateNakayama.evalPairing (Rep.res π A) D) π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map
            (CFT.TateNakayama.evalPairing A C)
          ≫ ψ.hom := by
    have hpre :
        MonoidalCategory.tensorHom (genuinePhiOfPsi π hπ A D C ψ).hom
            (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
          = MonoidalCategory.tensorHom
                ((genuinePhiOfPsi π hπ A D C ψ).hom ≫
                  (genuineResIhomFixedIso π (kerQuotEquiv π hπ)
                    (kerQuotEquiv_mk π hπ) A D).hom)
                (𝟙 (Rep.res (kerQuotEquiv π hπ).toMonoidHom A))
            ≫ MonoidalCategory.tensorHom
                (genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).inv
                (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    rw [← genuinePhiOfPsi_evalPairing_bridge π hπ A C D ψ,
      ← evalPairing_genuineFixed_bridge π hπ A D, ← Category.assoc, ← Category.assoc, hpre,
      Category.assoc, Category.assoc]
  -- Feed the decoupled predicate at the coupled instance and rewrite the deflation.
  have := H ((Rep.ihom (Rep.res π A)).obj D) ((Rep.ihom A).obj C)
    (genuinePhiOfPsi π hπ A D C ψ) A D C ψ
    (CFT.TateNakayama.evalPairing A C) (CFT.TateNakayama.evalPairing (Rep.res π A) D)
    hcompat x y
  rw [finiteHeartHomDeflationGenuine_eq_genuineDeflation]
  exact this

end CFT.ClassFormations
