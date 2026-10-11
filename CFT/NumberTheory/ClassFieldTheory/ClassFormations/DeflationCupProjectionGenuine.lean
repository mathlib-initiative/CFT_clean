/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeInflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionGenuinePairingBridge


/-!
# The genuine deflation–cup projection identity (uniform-in-modules predicate)

For a **surjection of finite groups** `π : Γ' ↠ Γ` with `H := π.ker ⊴ Γ'`
and `kerQuotEquiv π hπ : Γ'⧸H ≃* Γ`, this module supplies the *genuine* analogue
of `ClassFieldTheory.DeflCupAt`
(`CFT/ClassFormations/DeflationCupProjection.lean`): the deflation–cup projection
identity where the **deflated slot is a GENUINE `Γ'`-module** (with a nontrivial
`H`-action, *not* of the form `Rep.res π _`), the **second slot is an inflated
`Γ`-module** `Rep.res π A`, and the **output inflation** is the genuine-fine
`RelativeInflation.tateInflation H D` (rather than the honest surjection
inflation `tateSurjInflation`).

This is the engine that the genuine-fine deflation cup-projection
`ClassFieldTheory.nakayamaPairing_deflGenuine_eq`
(`FiniteNakayamaTatePontryaginNatDeflGenuineCup.lean`, whose proof is the
grandparent task `…-3-3-5-1-3`) must consume, and which the surjection-framework
`DeflCupAt`/`deflCupAt_all` cannot produce (the genuine `D` is not an inflated
module — its `H`-invariants are the strict subobject `≅ C ⊊ D`).

## The chosen quantification

The predicate `DeflCupGenuineAt π hπ p q …` is stated in the **specialized-uniform**
form of the task's two offered options: uniform over the `ℤ`-free f.g. `Γ`-module
`A` (which the dimension shifts move), the `Γ`-module `C`, the genuine `Γ'`-module
`D`, and the `C`-level compatible-pair identification
`ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D H`, with the deflated coefficient
`B := ihom(res π A) D`, target `T := D`, and the canonical *evaluation* pairings
`evalPairing A C` (downstairs, over `Γ`) / `evalPairing (res π A) D` (upstairs,
over `Γ'`).  The ihom-level coefficient descent is forced to the canonical
`genuinePhiOfPsi π hπ A D C ψ` (the ihom-lift of `ψ`), which is exactly the
compatibility making the identity TRUE — for an arbitrary descent the LHS varies
while the RHS is fixed (the `-3-3-5-1` CRUX).

Baking in the evaluation pairings and `genuinePhiOfPsi` avoids carrying a separate
pairing-compatibility hypothesis, and lets the dimension-shift descent steps
(`…-3-1-2`, `…-3-1-3`) feed the `(p, q)` hypothesis at the shifted `A`
exactly as `DeflCupAt`'s uniformity does, so the Tate-cup δ-machinery
(`IsTateCup.delta_left` / `IsTateCup.delta_right`) applies unchanged.

## Degree conventions

The deflated (genuine) first slot sits in the **non-positive** Tate range
`p ≤ 0`; the inflated second slot in the **cohomological** range `q ≥ 2`; and the
output degree `p + q ≥ 2` (always positive, so the positive-range output
inflation `RelativeInflation.tateInflation` is defined).  The consumer bidegree
is `(i, 2 - i)`, `i ≤ 0`, reached from the base `(0, 2)` by raising `q` (ascent,
`…-3-1-2`) and lowering `p` (descent, `…-3-1-3`).

## Main definitions

* `DeflCupGenuineAt` — the uniform-in-`(A, C, D, ψ)` genuine deflation–cup
  projection predicate at integer bidegree `(p, q)`.

## Main statements (base case)

The base slot `deflCupGenuine_base : DeflCupGenuineAt π hπ 0 2` (the `(0, 2)`
general-pairing base) is proved in
`ClassFieldTheory.DeflationCupProjectionGenuineDecoupledBase`, reduced
(machine-checked, no new axiom) via the fully-proved coupled↔decoupled bridge
`deflCupGenuineAt'_coupled` to the decoupled base `deflCupGenuine'_base`.  It
cannot live here because that bridge is strictly downstream of this module.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`tn:nakayama-tate` (dual form), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology groupCohomology

namespace ClassFieldTheory

-- Single canonical enumeration for every `Fintype` demand in this file (Mathlib's
-- `tateCohomology` needs `Fintype` where the binders are `[Finite _]`). The source carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids; a named `local instance` is `instanceReducible`, so it unfolds at `.implicit`
-- transparency (TechDebt.md Part II §21, "Replacing `attribute [local instance]
-- Fintype.ofFinite`").
noncomputable local instance instFintypeOfFiniteDeflationCupProjectionGenuine
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## The uniform genuine deflation–cup projection predicate -/

-- blueprint.tex eq:finrec-infl-cup — genuine deflation–cup projection identity
/-- **`DeflCupGenuineAt π hπ p q hp hq hpq`** asserts the *genuine* Tate
deflation–cup projection identity at integer bidegree `(p, q)`
(`p ≤ 0`, `2 ≤ q`, `2 ≤ p + q`), *uniformly* over all `ℤ`-free f.g. `Γ`-modules
`A`, `Γ`-modules `C`, genuine `Γ'`-modules `D`, and `C`-level compatible-pair isos
`ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D H` (`H := π.ker`):

  `inf_D^H ( ψ⁻transport ( defl_ψ(x) ∪_Γ y ) )  =  x ∪_{Γ'} inf_A(y)`
  in `Ĥ^{p+q}(Γ', D)`,

where
* `defl_ψ(x)` deflates `x ∈ Ĥᵖ(Γ', ihom(res π A, D))` to
  `Ĥᵖ(Γ, ihom(A, C))` via the genuine Hom-side deflation
  `finiteHeartHomDeflationGenuine π hπ A D C (genuinePhiOfPsi π hπ A D C ψ) p`
  (`ContinuousCohomology.deflation` over `H`, relabelled to `Γ` through the
  compatible pair `(kerQuotEquiv, genuinePhiOfPsi ψ)`);
* `∪_Γ` is the downstairs Tate cup `tateCup ihom(A,C) A C (TateCohomology.evalPairing A C) p q`;
* `ψ⁻transport = tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ (p+q)`
  transports `Ĥ^{p+q}(Γ, C)` to `Ĥ^{p+q}(Γ'⧸H, D^H)`;
* `inf_D^H = RelativeInflation.tateInflation H D (p+q)` inflates into
  `Ĥ^{p+q}(Γ', D)`;
* `∪_{Γ'}` is the upstairs Tate cup `tateCup ihom(res π A, D) (res π A) D
  (evalPairing (res π A) D) p q`;
* `inf_A(y) = tateSurjInflation π A q` inflates `y ∈ Ĥ^q(Γ, A)` to
  `Ĥ^q(Γ', res π A)`.

Mirrors `DeflCupAt` (orientation swapped: the deflated slot is the low-degree
first slot, the inflated slot the high-degree second slot) so that the
dimension-shift descent steps consume the Tate-cup δ-machinery unchanged. -/
-- `@[implicit_reducible]`: a transparent wrapper (a predicate whose body is the ∀-statement, as
-- `DeflCupAt`/`DeflCupGenuineAt'`), so consumers see through it at `.implicit`
-- (PORT_STANDARD rule 3).
@[implicit_reducible]
def DeflCupGenuineAt (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    (p q : ℤ) (hp : p ≤ 0) (hq : 2 ≤ q) (hpq : 2 ≤ p + q) : Prop :=
  ∀ (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (C : Rep ℤ Γ) (D : Rep ℤ Γ')
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (x : tateCohomology ((Rep.ihom (Rep.res π A)).obj D) p)
    (y : tateCohomology A q),
    haveI : NeZero (p + q).toNat := ⟨by omega⟩
    (RelativeInflation.tateInflation π.ker D (p + q).toNat).hom
        ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ
            ((p + q).toNat : ℤ)).hom
          ((eqToHom (show tateCohomology C (p + q)
              = tateCohomology C ((p + q).toNat : ℤ) from by
                rw [Int.toNat_of_nonneg (by omega)])).hom
            ((groupCohomology.tateCup ((Rep.ihom A).obj C) A C
                (TateCohomology.evalPairing A C) p q).hom
              ((finiteHeartHomDeflationGenuine π hπ A D C
                    (genuinePhiOfPsi π hπ A D C ψ) p hp).hom x ⊗ₜ[ℤ] y))))
      = (eqToHom (show tateCohomology D (p + q)
            = tateCohomology D ((p + q).toNat : ℤ) from by
              rw [Int.toNat_of_nonneg (by omega)])).hom
          ((groupCohomology.tateCup ((Rep.ihom (Rep.res π A)).obj D) (Rep.res π A) D
              (TateCohomology.evalPairing (Rep.res π A) D) p q).hom
            (x ⊗ₜ[ℤ] (tateSurjInflation π A q (by omega)).hom y))

/-! ## G2: reconciling `RelativeInflation.tateInflation` with `ContinuousCohomology.tateInf` -/

omit [DecidableEq Γ'] in
-- blueprint.tex foundations:inf (Def. 1.15) — G2 output-inflation reconciliation
/-- **G2 bridge.**  The genuine-fine relative Tate inflation
`RelativeInflation.tateInflation N M n` (`n : ℕ`) and the profinite normal-subgroup
Tate inflation `ContinuousCohomology.tateInf M N (n : ℤ)` (used by the deflation–cup
core `tateCup_deflation_cup`) are the *same map*: both are
`isoGC(M^N).hom ⪰ inf M N n ⪰ isoGC(M).inv`, since
`RelativeInflation.inflation N M n = (infNatTrans N n).app M` is defeq to
`TateCohomology.inf M N n` and the `tateInf` degree-cast `eqToHom`s collapse
(`(n : ℤ).toNat = n`).  This lets the genuine base's output inflation be rewritten
into the shape produced by the identity-pairing deflation–cup square. -/
theorem tateInflation_hom_eq_tateInf_hom (N : Subgroup Γ') [N.Normal] [Finite N]
    (M : Rep ℤ Γ') (n : ℕ) [NeZero n]
    (z : tateCohomology (Rep.quotientToInvariants M N) (n : ℤ)) :
    (RelativeInflation.tateInflation N M n).hom z
      = (ContinuousCohomology.tateInf M N (n : ℤ)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))).hom
            ((eqToHom (show tateCohomology (Rep.quotientToInvariants M N) (n : ℤ)
                = (tateCohomologyFunctor (n : ℤ)).obj (Rep.quotientToInvariants M N) from rfl)).hom
              z) := by
  simp only [RelativeInflation.tateInflation, RelativeInflation.inflation,
    ContinuousCohomology.tateInf, Int.toNat_natCast, eqToHom_refl, Category.id_comp,
    Category.comp_id, ModuleCat.comp_apply, ModuleCat.id_apply]
  rfl

/-! ## Base slot: the `(0, 2)` genuine deflation–cup identity

The coupled base slot `deflCupGenuine_base : DeflCupGenuineAt π hπ 0 2` is proved
in `ClassFieldTheory.DeflationCupProjectionGenuineDecoupledBase` rather than
here: it is discharged (machine-checked, no new axiom) from the decoupled base
`deflCupGenuine'_base` through the fully-proved coupled↔decoupled reconciliation
`deflCupGenuineAt'_coupled`, both of which live in the decoupled modules that are
strictly downstream of this file (placing the base here would create an import
cycle).  The only remaining mathematical `sorry` is the decoupled
representative-cochain core in `deflCupGenuine'_base`, owned by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-3-1-2-3-2`. -/

end ClassFieldTheory
