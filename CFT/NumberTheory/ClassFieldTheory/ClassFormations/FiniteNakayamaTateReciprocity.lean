/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity


/-!
# Finite-group heart of STEP B: the degree-0, `A = ℤ` NT Pontryagin iso is `ρ⁻¹`

For a **finite** group `Γ`, a class module `C' : Rep ℤ Γ` with fundamental cocycle
`c` (`hC : IsClassModule C'`, `hγ : IsFundamentalClass C' (tateClassOfCocycle C' c)`),
this file identifies the finite-group degree-`0`, `A = ℤ` Nakayama–Tate
Pontryagin isomorphism
```
nakayamaTatePontryaginEquiv C' c hC hγ Zrep 0 :
  Multiplicative Ĥ⁰(Γ, Hom(ℤ,C')) ≃* PontryaginDual (Multiplicative Ĥ²(Γ, ℤ))
```
with the **finite reciprocity isomorphism** `ρ⁻¹` (`ClassFieldTheory.reciprocityIso
= (rhoNormQuot _).symm`, `def:finrec-rec`), through the two definitional bridges of
the finite-reciprocity machinery:

* the **domain bridge** `tateZeroNormIso C' : Ĥ⁰(Γ,Hom(ℤ,C')) ≅ cokernel (tateH0Norm C')`
  (`= Ĥ⁰(Γ,C') = C'ᴳ/N_G C'`, `tateZeroEvalIso` composed with
  `tateCohomologyIsoNormQuotient`);
* the **codomain bridge** `tnTargetDual : (Ĥ²(Γ,ℤ))ᵛ ≅ Γᵃᵇ` (`foundations:H-2-ab`),
  transported through the Pontryagin / `CharacterModule` reconciliation
  `characterModulePontryaginDualEquiv`.

## Route (all pieces exist, no new axioms)

The two key facts:

* `nakayamaTateDualIso_zrep_zero_eq_tnZeroDual`
  (`CFT/ClassFormations/FiniteNakayamaTatePontryagin.lean`): the general-`i`,
  general-`A` `CharacterModule`-form iso specialises, at `i = 0`, `A' = Zrep`, to
  `ClassFieldTheory.tnZeroDual` — definitionally (`rfl`);
* `reciprocityIso_eq_bridged` (below): unfolding
  `reciprocityIso = (rhoNormQuot _).symm`, `rhoNormQuot = rho ≫
  tateCohomologyIsoNormQuotient`, `rho = tnTargetDual.symm ≪≫ tnZeroDual.symm ≪≫
  tateZeroEvalIso` gives
  `reciprocityIso = (tateZeroNormIso C').symm ≪≫ tnZeroDual _ ≪≫ tnTargetDual`.

Composing these, the NT Pontryagin iso, precomposed by the domain bridge and
postcomposed by the codomain bridge, is exactly `ρ⁻¹`
(`nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TateCohomology groupCohomology
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A
-- named `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteFiniteNakayamaTateReciprocity
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
variable (C' : Rep ℤ Γ) (c : cocycles₂ C')

/-- `Ĥ²(Γ, ℤ) = Ĥ²⁻⁰(Γ, ℤ)` is finite (`foundations:annihilation`); needed so the
Pontryagin / `CharacterModule` reconciliation `characterModulePontryaginDualEquiv`
applies to the codomain of `nakayamaTatePontryaginEquiv … Zrep 0`. -/
instance instFiniteTateZrepTwoMinusZero :
    Finite ↥(tateCohomology (Zrep (G := Γ)) (2 - 0)) :=
  TateCohomology.finite_tateCohomology (Zrep (G := Γ)) (2 - 0)

/-- **Iso-level identification of `ρ⁻¹`.** Unfolding the finite-reciprocity
machinery, the reciprocity isomorphism `ρ⁻¹ = reciprocityIso = (rhoNormQuot _).symm`
factors through the degree-`0` Tate/norm-quotient bridge `tateZeroNormIso C'` and
the `tn`-duality/`foundations:H-2-ab` isos `tnZeroDual` and `tnTargetDual`:
```
reciprocityIso C' c hC hγ
  = (tateZeroNormIso C').symm ≪≫ tnZeroDual C' c hC hγ ≪≫ tnTargetDual.
```
This is the genuine content of `def:finrec-rec` in `≅`-form: `ρ⁻¹` is the finite
Tate–Nakayama duality iso `tnZeroDual` (`= nakayamaTateDualIso … Zrep 0`) read
through the domain bridge `tateZeroNormIso` and the target bridge `tnTargetDual`. -/
-- blueprint.tex def:finrec-rec / thm:finrec-nakayama-map (ρ⁻¹ as bridged tnZeroDual)
theorem reciprocityIso_eq_bridged
    (hC : IsClassModule C') (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c)) :
    reciprocityIso C' c hC hγ
      = (tateZeroNormIso C').symm ≪≫ tnZeroDual C' c hC hγ ≪≫ tnTargetDual (G := Γ) := by
  simp only [reciprocityIso, rhoNormQuot, rho, tateZeroNormIso, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc]

-- `maxRecDepth` is raised for the final `exact`: the goal closes by a `rfl`-style
-- `AddEquiv.toMultiplicative`/`Multiplicative.ofAdd` defeq over the large composite
-- `charDual`/`tnTargetDual`/`ρ⁻¹` term, whose definitional unfolding is deep.
set_option maxRecDepth 4000 in
/-- **Finite-group heart of STEP B (`class-formations-10-1-2-2`).** For a finite
group `Γ` and a class module `C'` with fundamental cocycle `c`, the degree-`0`,
`A = ℤ` Nakayama–Tate Pontryagin isomorphism
`nakayamaTatePontryaginEquiv C' c hC hγ Zrep 0`, precomposed by the domain bridge
`tateZeroNormIso C'` and postcomposed by the codomain bridge (the Pontryagin /
`CharacterModule` reconciliation `characterModulePontryaginDualEquiv` followed by
`tnTargetDual`), equals the finite reciprocity isomorphism `ρ⁻¹`
(`ClassFieldTheory.reciprocityIso`, `def:finrec-rec`).

Concretely, as `MulEquiv`s
`Multiplicative Ĥ⁰(Γ,Hom(ℤ,C')) ≃* Multiplicative Γᵃᵇ`:
```
(NT).trans ((charDual).symm.trans (Multiplicative tnTargetDual))
  = (Multiplicative tateZeroNormIso).trans (Multiplicative ρ⁻¹).
```
The two `characterModulePontryaginDualEquiv` cancel, reducing the identity to
`nakayamaTateDualIso_zrep_zero_eq_tnZeroDual` and `reciprocityIso_eq_bridged`. -/
-- blueprint.tex tn:nakayama-tate / def:finrec-rec (i=0, A=ℤ: NT Pontryagin iso bridged = ρ⁻¹)
theorem nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso
    (hC : IsClassModule C') (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c)) :
    (nakayamaTatePontryaginEquiv C' c hC hγ (Zrep (G := Γ)) 0).trans
        ((characterModulePontryaginDualEquiv
            ↥(tateCohomology (Zrep (G := Γ)) (2 - 0))).symm.trans
          (AddEquiv.toMultiplicative (tnTargetDual (G := Γ)).toLinearEquiv.toAddEquiv))
      = (AddEquiv.toMultiplicative (tateZeroNormIso C').toLinearEquiv.toAddEquiv).trans
          (AddEquiv.toMultiplicative
            (reciprocityIso C' c hC hγ).toLinearEquiv.toAddEquiv) := by
  ext x
  -- The NT Pontryagin iso at `x` is `charDual` of the `tnZeroDual`-character of `x`;
  -- (`nakayamaTatePontryaginEquiv_apply_eq_characterModule`, then
  -- `nakayamaTateDualIso … Zrep 0 = tnZeroDual`).
  have hNT : nakayamaTatePontryaginEquiv C' c hC hγ (Zrep (G := Γ)) 0 x
      = characterModulePontryaginDualEquiv
          ↥(tateCohomology (Zrep (G := Γ)) (2 - 0))
          (Multiplicative.ofAdd
            ((tnZeroDual C' c hC hγ).toLinearEquiv.toAddEquiv (Multiplicative.toAdd x))) := by
    rw [nakayamaTatePontryaginEquiv_apply_eq_characterModule,
      nakayamaTateDualIso_zrep_zero_eq_tnZeroDual]
  -- Iso-level identity: `tateZeroNormIso ≪≫ ρ⁻¹ = tnZeroDual ≪≫ tnTargetDual`
  -- (`reciprocityIso_eq_bridged` + `tateZeroNormIso ≪≫ tateZeroNormIso.symm = id`).
  have hiso : tateZeroNormIso C' ≪≫ reciprocityIso C' c hC hγ
      = tnZeroDual C' c hC hγ ≪≫ tnTargetDual (G := Γ) := by
    rw [reciprocityIso_eq_bridged, Iso.self_symm_id_assoc]
  -- Apply `hiso` at the element `toAdd x` (composite `.toLinearEquiv.toAddEquiv`
  -- splits definitionally into the two factor applications).
  have key : (tnTargetDual (G := Γ)).toLinearEquiv
        ((tnZeroDual C' c hC hγ).toLinearEquiv (Multiplicative.toAdd x))
      = (reciprocityIso C' c hC hγ).toLinearEquiv
          ((tateZeroNormIso C').toLinearEquiv (Multiplicative.toAdd x)) :=
    (congrArg
      (fun i : tateCohomology ((Rep.ihom (Zrep (G := Γ))).obj C') 0 ≅
          ModuleCat.of ℤ (Additive (Group.Abelianization Γ)) =>
        i.toLinearEquiv (Multiplicative.toAdd x)) hiso).symm
  -- Assemble: expand the `trans`es, cancel `charDual`, reduce the `Multiplicative`
  -- bookkeeping, and finish with `key`.
  rw [MulEquiv.trans_apply, hNT, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply]
  -- `(AddEquiv.toMultiplicative e) a` is defeq to `ofAdd (e (toAdd a))`, so the goal
  -- is `Multiplicative.ofAdd` of `key`.
  exact congrArg Multiplicative.ofAdd key

end ClassFieldTheory
