/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionLeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TransportApi


/-!
# Specialization of the general-bidegree deflation–cup identity to Nakayama–Tate

blueprint.tex `eq:finrec-infl-cup` / `tn:nakayama-tate` (dual form).

This module discharges the inflation cup-pairing projection formula
`nakayamaPairing_inf_eq` — the general-`(i, A)` Hom-coefficient bidegree
`(i, 2 - i)` version of the blueprint deflation–cup identity — by specializing the
uniform-in-modules identity `deflCupAt_all π hπ i (2 - i)`
(`CFT/ClassFormations/DeflationCupProjectionLeg.lean`) at
`X = Hom(A, C) = (Rep.ihom A).obj C`, `Y = A`, `Z = C`, `φ = evalPairing A C`, and
reconciling the resulting identity with the finite-heart consumer's exact shape:

* on the `Γ` side the cup `tateCup Hom(A,C) A C (evalPairing A C) i (2 - i)` **is**
  `nakayamaPairing C A i` (definitional);
* on the `Γ'` side `nakayamaPairing (Rep.res π C) (Rep.res π A) i` is the cup at the
  coefficient `Hom(Rep.res π A, Rep.res π C)`, reconciled with the cup at the
  coefficient `Rep.res π Hom(A, C)` (the one appearing in `DeflCupAt`) via the
  restriction/internal-hom iso `resIhomIso π A C` and cup source-side naturality
  (`groupCohomology.tateCup_map_comp`);
* the Hom-side inflation `tateSurjInflation π Hom(A,C) i` is the reconciled
  inflation `finiteHeartHomInflationMul C π A i hi` (which packages
  `finiteHeartHomInflation ≫ resIhomIso` and `toMultiplicative`);
* the A-side deflation `tateSurjDeflation π hπ A (2 - i)` is the heart-side
  deflation `finiteHeartADeflation π hπ A i hi`
  (`tateSurjDeflation_eq_finiteHeartADeflation`);
* the output inflation `tateSurjInflation π C (i + (2 - i))` matches the consumer's
  `tateSurjInflation π C 2` modulo the degree bookkeeping `i + (2 - i) = 2`.

The proof is a cochain-level / cup route only (blueprint `rem:finrec-inflation-lean`);
there is no res/cor square and no deflation↔corestriction bridge.

**Home.**  `nakayamaPairing_inf_eq` is re-homed here (rather than in
`FiniteNakayamaTatePontryaginNat.lean`, where it originally carried the
`sorry -- proof: class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2`) because its proof
consumes `deflCupAt_all`, which lives in the `DeflationCupProjection*` chain that
imports `FiniteNakayamaTatePontryaginNat.lean`: proving it there would create an
import cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology groupCohomology

namespace ClassFieldTheory

-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1): Mathlib's
-- `tateCohomology` needs `Fintype` where the module's binders carry `[Finite _]`.
noncomputable local instance instFintypeOfFiniteDCPNakayama (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α


variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]

variable (C : Rep ℤ Γ)

-- blueprint.tex tn:nakayama-tate (dual form) — resIhomIso intertwines the two evaluation pairings
/-- **`resIhomIso` intertwines the restricted and native evaluation pairings.**
Precomposing the native evaluation pairing of the restricted modules
`TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)` with the coefficient reconciliation
`resIhomIso π A C` (on the first, `Hom`-factor, identity on the second) recovers
the restriction of the evaluation pairing on `Γ`,
`(Rep.resFunctor π).map (TateCohomology.evalPairing A C)`.  Both underlying maps are
`(f, a) ↦ f a` (restriction is strict monoidal on carriers and `resIhomIso.hom` is
the identity on the underlying `A.V →ₗ C.V`), so the identity is `Rep.hom_ext` +
`rfl`. -/
theorem resIhomIso_hom_evalPairing_cup {k : Type} [CommRing k] {H H' : Type}
    [Group H] [Group H'] (π : H' →* H) (A B : Rep k H) :
    MonoidalCategory.tensorHom (resIhomIso (k := k) π A B).hom (𝟙 (Rep.res π A))
        ≫ groupCohomology.evalPairing (Rep.res π A) (Rep.res π B)
      = (Rep.resFunctor π).map (groupCohomology.evalPairing A B) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro f a
  rfl

-- blueprint.tex tn:nakayama-tate (dual form) — ℤ-form of `resIhomIso_hom_evalPairing_cup`
omit [Finite Γ'] [Finite Γ] in
/-- The `ℤ`-specialization of `resIhomIso_hom_evalPairing_cup` for the
`TateCohomology.evalPairing` used by `nakayamaPairing` (definitionally equal to
`groupCohomology.evalPairing`). -/
theorem resIhomIso_hom_evalPairing (π : Γ' →* Γ) (A : Rep ℤ Γ) :
    MonoidalCategory.tensorHom (resIhomIso (k := ℤ) π A C).hom (𝟙 (Rep.res π A))
        ≫ TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)
      = (Rep.resFunctor π).map (TateCohomology.evalPairing A C) :=
  resIhomIso_hom_evalPairing_cup (k := ℤ) π A C

omit [Finite Γ] in
-- blueprint.tex tn:nakayama-tate (dual form) — coefficient reconciliation of the swapped pairing
/-- **Second-slot coefficient reconciliation of the swapped evaluation cup.**  Over `Γ'`, the
cup with the swapped native pairing `β ≫ evalPairing (Rep.res π A) (Rep.res π C)` (second
slot `Hom(res A, res C)`) at `u ⊗ α` equals the cup with the restricted swapped pairing
`res (β ≫ evalPairing A C)` (second slot `res Hom(A, C)`) at `u ⊗ map(resIhomIso⁻¹) α`.
Cup source-side naturality (`tateCup_map_comp`) along `𝟙 ⊗ resIhomIso.hom`, braiding
naturality and `resIhomIso_hom_evalPairing`. -/
theorem tateCup_swapEvalPairing_resIhomIso (π : Γ' →* Γ) (A : Rep ℤ Γ) (p q : ℤ)
    (u : ↥(tateCohomology (Rep.res π A) p))
    (α : ↥(tateCohomology ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) q)) :
    (tateCup (Rep.res π A) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) (Rep.res π C)
        ((β_ (Rep.res π A) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C))).hom
          ≫ TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)) p q).hom (u ⊗ₜ[ℤ] α)
      = (tateCup (Rep.res π A) (Rep.res π ((Rep.ihom A).obj C)) (Rep.res π C)
          ((Rep.resFunctor π).map
            ((β_ A ((Rep.ihom A).obj C)).hom ≫ TateCohomology.evalPairing A C)) p q).hom
          (u ⊗ₜ[ℤ] ((tateCohomologyFunctor q).map (resIhomIso (k := ℤ) π A C).inv).hom α) := by
  -- `Rep.res` is braided monoidal: restriction of the swapped pairing is the swapped
  -- restricted pairing; then the second-slot reconciliation of the swapped pairing.
  have hψrec : MonoidalCategory.tensorHom (𝟙 (Rep.res π A))
        (resIhomIso (k := ℤ) π A C).hom
        ≫ ((β_ (Rep.res π A) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C))).hom
            ≫ TateCohomology.evalPairing (Rep.res π A) (Rep.res π C))
      = (Rep.resFunctor π).map
          ((β_ A ((Rep.ihom A).obj C)).hom ≫ TateCohomology.evalPairing A C) := by
    have hres_ψ : (Rep.resFunctor π).map
          ((β_ A ((Rep.ihom A).obj C)).hom ≫ TateCohomology.evalPairing A C)
        = (β_ (Rep.res π A) (Rep.res π ((Rep.ihom A).obj C))).hom
            ≫ (Rep.resFunctor π).map (TateCohomology.evalPairing A C) := by
      rw [Functor.map_comp]
      congr 1
    rw [hres_ψ, ← Category.assoc, CategoryTheory.BraidedCategory.braiding_naturality,
      Category.assoc, resIhomIso_hom_evalPairing]
  -- `map(resIhomIso.hom)` sends the reconciled class back to `α`.
  have hαα : ((tateCohomologyFunctor q).map (resIhomIso (k := ℤ) π A C).hom).hom
      (((tateCohomologyFunctor q).map (resIhomIso (k := ℤ) π A C).inv).hom α) = α := by
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  -- Cup source-side naturality moving `resIhomIso.inv` off the second slot.
  have hmap := tateCup_map_comp (k := ℤ) (G := Γ')
    (Rep.res π A) (Rep.res π A)
    (Rep.res π ((Rep.ihom A).obj C)) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C))
    (Rep.res π C) (𝟙 (Rep.res π A)) (resIhomIso (k := ℤ) π A C).hom
    ((β_ (Rep.res π A) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C))).hom
      ≫ TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)) p q
  rw [hψrec] at hmap
  have happ := congrArg (fun m => ModuleCat.Hom.hom m
      (u ⊗ₜ[ℤ] ((tateCohomologyFunctor q).map (resIhomIso (k := ℤ) π A C).inv).hom α)) hmap
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    CategoryTheory.Functor.map_id, ModuleCat.id_apply] at happ
  rw [hαα] at happ
  exact happ

-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation across a degree relabel
/-- **Degree relabel of `tateSurjInflation`.**  For `m = n` (both `≥ 2`), the honest
surjection inflation at degree `n` is the degree-`m` inflation conjugated by the two
degree-cast `eqToHom`s.  Proof by `subst`.  This reconciles the uniform output
degree `i + (2 - i)` produced by `deflCupAt_all` with the consumer's degree `2`. -/
theorem tateSurjInflation_deg_cast (π : Γ' →* Γ) (M : Rep ℤ Γ) {m n : ℤ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m = n)
    (v : tateCohomology M m) :
    (tateSurjInflation π M m hm).hom v
      = (eqToHom (by rw [hmn] : tateCohomology (Rep.res π M) n
            = tateCohomology (Rep.res π M) m)).hom
          ((tateSurjInflation π M n hn).hom
            ((eqToHom (by rw [hmn] : tateCohomology M m
                = tateCohomology M n)).hom v)) := by
  subst hmn
  simp

-- blueprint.tex tn:nakayama-tate (dual form) — inflation cup-pairing projection formula across π
/-- **Inflation cup-pairing transport** (`tn:nakayama-tate` dual form) — the
general-`(i, A)` Hom-coefficient bidegree `(i, 2 - i)` version of the blueprint
deflation–cup identity `eq:finrec-infl-cup`, specialized from the uniform-in-modules
`deflCupAt_all`.  Pairing the coefficient-reconciled Hom-side inflation
`inf α = toAdd (finiteHeartHomInflationMul C π A i hi x)` against `y` over `Γ'`
equals the degree-`2` inflation of the `Γ`-side pairing of `α` against the A-side
deflation `finiteHeartADeflation π hπ A i hi y`:

  `inf α ∪_{Γ'} y = inf_C (α ∪_Γ deflation y)`   in `Ĥ²(Γ', Rep.res π C)`.

Proof: instantiate `deflCupAt_all π hπ i hi` at `X = Hom(A,C)`, `Y = A`, `Z = C`,
`φ = evalPairing A C`, then reconcile the `Γ'`-side cup coefficient
(`Rep.res π Hom(A,C)` vs `Hom(Rep.res π A, Rep.res π C)`) via cup source-side
naturality (`tateCup_map_comp`) + `resIhomIso_hom_evalPairing_cup`, the A-side
deflation via `tateSurjDeflation_eq_finiteHeartADeflation`, and the output degree
`i + (2 - i)` via `tateSurjInflation_deg_cast`. -/
theorem nakayamaPairing_inf_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↑(tateCohomology ((Rep.ihom A).obj C) i))
    (y : ↑(tateCohomology (Rep.res π A) (2 - i))) :
    (nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
        (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x) ⊗ₜ[ℤ] y)
      = (eqToHom (show tateCohomology (Rep.res π C) 2
            = tateCohomology (Rep.res π C) (i + (2 - i)) from by norm_num)).hom
          ((tateSurjInflation π C 2 (le_refl 2)).hom
            ((eqToHom (show tateCohomology C (i + (2 - i))
                = tateCohomology C 2 from by norm_num)).hom
              ((nakayamaPairing C A i).hom
                (Multiplicative.toAdd x ⊗ₜ[ℤ]
                  (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))) := by
  classical
  have hpq : (2 : ℤ) ≤ i + (2 - i) := by omega
  have hq : (2 : ℤ) - i ≤ 0 := by omega
  -- The heart-side A-deflation is `tateSurjDeflation` (DeflCupAt's `Y`-slot deflation).
  rw [← tateSurjDeflation_eq_finiteHeartADeflation π hπ A i hi]
  -- Instantiate the uniform deflation–cup identity at the Hom coefficient.
  have hDefl := deflCupAt_all π hπ i hi ((Rep.ihom A).obj C) A C
    (TateCohomology.evalPairing A C) (Multiplicative.toAdd x) y
  -- Cup source-side naturality moving `resIhomIso` off the `Γ'`-side coefficient.
  have hmap := tateCup_map_comp (k := ℤ) (G := Γ')
    (Rep.res π ((Rep.ihom A).obj C)) ((Rep.ihom (Rep.res π A)).obj (Rep.res π C))
    (Rep.res π A) (Rep.res π A) (Rep.res π C)
    (resIhomIso (k := ℤ) π A C).hom (𝟙 (Rep.res π A))
    (TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)) i (2 - i)
  rw [resIhomIso_hom_evalPairing C π A] at hmap
  -- Rewrite the consumer LHS's cup at coefficient `Hom(res A, res C)` to the cup at
  -- `Rep.res π Hom(A,C)` (DeflCupAt's coefficient), then apply DeflCupAt.
  rw [tateSurjInflation_deg_cast π C (le_refl 2) hpq (by norm_num : (2 : ℤ) = i + (2 - i))]
  simp only [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
    Category.assoc, Category.comp_id]
  refine Eq.trans ?_ hDefl
  -- Consumer LHS = DeflCupAt LHS.
  have happ := congrArg (fun m => ModuleCat.Hom.hom m
      ((tateSurjInflation π ((Rep.ihom A).obj C) i hi).hom
        (Multiplicative.toAdd x) ⊗ₜ[ℤ] y)) hmap
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    CategoryTheory.Functor.map_id, ModuleCat.id_apply] at happ
  exact happ

-- blueprint.tex tn:nakayama-tate (dual form) — deflation cup-pairing projection formula across π
/-- **Deflation cup-pairing transport** (`tn:nakayama-tate` dual form) — the
`i ≤ 0` **transpose** of `nakayamaPairing_inf_eq`, i.e. the deflation-orientation
(Hom-side deflation, A-side inflation) general-`(i, A)` Hom-coefficient bidegree
`(i, 2 - i)` form of the blueprint deflation–cup identity `eq:finrec-infl-cup`.

With the coefficient-reconciled Hom-side **deflation** `defl α =
tateSurjDeflation π hπ Hom(A,C) i (map(resIhomIso⁻¹) α)` paired against `y` over
`Γ`, then transferred to `Γ'` by the `C`-side inflation `tateSurjInflation π C 2`,
this equals the `Γ'`-side pairing of `α` against the A-side **inflation**
`tateSurjInflation π A (2 - i) y`:

  `inf_C (defl α ∪_Γ y) = α ∪_{Γ'} inf y`   in `Ĥ²(Γ', Rep.res π C)`,

read through `i + (2 - i) = 2`.  This is the exact cup content of the
finite-heart consumer `nakayamaPairing_defl_eq`
(`FiniteNakayamaTatePontryaginNatDefl.lean`).

Proof (blueprint `rem:finrec-inflation-lean`, cochain/cup route only, NO res/cor
square and NO deflation↔corestriction bridge): instantiate the uniform-in-modules
`deflCupAt_all π hπ (2 - i)` (bidegree `(2 - i, i)`, native inflation-first slot)
at the **swapped** evaluation pairing `ψ = (β ≫ evalPairing) : A ⊗ Hom(A,C) ⟶ C`,
then move both `Hom`-first cups into the `A`-first orientation by graded
commutativity (`tateCup_graded_comm`; the shared sign `(-1)^{(i(2-i)).natAbs}`
cancels), reconcile the `Γ'`-side coefficient (`Hom(res A, res C)` vs
`Rep.res π Hom(A,C)`) via cup source naturality (`tateCup_map_comp`) +
`resIhomIso`, and reconcile the output degree `(2 - i) + i` via
`tateSurjInflation_deg_cast`. -/
theorem nakayamaPairing_defl_eq_core (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0)
    (α : ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i))
    (y : ↥(tateCohomology A (2 - i))) :
    (tateSurjInflation π C 2 (le_refl 2)).hom
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            ((tateSurjDeflation π hπ ((Rep.ihom A).obj C) i hi).hom
                (((tateCohomologyFunctor i).map
                    (resIhomIso (k := ℤ) π A C).inv).hom α)
              ⊗ₜ[ℤ] y)))
      = (eqToHom (show tateCohomology (Rep.res π C) (i + (2 - i)) =
            tateCohomology (Rep.res π C) 2 from by norm_num)).hom
          ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
            (α ⊗ₜ[ℤ] (tateSurjInflation π A (2 - i) (by omega)).hom y)) := by
  classical
  have hj : (2 : ℤ) ≤ 2 - i := by omega
  have hpq : (2 : ℤ) ≤ (2 - i) + i := by omega
  -- The generalized deflation–cup identity at bidegree `(2 - i, i)`.
  have hD : DeflCupAt π hπ (2 - i) i hj hi hpq :=
    deflCupAt_congr_deg π hπ (show (2 - (2 - i) : ℤ) = i by omega)
      (deflCupAt_all π hπ (2 - i) hj)
  have hDapp := hD A ((Rep.ihom A).obj C) C
    ((β_ A ((Rep.ihom A).obj C)).hom ≫ TateCohomology.evalPairing A C) y
    (((tateCohomologyFunctor i).map (resIhomIso (k := ℤ) π A C).inv).hom α)
  -- Graded commutativity swapping the two `Hom`-first cups into `A`-first cups.
  have hgcΓ := tateCup_graded_comm (k := ℤ) (G := Γ)
    ((Rep.ihom A).obj C) A C (TateCohomology.evalPairing A C) i (2 - i)
  have hgcΓ' := tateCup_graded_comm (k := ℤ) (G := Γ')
    ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) (Rep.res π A) (Rep.res π C)
    (TateCohomology.evalPairing (Rep.res π A) (Rep.res π C)) i (2 - i)
  -- Unfold both Nakayama pairings to Tate cups.
  simp only [nakayamaPairing]
  rw [hgcΓ', hgcΓ]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
  -- Reconcile the `Γ'` inner cup (native `Hom(res)`) to the `res Hom` coefficient.
  rw [tateCup_swapEvalPairing_resIhomIso C π A (2 - i) i, hDapp]
  -- Reconcile the output inflation degree, aligning all eqToHom relabels; the shared
  -- graded-comm sign factors out uniformly.
  rw [tateSurjInflation_deg_cast π C (le_refl 2) hpq (show (2 : ℤ) = (2 - i) + i by omega)]
  -- Pull the shared graded-comm sign to the outside on both sides.
  simp only [LinearMap.map_smul]
  congr 1
  -- Collapse the (now sign-free) `eqToHom` degree relabels around `tateSurjInflation`.
  simp only [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
    Category.assoc, Category.comp_id]

end ClassFieldTheory
