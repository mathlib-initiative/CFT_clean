/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNakayama

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon


/-!
# G3 pairing/coefficient bridge for the genuine deflation–cup base
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-3-1-1-1-1`)

This module isolates the **genuinely new content** (G3) needed to close the
`(0, 2)` genuine deflation–cup base slot `deflCupGenuine_base`
(`DeflationCupProjectionGenuine.lean`): the coefficient/pairing reconciliation
that matches the *upstairs* genuine evaluation pairing `evalPairing (res π A) D`
against the *downstairs* general evaluation pairing `evalPairing A C` through the
genuine coefficient descent `genuinePhiOfPsi π hπ A D C ψ`.

The bridge is a **morphism-level commuting square** in `Rep ℤ (Γ' ⧸ ker π)`, the
genuine analogue of `resIhomIso_hom_evalPairing`
(`DeflationCupProjectionNakayama.lean`, the `res`-pulled-back case).  Because
`genuinePhiOfPsi` is the *ihom-lift of `ψ`* it is exactly this square that holds:

  `genuinePhiOfPsi.hom ≫ genuineResIhomFixedIso.hom`
      `= resIhomIso.hom ≫ (Rep.ihom (res A)).map ψ.hom`

(the `genuineResIhomFixedIso.symm` at the tail of `genuinePhiOfPsi` cancels the
`genuineResIhomFixedIso.hom` produced by pairing on the genuine `ihom(res π A, D)`
fixed layer).  Feeding this through the two existing evaluation-pairing naturality
lemmas — coefficient naturality `evalPairing_map` (in `ψ`) and the
restriction/internal-hom compatibility `resIhomIso_hom_evalPairing` — reduces the
genuine pairing to `(resFunctor e).map (evalPairing A C) ≫ ψ.hom`, i.e. the
downstairs pairing followed by the `ψ`-transport.  This is exactly the residual
identity the `deflCupGenuine_base` assembly consumes after making both Tate cups
explicit (via `tateCup_explicit_p0`) and pushing the genuine deflation/inflation
through their representatives.

For an *arbitrary* descent `φ` (not `genuinePhiOfPsi`) the two `genuineResiho`
compositions would not cancel and the square would fail — the CRUX recorded in
`genuineCoeffDescent_eq_genuinePhiOfPsi` (`GenuineCoeffDescentReconcile.lean`).

Route: cochain/cup route only (`rem:finrec-inflation-lean`); no Tate–Nakayama
res/cor square, no deflation↔corestriction bridge.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`tn:nakayama-tate` (dual form), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteDCPGenuinePairingBridge
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

-- blueprint.tex eq:finrec-infl-cup / tn:nakayama-tate (dual form) —
-- G3 genuine pairing/coefficient bridge for the (0,2) deflation–cup base slot
omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **G3 pairing/coefficient bridge (genuine coefficient descent).**  For a
surjection `π : Γ' ↠ Γ`, a `ℤ`-free f.g. `Γ`-module `A`, `Γ`-modules `C`, a
genuine `Γ'`-module `D`, and a `C`-level compatible-pair iso
`ψ : Rep.res e C ≅ Rep.quotientToInvariants D (ker π)` (`e := kerQuotEquiv π hπ`), the upstairs
genuine evaluation pairing `evalPairing (res e A) (Rep.quotientToInvariants D (ker π))`,
precomposed with the genuine coefficient descent `genuinePhiOfPsi` (folded onto
the genuine `ihom(res π A, D)` fixed layer via `genuineResIhomFixedIso`), equals
the restriction of the downstairs evaluation pairing `evalPairing A C` followed by
the `ψ`-transport:

  `(genuinePhiOfPsi.hom ≫ genuineResIhomFixedIso.hom) ⊗ 𝟙
    ≫ evalPairing (res e A) (Rep.quotientToInvariants D (ker π))`
    `= (resFunctor e).map (evalPairing A C) ≫ ψ.hom`.

This is the only genuinely-new content of the `(0, 2)` genuine base
`deflCupGenuine_base`; it holds *because* the descent is `genuinePhiOfPsi` (the
ihom-lift of `ψ`), and is proved from the two existing evaluation-pairing
naturality lemmas (`evalPairing_map`, `resIhomIso_hom_evalPairing`). -/
theorem genuinePhiOfPsi_evalPairing_bridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A C : Rep ℤ Γ) (D : Rep ℤ Γ')
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker) :
    MonoidalCategory.tensorHom
        ((genuinePhiOfPsi π hπ A D C ψ).hom
          ≫ (genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).hom)
        (𝟙 (Rep.res (kerQuotEquiv π hπ).toMonoidHom A))
      ≫ TateCohomology.evalPairing (Rep.res (kerQuotEquiv π hπ).toMonoidHom A)
          (Rep.quotientToInvariants D π.ker)
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map
            (TateCohomology.evalPairing A C)
          ≫ ψ.hom := by
  -- `genuinePhiOfPsi` folds `ψ` into the C-slot and descends along
  -- `genuineResIhomFixedIso.symm`; the trailing `.symm` cancels the
  -- `genuineResIhomFixedIso.hom` used to read the genuine fixed layer.
  have key : (genuinePhiOfPsi π hπ A D C ψ).hom
        ≫ (genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).hom
      = (resIhomIso (kerQuotEquiv π hπ).toMonoidHom A C).hom
          ≫ (Rep.ihom (Rep.res (kerQuotEquiv π hπ).toMonoidHom A)).map ψ.hom := by
    simp only [genuinePhiOfPsi, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [key]
  -- Split the tensor-of-composite on the first factor, then apply the coefficient
  -- naturality of `evalPairing` in `ψ` and the res/internal-hom compatibility of
  -- the evaluation pairing.
  rw [MonoidalCategory.comp_tensor_id, Category.assoc,
    TateCohomology.evalPairing_map, ← Category.assoc]
  exact congrArg (· ≫ ψ.hom)
    (resIhomIso_hom_evalPairing C (kerQuotEquiv π hπ).toMonoidHom A)

end ClassFieldTheory
