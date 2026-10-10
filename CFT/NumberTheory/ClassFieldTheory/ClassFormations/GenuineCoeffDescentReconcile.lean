/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineCoeffDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon


/-!
# Reconciliation `genuineCoeffDescent = genuinePhiOfPsi`
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-2-1-1`)

The `-3-3-5-2-1` statement fix added, to the three genuine-deflation naturality
theorems, the hypothesis `hφψ : φ = genuinePhiOfPsi π hπ A D C ψ`.  The eventual
`-3-3` assembly glue applies those theorems at
`φ := genuineCoeffDescent π hπ A C D hcoll` with the natural choice `ψ := hcoll`;
discharging `hφψ` there requires the equality proved in this module:

  `genuineCoeffDescent π hπ A C D hcoll = genuinePhiOfPsi π hπ A D C hcoll`.

Both isos are `resIhomIso ≪≫ (fold on the ihom slots) ≪≫ (ihom↔fixed iso).symm`
and both are the identity on underlying `Hom`-vectors — `f ↦ (b ↦ (hcoll.hom (f b)))`,
corestricted into `D^{ker π}` — but assembled through different intermediate
constructions:

* `genuineCoeffDescent` folds *both* `ihom` slots
  (`ihomCongr (resFixedTrivIso …) hcoll`, changing the A-slot to
  `Rep.quotientToInvariants (res π A) π.ker` and the C-slot to
  `Rep.quotientToInvariants D π.ker`) then descends
  along `genuineHomFixedRepIso.symm`;
* `genuinePhiOfPsi` folds *only* the C-slot
  (`(Rep.ihom (Rep.res (kerQuotEquiv …) A)).mapIso ψ`) then descends along
  `genuineResIhomFixedIso.symm`.

The proof checks the two `Iso.hom` morphisms agree on the underlying vectors:
both send a hom `f : A.V →ₗ C.V` to the corestriction of `hcoll.hom ∘ₗ f` into the
`ker π`-invariants of `D` (identity on vectors), reconciled via the respective
`inv`-direction coe lemmas.

CONSTRAINTS.  Compile with `lake build`; no new axioms; `ClassFormations`-local.

Source anchors: `blueprint.tex tn:nakayama-tate` (dual form), `cf:inv-map` (ii),
`foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteGenuineCoeffDescentReconcile
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Reconciliation of the two genuine coefficient descents.**  The bifunctor
assembly `genuineCoeffDescent` (`GenuineCoeffDescent.lean`) and the `φ_of_ψ`
interface `genuinePhiOfPsi` (`FiniteNakayamaTatePontryaginNatDeflGenuineRecon.lean`)
build the *same* iso, so the eventual `-3-3` glue can apply
`nakayamaTatePontryaginEquiv_deflationGenuine_naturality` at
`φ := genuineCoeffDescent … hcoll`, `ψ := hcoll` with `hφψ` discharged by this
lemma. -/
-- blueprint.tex tn:nakayama-tate (dual form) + cf:inv-map (ii) + foundations:inf-res
-- (Prop. 1.29) — φ↔ψ unification for the genuine deflation glue
theorem genuineCoeffDescent_eq_genuinePhiOfPsi (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A C : Rep ℤ Γ) (D : Rep ℤ Γ')
    (hcoll : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker) :
    genuineCoeffDescent π hπ A C D hcoll = genuinePhiOfPsi π hπ A D C hcoll := by
  refine Iso.ext (Rep.hom_ext (DFunLike.ext _ _ fun f => Subtype.ext ?_))
  refine LinearMap.ext (R := ℤ) (M := (Rep.res π A).V) (M₃ := D.V) fun b => ?_
  simp only [genuineCoeffDescent, genuinePhiOfPsi, Iso.trans_hom, Iso.symm_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Functor.mapIso_hom]
  rw [genuineHomFixedRepIso_inv_hom_apply_coe, genuineResIhomFixedIso_inv_hom_apply_coe,
    ihomCongr_hom_apply_apply, resFixedTrivIso_inv_hom_apply]
  rfl

end ClassFieldTheory
