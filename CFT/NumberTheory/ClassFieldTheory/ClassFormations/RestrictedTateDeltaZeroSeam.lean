/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaNegOneSeam


/-!
# The restricted degree-`(-1) → 0` Tate-δ / norm-cokernel seam bridge

This module supplies the reusable **degree-`(-1) → 0` Tate-δ / norm-cokernel seam
bridge** consumed by the assembly of the degree-`0` restricted-δ / modified
deflation naturality square (`restrictedTateδ_comp_deflationTransitionZero'`,
task `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2`).

It is the degree-`(-1) → 0` analogue, in the invariants / norm-cokernel
presentation `tateCohomologyZeroIso` (`Ĥ⁰(G,A) ≅ A^G / N_G A`), of:

* the degree `-2 → -1` homology seam
  `ContinuousCohomology.tateNegTwo_tateδ_conj_eq_homologyδ`, and
* the whole-layer cokernel seam
  `ContinuousCohomology.tateδNegOne_seam`
  (`kernelBridgeNegOne`-conjugated `tateδ (-1) = normSESδ`).

Everything below is a **coefficient-level** fact (constant finite group `G`,
independent of any change of group): the two `CompatibleRestrictedSES'` legs
`shortExactV` / `shortExactU` are ordinary short exact sequences of `Rep k (G/·)`
over the (finite) quotient groups, so the general lemmas apply verbatim to each
leg.  The assembly child couples the two instances (over `G/V` and `G/U`) through
the change-of-group naturality of the norm-cokernel transition.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
variable {T : ShortComplex (Rep k G)}

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateDeltaNegOneSeam.lean`).
noncomputable local instance instFintypeOfFiniteRestrictedTateDeltaZeroSeam (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Reconciliation of the two degree-`0` Tate presentations.**  The cokernel
presentation `tateZeroCokernelIso A : cokernel N_G ≅ Ĥ⁰(G,A)` followed by the
invariants/norm-quotient presentation `tateCohomologyZeroIso A : Ĥ⁰(G,A) ≅
A^G / N_G A` collapses (the two `Ĥ⁰` slots cancel) to the concrete
`cokernel N_G ≅ A^G / range N_G = A^G / N_G A` identification
`cokernelIsoRangeQuotient ≫ quotEquivOfEq`.  This is what lets the norm-cokernel
seam `tateδNegOne_seam` be read directly in the `A^G / N_G A` picture used by the
restricted deflation legs (`tateZeroπ`). -/
-- blueprint.tex profinite-cohom:deflation (ii) (cokernel N_G ≅ A^G/N_G A, two presentations)
theorem tateZeroCokernelIso_hom_comp_tateCohomologyZeroIso_hom (A : Rep k G) :
    (tateZeroCokernelIso A).hom ≫ (tateCohomologyZeroIso A).hom
      = (ModuleCat.cokernelIsoRangeQuotient (normCoinvariantsToInvariants A)).hom
          ≫ (Submodule.quotEquivOfEq _ _
              (range_normCoinvariantsToInvariants A)).toModuleIso.hom := by
  rw [tateZeroCokernelIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Restricted degree-`(-1) → 0` Tate-δ / norm-cokernel seam bridge.**

For a finite group `G` and a short exact sequence `T` of `Rep k G` (in the
application, the `shortExactV` / `shortExactU` leg of a `CompatibleRestrictedSES'`),
the degree-`(-1)` Tate connecting map `tateδ hT (-1) : Ĥ⁻¹(G,X₃) → Ĥ⁰(G,X₁)`,
read on the target through the invariants/norm-quotient presentation
`tateCohomologyZeroIso T.X₁ : Ĥ⁰(G,X₁) ≅ X₁^G / N_G X₁`, factors as

  `kernelBridgeNegOne` (source `Ĥ⁻¹ ≅ ker N_G`) ≫ the norm-SES snake connecting
  map `normSESδ hT : ker N_{X₃} ⟶ cokernel N_{X₁}` ≫ the concrete cokernel
  quotient identification `cokernel N_{X₁} ≅ X₁^G / N_G X₁`.

This couples the finite-layer Tate connecting map to the concrete norm-cokernel
picture, so both `shortExactV` and `shortExactU` legs of the assembly square land
in a common `A^G / N_G A` form; it is the degree-`(-1) → 0` analogue of
`tateNegTwo_tateδ_conj_eq_homologyδ` and the invariants-picture reading of
`tateδNegOne_seam`.  Proved by rearranging `tateδNegOne_seam` and applying the
presentation reconciliation `tateZeroCokernelIso_hom_comp_tateCohomologyZeroIso_hom`. -/
theorem tateδNegOne_tateCohomologyZeroIso_seam (hT : T.ShortExact) :
    TateCohomology.δ hT (-1) ≫ (tateCohomologyZeroIso T.X₁).hom
      = (kernelBridgeNegOne T.X₃).hom ≫ normSESδ hT
          ≫ (ModuleCat.cokernelIsoRangeQuotient (normCoinvariantsToInvariants T.X₁)).hom
          ≫ (Submodule.quotEquivOfEq _ _
              (range_normCoinvariantsToInvariants T.X₁)).toModuleIso.hom := by
  -- The cokernel-form seam `tateδNegOne_seam`, with the source kernel bridge solved:
  --   `tateδ (-1) ≫ (tateZeroCokernelIso).inv = kernelBridgeNegOne ≫ normSESδ`.
  have key : TateCohomology.δ hT (-1) ≫ (tateZeroCokernelIso T.X₁).inv
      = (kernelBridgeNegOne T.X₃).hom ≫ normSESδ hT := by
    have h := tateδNegOne_seam hT
    rwa [Iso.inv_comp_eq] at h
  -- Re-express the target presentation iso via the cokernel presentation and the
  -- reconciliation (no degree junction: both sides live on `Ĥ⁰`).
  have hpres : (tateCohomologyZeroIso T.X₁).hom
      = (tateZeroCokernelIso T.X₁).inv
          ≫ (ModuleCat.cokernelIsoRangeQuotient (normCoinvariantsToInvariants T.X₁)).hom
          ≫ (Submodule.quotEquivOfEq _ _
              (range_normCoinvariantsToInvariants T.X₁)).toModuleIso.hom := by
    rw [← tateZeroCokernelIso_hom_comp_tateCohomologyZeroIso_hom T.X₁,
      Iso.inv_hom_id_assoc]
  rw [hpres, reassoc_of% key]

end ContinuousCohomology
