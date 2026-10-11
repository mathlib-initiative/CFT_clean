/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDefl


/-!
# Genuine-fine-module change-of-quotient deflation of the finite heart

This module supplies the honest *genuine-fine-module* deflation primitive requested
by task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5`.

**Why this file exists (the distinction from the landed nonpos deflation tools).**
Every landed nonpos deflation tool
(`finiteHeartHomDeflation`/`finiteHeartHomDeflationMul`,
`nakayamaTatePontryaginEquiv_deflMor_naturality`,
`nakayamaTatePontryaginEquiv_deflation_naturality`) deflates the coefficient
`Rep.res π ((Rep.ihom A).obj C)` — the COARSE module `C` **pulled back** to `Γ'`.
Its input therefore lives in `ihom(res π A, res π C)`, whose `C`-slot is the strict
subobject `res q̄ C^W ⊊ C^V`; this is exactly the `image(ψ)` cap that machine-refuted
the transposed-clause chain (task `-3-3-4-2`, the `Q8` counterexample) because
`ψ = nonposCoeffTransportTateMor` is induced by the strict inclusion and is not
surjective for `i ≤ -1`.

The transition that the parent glue conjugates is instead the **native profinite
deflation** `(tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).map f`, whose source
coefficient after the reduction factor is `ihom(fixedRep A V, fixedRep C V) =
ihom(A, C^V)` — the deflation of the **genuine fine class module** `D := C^V`, NOT
of the pulled-back `res q̄ C^W`.  Since `C^W ⊊ C^V`, the native deflation genuinely
"sees" all of `C^V`; the existing tools do not.  This module provides the finite
two-group primitive that deflates the genuine fine class module directly.

## Setup (a finite two-group statement)

Fix a surjection `π : Γ' ↠ Γ` of finite groups, a genuine class module `D` on `Γ'`,
a class module `C` on `Γ`, a `ℤ`-free f.g. `A` on `Γ` (inflated to `Rep.res π A`),
and the **class-formation coefficient descent** that identifies the `ker π`-fixed
points of the fine `ihom` coefficient with the coarse `ihom` coefficient over `Γ`:

  `φ : Rep.res (kerQuotEquiv π hπ) (ihom(A, C)) ≅ fixedRep (ihom(res π A, D)) π.ker`.

In the class-formation application this `φ` is assembled from the class-formation
identification `fixedRep D π.ker ≅ C` (the `ker π`-fixed points of the fine module
are the coarse module) together with the `ihom`/fixed-points reconciliation
`fixedRep (ihom(res π A) D) K ≅ ihom(A, fixedRep D K)`.  Carrying `φ` as an explicit
hypothesis (the honest analogue of `resFixedTrivIso` — which is only available for
the *inflated* coefficient, where `ker π` acts trivially, and hence does NOT apply
to a genuine class module whose `ker π`-invariants are a proper subobject) keeps this
a bare finite two-group statement on the same footing as
`nakayamaTatePontryaginEquiv_deflation_naturality`.

## Main definitions

* `finiteHeartHomDeflationGenuine` — the honest quotient deflation of the genuine
  fine `ihom` coefficient `Ĥⁱ(Γ', ihom(res π A, D)) ⟶ Ĥⁱ(Γ, ihom(A, C))`, i.e.
  `deflation (ihom(res π A) D) π.ker i hi` transported along the compatible pair
  `(kerQuotEquiv π hπ, φ)` — deflating `D`, NOT `res π C`.
* `finiteHeartHomDeflationGenuineMul` — that deflation as a `MonoidHom` on the
  `Multiplicative` layers (for the Pontryagin-form naturality).

## Remaining work (the naturality theorem)

The naturality theorem
`nakayamaTatePontryaginEquiv_deflationGenuine_naturality` — intertwining
`finiteHeartHomDeflationGenuineMul` with `PontryaginDual.map (finiteHeartAInflationCMH)`
composed with the `Γ'`-side heart equiv at the genuine `D` — is the deliverable of
`-3-3-5`; it mirrors the reduction of `nakayamaTatePontryaginEquiv_deflMor_naturality`
(`DeflationForwardMorphismNTNat.lean`) but deflating `D` directly (no forward
morphism `res π C → D`, which does not exist for a genuine class module).  Its content
is a genuine-fine-module deflation cup-projection (a `nakayamaPairing_defl_eq`
variant for `D` deflated over `ker π`) plus the fundamental-class corestriction
relation for `D ↝ C` in degree `2`.  See the task notes for the exact route and the
fundamental-class-hypothesis refutation probe that must precede committing the
statement.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (dual form),
`cf:inv-map` (ii), `foundations:inf-res` (Prop. 1.29), `tn:nakayama-tate` (dual form).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteFiniteNakayamaTatePontryaginNatDeflGenuine
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## Hom-side deflation of the genuine fine class module (degree `i ≤ 0`) -/

/-- **Honest Hom-side deflation of the genuine fine class module** (`i ≤ 0`).  For a
surjection `π : Γ' ↠ Γ`, a `ℤ`-free f.g. `A` on `Γ`, a genuine class module `D` on
`Γ'`, a class module `C` on `Γ`, and the class-formation coefficient descent
`φ : Rep.res (kerQuotEquiv π hπ) (ihom(A,C)) ≅ fixedRep (ihom(res π A, D)) π.ker`,
this is the genuine quotient **deflation**
`Ĥⁱ(Γ', ihom(res π A, D)) ⟶ Ĥⁱ(Γ, ihom(A, C))` — the honest Tate deflation
`ContinuousCohomology.deflation (ihom(res π A) D) π.ker i` transported back to `Γ`
along the compatible pair `(kerQuotEquiv π hπ, φ)`.

Contrast `finiteHeartHomDeflation` (`FiniteNakayamaTatePontryaginNatDefl.lean`): that
deflates the PULLED-BACK coarse module `Rep.res π (ihom(A,C))`, whose input lives in
the strict subobject `ihom(res π A, res π C)`; THIS deflates the genuine fine module
`D` directly, so its input is all of `ihom(res π A, D)` (no `image(ψ)` cap). -/
-- blueprint.tex tn:nakayama-tate (dual form) — genuine-fine deflation (norm over ker π)
noncomputable def finiteHeartHomDeflationGenuine (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (i : ℤ) (hi : i ≤ 0) :
    tateCohomology ((Rep.ihom (Rep.res π A)).obj D) i ⟶
      tateCohomology ((Rep.ihom A).obj C) i :=
  ContinuousCohomology.deflation ((Rep.ihom (Rep.res π A)).obj D) π.ker i hi ≫
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) φ i).inv

/-- **Genuine-fine-module Hom-side deflation as a `MonoidHom`** on the
`Multiplicative` layer groups (for the Pontryagin-form naturality).  Unlike
`finiteHeartHomDeflationMul`, NO `resIhomIso` reconciliation is needed: the `Γ'`-side
coefficient `ihom(res π A, D)` is already the native genuine `ihom` of `D`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — genuine-fine deflation as a Multiplicative hom
-- `@[implicit_reducible]`: a transparent wrapper (`AddMonoidHom.toMultiplicative` of
-- `finiteHeartHomDeflationGenuine`), so consumers see through it at `.implicit`
-- (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def finiteHeartHomDeflationGenuineMul (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (i : ℤ) (hi : i ≤ 0) :
    Multiplicative ↥(tateCohomology ((Rep.ihom (Rep.res π A)).obj D) i) →*
      Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i) :=
  AddMonoidHom.toMultiplicative
    ((finiteHeartHomDeflationGenuine π hπ A D C φ i hi).hom.toAddMonoidHom)

end ClassFieldTheory
