/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineHomFixedRepIso


/-!
# Genuine coefficient descent `φ` (`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-1`)

The reusable core the parent genuine coefficient clause `-3-3-6` (and the
grandparent glue `-3-3`) feed to the finite genuine-deflation primitive `-3-3-5`
(`nakayamaTatePontryaginEquiv_deflationGenuine_naturality`,
`FiniteNakayamaTatePontryaginNatDeflGenuineNat.lean`).  That primitive takes a
SUPPLIED coefficient descent

  `φ : Rep.res (kerQuotEquiv π hπ) (ihom(A, C)) ≅ Rep.quotientToInvariants (ihom(res π A, D)) π.ker`

as a hypothesis.  This module CONSTRUCTS `φ` from the single honest
class-formation input — the collapse iso `Rep.res (kerQuotEquiv π hπ) C ≅ fixedRep
D π.ker` identifying `D^{ker π} ≅ C` (relabeled) — by composing:

* `resIhomIso` (`res` commutes with the internal hom),
* the internal-hom bifunctor congruence `ihomCongr`, folding on the A-slot the
  trivial-kernel descent `resFixedTrivIso` (`res π A` is inflated, so `ker π` acts
  trivially) and on the C-slot the supplied honest collapse `hcoll`, landing on
  `ihom(Rep.quotientToInvariants (res π A) π.ker, Rep.quotientToInvariants D π.ker)`,
* the plain-normal-subgroup Hom / fixed-points interchange `genuineHomFixedRepIso`
  (`Rep.quotientToInvariants (ihom(res π A) D) π.ker ≅
  ihom(Rep.quotientToInvariants (res π A) π.ker, Rep.quotientToInvariants D π.ker)`,
  `ker π` trivial on the inflated `res π A`), inverted.

The result is the identity on underlying `Hom`-vectors (both slot folds are
identity on `A`/`C`/`D`-vectors), matching `-3-3-5`'s `φ` binder EXACTLY.

The single genuine, application-specific input `hcoll` — the class-formation
identification `(C^V)^{ker q̄} ≅ C^W` on the cofinal residual system — is NOT built
here (it is the honest iterated-fixed-points collapse, unconditional in
`IsFixedBy`); this module isolates the reusable, honest bifunctor assembly around
it.

CONSTRAINTS.  Compile with `lake build`; no new axioms; `ClassFormations`-local
(no `CFT/Duality/` import).

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`foundations:inf-res` (Prop. 1.29), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-- **Genuine coefficient descent `φ`.**  For a surjection `π : Γ' ↠ Γ`, modules
`A`, `C` on `Γ`, a genuine module `D` on `Γ'`, and the honest class-formation
collapse iso `hcoll : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D π.ker`
(identifying `D^{ker π} ≅ C`, relabeled — the honest descent through `D`'s own
`ker π`-invariants, NOT a strict inclusion), this is the coefficient descent

  `Rep.res (kerQuotEquiv π hπ) (ihom(A, C)) ≅ Rep.quotientToInvariants (ihom(res π A, D)) π.ker`

matching the `φ` binder of `nakayamaTatePontryaginEquiv_deflationGenuine_naturality`
(`-3-3-5`) exactly.  NOTE (`-3-3-5-2-1`): that naturality theorem now additionally
carries `ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D π.ker` and the compatibility
`hφψ : φ = genuinePhiOfPsi π hπ A D C ψ` (without which its `zmodQZ` content is FALSE
for a general `φ`).  When applying it at `φ := genuineCoeffDescent … hcoll`, supply
`ψ := hcoll`; `hφψ` is then the reconciliation
`genuineCoeffDescent … hcoll = genuinePhiOfPsi … hcoll` requested by the follow-up
task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-2-1-1`.  Built as
`resIhomIso ≪≫ ihomCongr (resFixedTrivIso) hcoll ≪≫ genuineHomFixedRepIso.symm`; the A-slot descent
`resFixedTrivIso` is available because `res π A` is inflated through `π`, so `ker π` acts
trivially. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + foundations:inf-res (Prop. 1.29)
-- + cf:inv-map (ii) — genuine coefficient descent φ (honest, through D's ker π-invariants)
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of `resIhomIso`,
-- `ihomCongr` and a `genuineHomFixedRepIso.symm`; the triviality witness is a Prop).
@[implicit_reducible]
noncomputable def genuineCoeffDescent (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A C : Rep ℤ Γ) (D : Rep ℤ Γ')
    (hcoll : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker) :
    Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
      ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker :=
  resIhomIso (k := ℤ) (kerQuotEquiv π hπ).toMonoidHom A C ≪≫
    ihomCongr
      (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A) hcoll ≪≫
    (genuineHomFixedRepIso (Rep.res π A) D π.ker
      (fun u a => by
        have hu : π (u : Γ') = 1 := u.property
        change (Rep.res π A).ρ (u : Γ') a = a
        rw [Rep.res_obj_ρ, MonoidHom.comp_apply, hu, map_one]
        rfl)).symm

end ClassFieldTheory
