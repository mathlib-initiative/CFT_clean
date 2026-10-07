/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerF2Collapse
import CFT.ClassFormations.NakayamaTateNonposResidualNTRecon

/-!
# A-argument (coefficient-module) transport of the finite Nakayama–Tate duality

This module supplies the **A-side** transport that lets the finite reciprocity
heart `nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`
(`FiniteNakayamaTateReciprocity.lean`), which requires the coefficient module to
be *literally* `Zrep`, apply at the residual factor of `f2` whose coefficient
module is `Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) N` over
`Q = (G ⧸ U) ⧸ N`.

Two deliverables (both faithful, PROVED, no new axioms):

1. **Same-group residual `Zrep` collapse over `Q`**
   (`cofinalResidualZrepCollapseIsoQ`): a `Rep ℤ Q`-iso
   `Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) N ≅ Zrep (G := Q)`,
   built by composing
   the landed `cofinalResidualZrepCollapseIso U`
   (`Rep.quotientToInvariants(Rep.quotientToInvariants(triv)U)N ≅ Rep.res e_N (Zrep (G/U))`) with
   the general
   identification `Rep.res f (Zrep) ≅ Zrep` (reusing `CFT.Foundations.resTrivialIso`).

2. **A-module iso naturality of `nakayamaTatePontryaginEquiv`**
   (`nakayamaTatePontryaginEquiv_coeffModuleIso_naturality`): the A-slot analogue
   of the D-slot lemma `nakayamaTatePontryaginEquiv_classModuleIso_naturality`.
   For a finite group `Γ`, a class module `C'` with fundamental cocycle `c`, and a
   `Rep ℤ Γ`-iso `ψ : A₁ ≅ A₂` of `ℤ`-free f.g. modules, the NT Pontryagin iso for
   `A₁` transported through the contravariant Hom-side domain bridge equals the
   `A₂` iso dualized through the covariant `Ĥ²⁻ⁱ`-codomain bridge.  Proved from the
   naturality of the Nakayama cup pairing in its A argument (cup-product
   functoriality in both slots + `evalPairing_pre`), together with the
   character-value lemma `nakayamaTateDualIso_toAddEquiv_apply`; because the class
   module `C'` is fixed, the invariant map `invTop` is common to both sides (no
   `hcompat` needed).

blueprint.tex: `tn:nakayama-tate` (dual form) — coefficient-module functoriality
of the Nakayama–Tate Pontryagin duality.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed groupCohomology Rep
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations


-- Finite refactor (FACT-1): route every `Fintype` requirement through the single
-- canonical `Fintype.ofFinite` term so raw Tate references stay defeq to the
-- migrated upstream (`Foundations.Tate` etc.) `[Finite G]` objects.
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
private noncomputable local instance instFintypeOfFiniteResidualNTAsideTransport
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-! ## Deliverable 1: the residual `Zrep` collapse over `Q = (G/U)/N` -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Same-group residual `Zrep` collapse over `Q = (G ⧸ U) ⧸ N`.**  A `Rep ℤ Q`-iso

  `Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) N ≅ Zrep (G := Q)`,

with `N = (U : Subgroup G).map (mk' U)`.  Composes the landed collapse
`cofinalResidualZrepCollapseIso U`
(`Rep.quotientToInvariants(Rep.quotientToInvariants(triv)U)N ≅ Rep.res e_N (Zrep (G/U))`, `-3-1`)
with the general
identification `Rep.res e_N (Zrep (G/U)) ≅ Zrep (Q)`
(`CFT.Foundations.resTrivialIso`, reused — the residual quotient map is the
`MulEquiv` `cofinalResidualQuotientEquiv U`), where
`e_N = cofinalResidualQuotientEquiv U`.  This is the literal-`Zrep` A-argument the
finite reciprocity heart requires, over `Q` (consumed by `-3-2-3`). -/
-- blueprint.tex tn:nakayama-tate (A-side residual Zrep collapse over Q)
-- `@[implicit_reducible]`: a transparent wrapper (`cofinalResidualZrepCollapseIso U ≪≫
-- resTrivialIso _`), so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalResidualZrepCollapseIsoQ (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) ≅
      Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
  cofinalResidualZrepCollapseIso U ≪≫ Foundations.resTrivialIso (cofinalResidualQuotientEquiv U)

/-! ## Deliverable 2: A-argument naturality of `nakayamaTatePontryaginEquiv` -/

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- The **A-side Hom transport map** induced by a `Rep`-iso `ψ : A₁ ≅ A₂` of the
coefficient module: contravariantly, `Ĥⁱ(Γ, Hom(A₂,C')) ⟶ Ĥⁱ(Γ, Hom(A₁,C'))`,
namely `(tateCohomologyFunctor i).map ((MonoidalClosed.pre ψ.hom).app C')`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-side Hom-coefficient transport
noncomputable abbrev coeffModuleTateHomMap (C' : Rep ℤ Γ) {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (i : ℤ) :
    tateCohomology ((Rep.ihom A₂).obj C') i ⟶
      tateCohomology ((Rep.ihom A₁).obj C') i :=
  (tateCohomologyFunctor (R := ℤ) (G := Γ) i).map ((MonoidalClosed.pre ψ.hom).app C')

omit [DecidableEq Γ] in
-- BUMP: A.1 (`respectTransparency.types`): `nakayamaTateDualIso`/`MonoidalClosed.pre` carrier seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Naturality of the Nakayama cup pairing in the coefficient module `A`.**  For
a `Rep`-iso `ψ : A₁ ≅ A₂` over the finite group `Γ`, transporting the Hom-side
class contravariantly along `ψ` (via `coeffModuleTateHomMap`) and the second
factor covariantly along `ψ` (via `(tateCohomologyFunctor (2-i)).map ψ.hom`) give
the same value of the Nakayama cup pairing in `Ĥ²(Γ,C')`.

The pairing target `C'` is held fixed, so there is no degree-transport `fC` map:
both `nakayamaPairing`s land in `Ĥ^{i+(2-i)}(Γ,C')`.  Proved by two applications of
Tate-cup functoriality (`CFT.Cup.IsTateCup.functorial`) through the *mixed*
pairing `Hom(A₂,C') ⊗ A₁ ⟶ C'`, the two functorial squares being
(a) the definition of the mixed pairing and (b) the evaluation-pairing naturality
in `A`, `CFT.Cup.evalPairing_pre`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — naturality of nakayamaPairing in A
lemma nakayamaPairing_coeffModuleIso_eq
    (C' : Rep ℤ Γ) {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂) (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A₂).obj C') i))
    (y : ↥(tateCohomology A₁ (2 - i))) :
    (nakayamaPairing C' A₁ i).hom ((coeffModuleTateHomMap C' ψ i).hom x ⊗ₜ[ℤ] y)
      = (nakayamaPairing C' A₂ i).hom
          (x ⊗ₜ[ℤ] ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom y) := by
  -- The mixed pairing `Hom(A₂,C') ⊗ A₁ ⟶ C'`, defined as the first functorial leg.
  set fA := (MonoidalClosed.pre ψ.hom).app C' with hfA
  set mixed : (Rep.ihom A₂).obj C' ⊗ A₁ ⟶ C' :=
    MonoidalCategory.tensorHom fA (𝟙 A₁) ≫ evalPairing A₁ C' with hmixed
  -- Application 1: relate `nakayamaPairing C' A₁ i` (via `fA` on the first slot) to
  -- the mixed pairing.
  have hfun1 := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := Γ)).functorial
    fA (𝟙 A₁) (𝟙 C') mixed (evalPairing A₁ C')
    (by rw [Category.comp_id]; exact hmixed.symm) i (2 - i)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hfun1
  have happ1 := congrArg (fun m => m.hom (x ⊗ₜ[ℤ] y)) hfun1
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ1
  -- Application 2: relate `nakayamaPairing C' A₂ i` (via `ψ.hom` on the second slot)
  -- to the mixed pairing, using `evalPairing_pre` for the functorial square.
  have hfun2 := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := Γ)).functorial
    (𝟙 ((Rep.ihom A₂).obj C')) ψ.hom (𝟙 C') mixed (evalPairing A₂ C')
    (by rw [Category.comp_id, hmixed]; exact CFT.Cup.evalPairing_pre C' ψ.hom) i (2 - i)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hfun2
  have happ2 := congrArg (fun m => m.hom (x ⊗ₜ[ℤ] y)) hfun2
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ2
  -- Both `nakayamaPairing` values equal the mixed-pairing value; combine.
  exact happ1.trans happ2.symm

-- BUMP: A.1 (`respectTransparency.types`): `nakayamaTateDualIso`/`MonoidalClosed.pre` carrier seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **CharacterModule-level A-module transport-naturality of `nakayamaTateDualIso`.**
For a `Rep`-iso `ψ : A₁ ≅ A₂` over the finite group `Γ` and the class module `C'`
(fixed, with fundamental cocycle `c`), the `CharacterModule`-form Nakayama–Tate
iso for `A₁` applied to the contravariant transport of `x` equals the iso for `A₂`
applied to `x`, precomposed with the covariant A-side transport
`(tateCohomologyFunctor (2-i)).map ψ.hom` on `Ĥ²⁻ⁱ(Γ,·)`.

Because `C'` is fixed, the whole-group invariant map `invTop` is common to both
sides; the content is exactly the pairing naturality
`nakayamaPairing_coeffModuleIso_eq`.  PROVEN as glue via the character-value
lemma `nakayamaTateDualIso_toAddEquiv_apply`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-module transport-naturality (CharacterModule form)
theorem nakayamaTateDualIso_coeffModuleIso_naturality
    (C' : Rep ℤ Γ) (c : cocycles₂ C')
    (hC : IsClassModule C') (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂) [Module.Free ℤ A₁] [Module.Free ℤ A₂] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A₂).obj C') i)) :
    (nakayamaTateDualIso C' c hC hγ A₁ i).toLinearEquiv.toAddEquiv
        ((coeffModuleTateHomMap C' ψ i).hom x)
      = ((nakayamaTateDualIso C' c hC hγ A₂ i).toLinearEquiv.toAddEquiv x).comp
          ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom := by
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  have hL := nakayamaTateDualIso_toAddEquiv_apply C' c hC hγ A₁ i
    ((coeffModuleTateHomMap C' ψ i).hom x) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C' c hC hγ A₂ i x
    (((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom y)
  refine hL.trans ((congrArg qModAddCircleEquiv ?_).trans hR.symm)
  refine congrArg (fun t => zmodQZ (G := Γ) (invTop C' c hC hγ t)) ?_
  refine congrArg (eqToHom (show tateCohomology C' (i + (2 - i)) =
      tateCohomology C' 2 from by norm_num)).hom ?_
  exact nakayamaPairing_coeffModuleIso_eq C' ψ i x y

set_option backward.isDefEq.respectTransparency false in
/-- **Pontryagin-form A-module transport-naturality of
`nakayamaTatePontryaginEquiv`** (the exact form `-3-2-3` chains).  For a `Rep`-iso
`ψ : A₁ ≅ A₂` over the finite group `Γ` of `ℤ`-free f.g. modules and the fixed
class module `C'`, the NT Pontryagin iso for `A₁` applied to the contravariant
Hom-side transport of `x` equals the `PontryaginDual.map` of the (multiplicative)
covariant A-side transport `(tateCohomologyFunctor (2-i)).map ψ.hom` applied to the
`A₂` iso value.  PROVEN as glue from `nakayamaTateDualIso_coeffModuleIso_naturality`
and `characterModulePontryaginDualEquiv_naturality`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-module transport-naturality (Pontryagin form)
theorem nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
    (C' : Rep ℤ Γ) (c : cocycles₂ C')
    (hC : IsClassModule C') (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    [Module.Free ℤ A₁] [Module.Finite ℤ A₁] [Module.Free ℤ A₂] [Module.Finite ℤ A₂]
    (i : ℤ)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A₂).obj C') i)) :
    nakayamaTatePontryaginEquiv C' c hC hγ A₁ i
        (Multiplicative.ofAdd ((coeffModuleTateHomMap C' ψ i).hom (Multiplicative.toAdd x)))
      = PontryaginDual.map
          (multiplicativeCtsHom
            ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom)
          (nakayamaTatePontryaginEquiv C' c hC hγ A₂ i x) := by
  classical
  have : Finite ↥(tateCohomology A₁ (2 - i)) :=
    (tn_nakayama_tate_finite C' c hC hγ A₁ i).2
  have : Finite ↥(tateCohomology A₂ (2 - i)) :=
    (tn_nakayama_tate_finite C' c hC hγ A₂ i).2
  -- The A-side transport as an additive-group hom on the `Ĥ²⁻ⁱ` layers.
  set g : ↥(tateCohomology A₁ (2 - i)) →+
      ↥(tateCohomology A₂ (2 - i)) :=
    ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom with hg
  -- Unfold both `nakayamaTatePontryaginEquiv` through the definitional factorisation.
  rw [show nakayamaTatePontryaginEquiv C' c hC hγ A₁ i
        (Multiplicative.ofAdd ((coeffModuleTateHomMap C' ψ i).hom (Multiplicative.toAdd x)))
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C' c hC hγ A₁ i).toLinearEquiv.toAddEquiv
              ((coeffModuleTateHomMap C' ψ i).hom (Multiplicative.toAdd x)))) from rfl,
    show nakayamaTatePontryaginEquiv C' c hC hγ A₂ i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C' c hC hγ A₂ i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  -- Move `PontryaginDual.map` across the reconciliation to precomposition by `g`.
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso C' c hC hγ A₂ i).toLinearEquiv.toAddEquiv (Multiplicative.toAdd x))]
  -- Reduce to the CharacterModule-level content lemma.
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_coeffModuleIso_naturality C' c hC hγ ψ i (Multiplicative.toAdd x)))

end CFT.ClassFormations
