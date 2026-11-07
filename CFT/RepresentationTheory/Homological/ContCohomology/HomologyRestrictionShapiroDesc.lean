/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.LiftHomotopyAcyclic

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Bar-resolution / coefficient description of the homology Shapiro iso `homologyCoindIso`

This file provides the reusable, chain-level "normal form" description of the
homology Shapiro isomorphism `homologyCoindIso A K n`
(`CFT/ProfiniteCohomology/HomologyRestriction.lean`) required to glue it against
the `tateSh` description in the crux
`homologyCoindIso_comp_tateNegIsoHomology` (child
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3`).

Recall
`homologyCoindIso A K n
  = (groupHomology.functor k G n).mapIso (Rep.indCoindIso (Res A)).symm ≪≫
    groupHomology.indIso K (Res A) n`,
where Mathlib's `groupHomology.indIso` is built via the bar-resolution /
`coinvariantsTensorIndNatIso` route (`Mathlib/…/GroupHomology/Shapiro.lean`).

* `homologyCoindIso_hom` unfolds `(homologyCoindIso A K n).hom` into the two
  named Mathlib factors: the coefficient corestriction
  `groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Res A)).inv n` followed by
  Shapiro's iso `(groupHomology.indIso K (Res A) n).hom`.
* `homologyCoindIso_naturality` is the coefficient-naturality of
  `homologyCoindIso` in the `G`-representation `A`, the form used by the
  uniqueness route in child `-1-3`.  Its proof reduces the naturality to the
  naturality of Mathlib's `indCoindNatIso` (available) and the naturality of
  Mathlib's `groupHomology.indIso` in the coefficient, isolated here as
  `groupHomology.indIso_naturality` (deferred to child
  `profinite-cohom-18-2-4-1-1-1-3-1-2-1-2-1`).

## `erw` sites (PORT_STANDARD rule 5)

Every surviving `erw` was tested for demotion by `dashboard/tools/sweep_erw.py` (run + apply,
commit `5329c9c2c`) and re-tested by hand on 2026-09-30 (task `port-slab-02-fix-1`: each call
replaced by `rw` in a scratch copy, whole file compiled); at every site `rw` fails with
"did not find an occurrence of the pattern".  The one-line comment at each site names the cause:

* **(T)** the `Rep` tensor diamond: the goal's `Coinvariants.mk` is indexed by
  `(((curriedTensor (Rep k S)).obj A).obj X).ρ`, the lemma's by `A.ρ.tprod X.ρ` (the two agree
  only after unfolding Mathlib's monoidal structure on `Rep`);
* **(H)** the goal applies `ModuleCat.Hom.hom`, the lemma `ConcreteCategory.hom` (or the argument
  is `Finsupp.lsingle g a`, the lemma's `Finsupp.single g a`);
* **(C)** a composite whose intermediate objects agree with the lemma's only up to defeq, so the
  `≫`-pattern (associativity, `homologyMap_comp`, a `reassoc_of%` equation) does not match;
* **(L)** `LinearMap.map_zero`/`map_add` on `(Hom.hom f).toLinearMap` of a `Rep` morphism, whose
  `FunLike` instance is found only up to unfolding the carrier;
* **(B)** the element lives in `(barResolution k S).complex.X i` / `(barMapψ ψ).f i`, the lemma
  is stated on `free k S (Fin i → S)` / `barFreeMapψ ψ i`.

Task `port-debt-profinitecohomology-homologyrestrictionshapirodesc-1` (2026-10-03) replaced the
(H), (B) and part of the (T) sites by API lemmas at the goal's spelling (`coinvariantsTensorMk`
generators, `barMapψ_f_single`, `coinvBarD_mk_tprod`, `barCoinvψUnderlying_mk_tensorObj`,
`barCoinvψ_f_chainsIso_single`).  The (C) sites of `indIso_homologyIsoNaturality` and
`groupHomology.indIso_naturality` were re-tested: after unfolding Mathlib's
`groupHomologyIsoTor` / `groupHomology.map` the goal itself is not type-correct at `.implicit`
(`(barResolution k S).complex` vs `barComplex k S`, `groupHomology A n` vs the homology object),
so `rw` cannot match.  Task `port-debt-profinitecohomology-homologyrestrictionshapirodesc-3`
removed the (T) sites of `Df_comm_single` (and its flags) by re-typing the bar generator onto the
res-bar object once (`resBarSingle`, `single_eq_resBarSingle`), after which the generator formulas
`Df_resBarSingle` / `resBarD_resBarSingle` rewrite by plain `rw`.

-- blueprint.tex foundations:shapiro (Prop 1.13)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-1): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_HomologyRestrictionShapiroDesc (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

open Classical in
/-- Action of the inhomogeneous-chains iso on a generator `single g x`. -/
-- Made public (was `private`) so the generator descent can be reused in
-- `HomologyIndIsoCoinf.coinflationRelabelNormalFormChainMap_eq_D`, which reduces the
-- Shapiro naturality square to generators and would otherwise hit a whole-object
-- `barComplex`/`(barResolution).complex` seam defeq (whnf blowup) if it consumed
-- `indChangeOfGroup_chainNaturality` as a whole equation.
lemma chainsIso_hom_f_single {G : Type u} [Group G] (C : Rep.{u} k G) (i : ℕ)
    (g : Fin i → G) (x : C) :
    ModuleCat.Hom.hom ((groupHomology.inhomogeneousChainsIso C).hom.f i) (Finsupp.single g x)
      = Coinvariants.mk _ (x ⊗ₜ[k] Finsupp.single g (MonoidAlgebra.single (1 : G) (1 : k))) := by
  simp only [groupHomology.inhomogeneousChainsIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.symm_hom, LinearEquiv.toModuleIso]
  rw [ModuleCat.ofHom_apply]
  simp only [LinearEquiv.coe_coe, coinvariantsTensorFreeLEquiv_symm_apply,
    finsuppToCoinvariantsTensorFree_single]
  rfl

/-- Binder-instance variant of `chainsIso_hom_f_single`: same statement and proof, but with
an explicit `[DecidableEq G]` binder (rather than the ambient `Classical.propDecidable` from
`open Classical in`).  This makes the `inhomogeneousChainsIso` instance a shared binder, so it
can be rewritten inside lemmas that themselves carry `[DecidableEq G]` binders (e.g.
`barMapψ_chainNaturality`) without a syntactic-vs-defeq instance mismatch. -/
-- Made public (was `private`): reused by the generator descent in
-- `HomologyIndIsoCoinf.coinflationRelabelNormalFormChainMap_eq_D`, whose ambient groups carry
-- explicit `[DecidableEq _]` instances (so the `Classical.propDecidable` variant does not match).
lemma chainsIso_hom_f_single' {G : Type u} [Group G] [DecidableEq G]
    (C : Rep.{u} k G) (i : ℕ) (g : Fin i → G) (x : C) :
    ModuleCat.Hom.hom ((groupHomology.inhomogeneousChainsIso C).hom.f i) (Finsupp.single g x)
      = Coinvariants.mk _ (x ⊗ₜ[k] Finsupp.single g (MonoidAlgebra.single (1 : G) (1 : k))) := by
  simp only [groupHomology.inhomogeneousChainsIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.symm_hom, LinearEquiv.toModuleIso]
  rw [ModuleCat.ofHom_apply]
  simp only [LinearEquiv.coe_coe, coinvariantsTensorFreeLEquiv_symm_apply,
    finsuppToCoinvariantsTensorFree_single]
  rfl

open Classical in
/-- Degreewise action of `(coinvariantsTensorResProjectiveResolutionIso).inv`. -/
-- Made public (was `private`): see the note on `chainsIso_hom_f_single`.
lemma resIso_inv_f {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) (i : ℕ) :
    (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
          (barResolution k G)).inv.f i
      = Rep.coinvariantsTensorIndHom S.subtype C ((barComplex k G).X i) := by
  simp only [groupHomology.coinvariantsTensorResProjectiveResolutionIso, Iso.app_inv,
    NatIso.mapHomologicalComplex_inv_app_f, Iso.symm_inv, coinvariantsTensorIndNatIso_hom_app]
  rfl

/-- **Action of `((coinvariantsTensor k S).map f).app X` on a coinvariants generator.**
Mapping in the first (coefficient) argument of `coinvariantsTensor` sends
`⟦a ⊗ₜ b⟧ ↦ ⟦f.hom a ⊗ₜ b⟧`; the first-argument twin of `coinvTensorObj_map_mk`. -/
private lemma coinvariantsTensor_map_app_mk {S : Type u} [Group S] {A B : Rep.{u} k S}
    (f : A ⟶ B) (X : Rep.{u} k S) (a : A) (b : X) :
    ModuleCat.Hom.hom (((coinvariantsTensor k S).map f).app X)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (f.hom a ⊗ₜ[k] b) := rfl

/-- The two chain-level constituents of the naturality square, evaluated on a
generator `⟦⟦h ⊗ₜ ·⟧ ⊗ₜ w⟧`: both `coinvariantsTensorIndHom` factors and the
induced-coefficient corestriction agree.  This is the point content of
`indIso_chainNaturality` once the outer isomorphisms have been unwound. -/
private lemma indHom_coinvTensorMap_gen {G : Type u} [Group G] (S : Subgroup G)
    {A B : Rep.{u} k S} (f : A ⟶ B) (Y : Rep.{u} k G) (h : G) (a : A) (w : Y) :
    ModuleCat.Hom.hom (Rep.coinvariantsTensorIndHom S.subtype B Y)
        (Coinvariants.mk _
          (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] f.hom a) ⊗ₜ[k] w))
      = ModuleCat.Hom.hom (((coinvariantsTensor k S).map f).app (Rep.res S.subtype Y))
          (ModuleCat.Hom.hom (Rep.coinvariantsTensorIndHom S.subtype A Y)
            (Coinvariants.mk _
              (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a) ⊗ₜ[k] w))) := by
  rw [show ModuleCat.Hom.hom (Rep.coinvariantsTensorIndHom S.subtype B Y)
        (Coinvariants.mk _
          (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] f.hom a) ⊗ₜ[k] w))
      = Coinvariants.mk _ (f.hom a ⊗ₜ[k] Y.ρ h w) from
        Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S.subtype h (f.hom a) w]
  rw [show (ModuleCat.Hom.hom (Rep.coinvariantsTensorIndHom S.subtype A Y)
        (Coinvariants.mk _ (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a) ⊗ₜ[k] w)))
      = Coinvariants.mk _ (a ⊗ₜ[k] Y.ρ h w) from
        Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S.subtype h a w]
  rw [coinvariantsTensor_map_app_mk]

/-- `indMap` on a generator `⟦h ⊗ₜ a⟧`. -/
private lemma indMap_hom_mk {G : Type u} [Group G] (S : Subgroup G) {A B : Rep.{u} k S}
    (f : A ⟶ B) (h : G) (a : A) :
    (Rep.indMap S.subtype f).hom
        (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a))
      = Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] f.hom a) := by
  simp [Rep.indMap, Coinvariants.map_mk]

section IndBaseChange

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂] (φ : G₁ →* G₂)
  {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

/-- Underlying `k`-linear map of the cross-group induced coefficient morphism `Ψ`:
the descent of `(lmapDomain k k φ).rTensor _ ∘ (id ⊗ coeff)` through the two
coinvariants quotients.  On a generator `⟦single g₁ ⊗ₜ a⟧` it sends
`single g₁ ⊗ₜ a ↦ ⟦single (φ g₁) ⊗ₜ coeff.hom a⟧`.

Well-definedness (the `Coinvariants.lift` hypothesis) uses the `(φ, ψ)`
compatibility `S₂.subtype ∘ ψ = φ ∘ S₁.subtype` and the `S₁`-equivariance of
`coeff`. -/
noncomputable def indBaseChangeUnderlying :
    IndV S₁.subtype A₁.ρ →ₗ[k] IndV S₂.subtype A₂.ρ :=
  Coinvariants.lift _
    (Coinvariants.mk _ ∘ₗ
      ((MonoidAlgebra.mapDomainLinearMap k k φ).rTensor A₂ ∘ₗ
        coeff.hom.toLinearMap.lTensor (MonoidAlgebra k G₁)))
    (fun s => by
      refine TensorProduct.ext' fun x a => ?_
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [add_tmul, map_add, map_add, hp, hq, ← map_add, ← add_tmul]
      | single g₁ r =>
        simp only [LinearMap.coe_comp, Function.comp_apply, tprod_apply, TensorProduct.map_tmul,
          MonoidHom.comp_apply, Representation.ofMulAction_single, smul_eq_mul,
          LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single,
          Representation.IntertwiningMap.coe_toLinearMap]
        rw [hom_comm_apply coeff s a, Rep.coe_res_obj_ρ', map_mul,
          show φ (S₁.subtype s) = S₂.subtype (ψ s) from (congrArg (fun η => η s) hψ.symm)]
        rw [show ((MonoidAlgebra.single ((S₂.subtype (ψ s)) * φ g₁) r) ⊗ₜ[k]
              A₂.ρ (ψ s) (coeff.hom a))
            = (Representation.tprod ((Representation.leftRegular k G₂).comp S₂.subtype) A₂.ρ) (ψ s)
                (MonoidAlgebra.single (φ g₁) r ⊗ₜ[k] coeff.hom a) from by
              simp [tprod_apply, Representation.ofMulAction_single]]
        rw [Coinvariants.mk_self_apply])

/-- Generator formula for `indBaseChangeUnderlying`, phrased via `IndV.mk`. -/
lemma indBaseChangeUnderlying_indVmk (g₁ : G₁) (a : A₁) :
    indBaseChangeUnderlying φ ψ hψ coeff (IndV.mk S₁.subtype A₁.ρ g₁ a)
      = IndV.mk S₂.subtype A₂.ρ (φ g₁) (coeff.hom a) := by
  rw [IndV.mk, IndV.mk, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    TensorProduct.mk_apply, indBaseChangeUnderlying, Coinvariants.lift_mk, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    MonoidAlgebra.mapDomainLinearMap_single, Representation.IntertwiningMap.coe_toLinearMap]

/-- Generator formula for `indBaseChangeUnderlying`. -/
lemma indBaseChangeUnderlying_mk (g₁ : G₁) (a : A₁) :
    indBaseChangeUnderlying φ ψ hψ coeff
        (Coinvariants.mk _ (MonoidAlgebra.single g₁ (1 : k) ⊗ₜ[k] a))
      = Coinvariants.mk _ (MonoidAlgebra.single (φ g₁) (1 : k) ⊗ₜ[k] coeff.hom a) := by
  rw [indBaseChangeUnderlying, Coinvariants.lift_mk, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    MonoidAlgebra.mapDomainLinearMap_single, Representation.IntertwiningMap.coe_toLinearMap]

/-- **The cross-group induced coefficient morphism `Ψ`.**

Given `φ : G₁ →* G₂`, subgroups `S₁ ≤ G₁`, `S₂ ≤ G₂`, a group hom `ψ : S₁ →* S₂`
with `S₂.subtype ∘ ψ = φ ∘ S₁.subtype`, and a compatible coefficient morphism
`coeff : A₁ ⟶ res ψ A₂`, this is the induced coefficient morphism
`ind S₁.subtype A₁ ⟶ res φ (ind S₂.subtype A₂)` sending `⟦single g₁ ⊗ₜ a⟧` to
`⟦single (φ g₁) ⊗ₜ coeff.hom a⟧`.

This is the genuine cross-group analogue of Mathlib's same-group `Rep.indMap`
(`RepresentationTheory/Induced.lean`), which changes the ambient group along `φ`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def indChangeOfGroupMap :
    Rep.ind S₁.subtype A₁ ⟶ Rep.res φ (Rep.ind S₂.subtype A₂) :=
  Rep.ofHom ⟨indBaseChangeUnderlying φ ψ hψ coeff, fun g₁ => by
    refine IndV.hom_ext _ _ fun h => LinearMap.ext fun a => ?_
    change indBaseChangeUnderlying φ ψ hψ coeff
          (Representation.ind S₁.subtype A₁.ρ g₁ (IndV.mk S₁.subtype A₁.ρ h a))
        = Representation.ind S₂.subtype A₂.ρ (φ g₁)
          (indBaseChangeUnderlying φ ψ hψ coeff (IndV.mk S₁.subtype A₁.ρ h a))
    rw [Representation.ind_mk, indBaseChangeUnderlying_indVmk, indBaseChangeUnderlying_indVmk,
      Representation.ind_mk, map_mul, map_inv]⟩

/-- **Generator formula for the cross-group induced coefficient morphism `Ψ`.** -/
lemma indChangeOfGroupMap_hom_mk (g₁ : G₁) (a : A₁) :
    (indChangeOfGroupMap φ ψ hψ coeff).hom
        (Coinvariants.mk _ (MonoidAlgebra.single g₁ (1 : k) ⊗ₜ[k] a))
      = Coinvariants.mk _ (MonoidAlgebra.single (φ g₁) (1 : k) ⊗ₜ[k] coeff.hom a) :=
  indBaseChangeUnderlying_mk φ ψ hψ coeff g₁ a

end IndBaseChange

section CrossGroupResChainMap

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  (φ : G₁ →* G₂) {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

/-- The componentwise `Finsupp.mapDomain` along `φ` on the free `k[G]`-module carrier
`(Fin i → G₁) →₀ (G₁ →₀ k)`: it applies `mapDomain φ` to the inner `k[G₁]` coefficient
and `mapDomain (φ ∘ ·)` to the outer basis index.  On `single x (single g r)` it returns
`single (φ ∘ x) (single (φ g) r)`.  This is the free-level action of
`groupHomology.chainsMap φ` (cf. `chainsMap_f_single`). -/
noncomputable def freeMapφ (i : ℕ) :
    ((Fin i → G₁) →₀ MonoidAlgebra k G₁) →ₗ[k] ((Fin i → G₂) →₀ MonoidAlgebra k G₂) :=
  (lmapDomain (MonoidAlgebra k G₂) k (fun x : Fin i → G₁ => φ ∘ x)) ∘ₗ
    (mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k φ))

-- Transparent wrapper (composite of two known linear maps).
attribute [implicit_reducible] freeMapφ

@[simp] lemma freeMapφ_single_single (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) :
    freeMapφ (k := k) φ i (single x (MonoidAlgebra.single g r))
      = single (φ ∘ x) (MonoidAlgebra.single (φ g) r) := by
  simp [freeMapφ, mapRange.linearMap_apply, mapRange_single,
    MonoidAlgebra.mapDomainLinearMap_single, lmapDomain_apply, mapDomain_single]

/-- **Underlying `k`-linear map of the degreewise cross-group res-based normal-form
chain map `D`.**

Mirroring `indBaseChangeUnderlying`, this is the `Coinvariants.lift` (along the
`(φ, ψ)`-compatible datum) of `Coinvariants.mk ∘ₗ (coeff.hom ⊗ freeMapφ i)`.  On a
generator `⟦a ⊗ₜ single x (single g r)⟧` it returns
`⟦coeff.hom a ⊗ₜ single (φ ∘ x) (single (φ g) r)⟧`.  Well-definedness (`S₁`-invariance)
uses `S₂.subtype ∘ ψ = φ ∘ S₁.subtype` and the `S₁`-equivariance of `coeff`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def DfUnderlying (i : ℕ) :
    (A₁.ρ.tprod (Rep.res S₁.subtype (free k G₁ (Fin i → G₁))).ρ).Coinvariants →ₗ[k]
      (A₂.ρ.tprod (Rep.res S₂.subtype (free k G₂ (Fin i → G₂))).ρ).Coinvariants :=
  Coinvariants.lift _
    (Coinvariants.mk _ ∘ₗ
      TensorProduct.map coeff.hom.toLinearMap (freeMapφ (k := k) φ i))
    (fun s => by
      refine TensorProduct.ext' fun a x => ?_
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [tmul_add, map_add, map_add, hp, hq]
      | single x c =>
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          rw [single_add, tmul_add, map_add, map_add, hp, hq]
        | single g r =>
          simp only [LinearMap.coe_comp, Function.comp_apply, tprod_apply,
            TensorProduct.map_tmul, MonoidHom.comp_apply,
            Representation.IntertwiningMap.coe_toLinearMap, free_single_single,
            freeMapφ_single_single]
          rw [hom_comm_apply coeff s a, Rep.coe_res_obj_ρ', map_mul,
            show φ (S₁.subtype s) = S₂.subtype (ψ s) from (congrArg (fun η => η s) hψ.symm)]
          rw [show (A₂.ρ (ψ s) (coeff.hom a)) ⊗ₜ[k]
                  single (φ ∘ x) (MonoidAlgebra.single (S₂.subtype (ψ s) * φ g) r)
              = (A₂.ρ.tprod (Rep.res S₂.subtype (free k G₂ (Fin i → G₂))).ρ) (ψ s)
                  (coeff.hom a ⊗ₜ[k] single (φ ∘ x) (MonoidAlgebra.single (φ g) r)) from by
                simp [tprod_apply, MonoidHom.comp_apply]]
          exact Coinvariants.mk_self_apply _ (ψ s) _)

@[simp] lemma DfUnderlying_mk (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) (a : A₁) :
    DfUnderlying φ ψ hψ coeff i
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] single (φ ∘ x) (MonoidAlgebra.single (φ g) r)) := by
  rw [DfUnderlying, Coinvariants.lift_mk, LinearMap.comp_apply, TensorProduct.map_tmul,
    Representation.IntertwiningMap.coe_toLinearMap, freeMapφ_single_single]

/-- **Degreewise underlying `ModuleCat` map of the cross-group res-based normal-form
chain map `D`.** -/
noncomputable def Df (i : ℕ) :
    (((resFunctor S₁.subtype).mapProjectiveResolution
          (barResolution k G₁)).complex.coinvariantsTensorObj A₁).X i
      ⟶ (((resFunctor S₂.subtype).mapProjectiveResolution
          (barResolution k G₂)).complex.coinvariantsTensorObj A₂).X i :=
  ModuleCat.ofHom (DfUnderlying φ ψ hψ coeff i)

/-- **Generator formula for `Df`.** -/
lemma Df_mk (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) (a : A₁) :
    ModuleCat.Hom.hom (Df φ ψ hψ coeff i)
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] single (φ ∘ x) (MonoidAlgebra.single (φ g) r)) := by
  rw [Df]
  exact DfUnderlying_mk φ ψ hψ coeff i x g r a

/-- **Generator formula for `Df`, on the `single (1 : G) (1 : k)` unit coefficient.** -/
lemma Df_mk_one (i : ℕ) (x : Fin i → G₁) (a : A₁) :
    ModuleCat.Hom.hom (Df φ ψ hψ coeff i)
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single (1 : G₁) (1 : k))))
      = Coinvariants.mk _
          (coeff.hom a ⊗ₜ[k] single (φ ∘ x) (MonoidAlgebra.single (1 : G₂) (1 : k))) := by
  have := Df_mk φ ψ hψ coeff i x (1 : G₁) (1 : k) a
  simpa using this

/-- **Action of `((coinvariantsTensor k S).obj A).map η)` on a coinvariants generator.**
Mapping in the second (tensor) argument of `coinvariantsTensor` sends
`⟦a ⊗ₜ b⟧ ↦ ⟦a ⊗ₜ η.hom b⟧`. -/
private lemma coinvTensorObj_map_mk {S : Type u} [Group S] {A X Y : Rep.{u} k S}
    (η : X ⟶ Y) (a : A) (b : X) :
    ModuleCat.Hom.hom (((coinvariantsTensor k S).obj A).map η)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (a ⊗ₜ[k] η.hom b) := by
  simp only [Rep.coinvariantsTensor]
  rfl

/-- **Second-argument functoriality on a generator, at Mathlib's `coinvariantsTensorMk`
spelling** (precedent `CFT/Foundations/TateNegModel.lean`).  Stated with
`coinvariantsTensorMk A B a b`, which pins the coinvariants index through `B`, so it rewrites by
plain `rw` wherever the object is `B` (no `tprod`/`tensorObj` crossing at the consumer). -/
lemma coinvTensorObj_map_coinvariantsTensorMk {S : Type u} [Group S] {A X Y : Rep.{u} k S}
    (η : X ⟶ Y) (a : A) (b : X) :
    (((coinvariantsTensor k S).obj A).map η).hom (coinvariantsTensorMk A X a b)
      = coinvariantsTensorMk A Y a (η.hom b) := rfl

/-- **Generator formula for the differential of `C.coinvariantsTensorObj A`, at the
`coinvariantsTensorMk` spelling.** -/
@[simp] lemma coinvariantsTensorObj_d_coinvariantsTensorMk {S : Type u} [Group S]
    {A : Rep.{u} k S} (C : ChainComplex (Rep.{u} k S) ℕ) (i j : ℕ) (a : A) (b : C.X i) :
    ((C.coinvariantsTensorObj A).d i j).hom (coinvariantsTensorMk A (C.X i) a b)
      = coinvariantsTensorMk A (C.X j) a ((C.d i j).hom b) :=
  coinvTensorObj_map_coinvariantsTensorMk (C.d i j) a b

/-- **Generator formula for the bar-resolution differential** on `single x (single g r)`.
Extends `barComplex.d_single` (which handles the `single 1 1` coefficient) to a general
inner `single g r`, using the `k[G]`-equivariance of `barComplex.d`. -/
lemma barD_single {G : Type u} [Group G] (i : ℕ) (x : Fin (i + 1) → G) (g : G) (r : k) :
    (barComplex.d k G i).hom (single x (MonoidAlgebra.single g r))
      = single (fun j => x j.succ) (MonoidAlgebra.single (g * x 0) r)
        + Finset.univ.sum fun jj : Fin (i + 1) =>
            single (Fin.contractNth jj (· * ·) x)
              (MonoidAlgebra.single g (r * (-1 : k) ^ ((jj : ℕ) + 1))) := by
  have hgen : single x (MonoidAlgebra.single g r)
      = r • (Representation.free k G (Fin (i + 1) → G)) g
          (single x (MonoidAlgebra.single (1 : G) (1 : k))) := by
    rw [Representation.free_single_single, mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  rw [hgen, map_smul, Rep.hom_comm_apply, barComplex.d_single, map_add, map_sum, smul_add]
  congr 1
  · rw [Representation.free_single_single, Finsupp.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [Representation.free_single_single, mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_comm]

/-- **Generator formula for the differential of the res-based normal-form complex.**
The differential of `(Res(S) barResolution)_S ⊗ A` at `(i+1) ⟶ i` acts on a coinvariants
generator `⟦a ⊗ₜ b⟧` by applying the bar differential to the free-module factor. -/
lemma coinvResBarD_mk {G : Type u} [Group G] {S : Subgroup G} {A : Rep.{u} k S} (i : ℕ)
    (a : A) (b : (barComplex k G).X (i + 1)) :
    ModuleCat.Hom.hom
        ((((resFunctor S.subtype).mapProjectiveResolution
            (barResolution k G)).complex.coinvariantsTensorObj A).d (i + 1) i)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (a ⊗ₜ[k] (barComplex.d k G i).hom b) :=
  -- Reusable differential-on-generators identity; the proof pushes `Coinvariants.map`
  -- of the `res`-bar differential through the generator via `coinvTensorObj_map_mk`,
  -- modulo the `.X`/`.obj` (`tprod` vs `curriedTensor`) representation defeq bridging.
  by
    -- The differential of the `coinvariantsTensorObj` of the mapped resolution unfolds, via
    -- `Functor.mapHomologicalComplex_obj_d` (applied at both functor layers), to
    -- `((coinvariantsTensor k S).obj A).map ((resFunctor S.subtype).map (barComplex.d k G i))`.
    -- Turn the target's `barComplex.d k G i` back into `(barComplex k G).d (i+1) i` so that the
    -- whole equation is *definitionally* the `coinvTensorObj_map_mk` instance for the mapped
    -- resolution differential (the `.d` of `coinvariantsTensorObj` unfolds structurally to
    -- `((coinvariantsTensor k S).obj A).map
    --    ((resFunctor S.subtype).map ((barComplex k G).d (i+1) i))`,
    -- and `.X`/`.obj`, `resFunctor.map p |>.hom` vs `p.hom` are all defeq).
    rw [← barComplex.d_def]
    exact coinvTensorObj_map_mk (k := k) (S := S) (A := A)
      ((resFunctor S.subtype).map ((barComplex k G).d (i + 1) i)) a b

section ResBarSingle

/-- **The bar generator `single x (single g r)`, typed on the res-bar object.**
`Finsupp.single x (MonoidAlgebra.single g r)` is an element of the `(Fin i → G) →₀ k[G]` carrier;
this relabels it as an element of the `i`-th object of `Res(S)` of the bar resolution, so that
the `coinvariantsTensorMk` generator formulas below (`Df_resBarSingle`, `resBarD_resBarSingle`)
rewrite by plain `rw` (the carrier crossing happens once, in `single_eq_resBarSingle`).
Tagged `@[implicit_reducible]`: a transparent re-typing of `Finsupp.single`, no construction. -/
@[implicit_reducible] noncomputable def resBarSingle {G : Type u} [Group G] (S : Subgroup G)
    {i : ℕ} (x : Fin i → G) (g : G) (r : k) :
    (((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex.X i :) :=
  single x (MonoidAlgebra.single g r)

/-- Re-type a bar generator onto the res-bar object (the one carrier crossing). -/
lemma single_eq_resBarSingle {G : Type u} [Group G] (S : Subgroup G) {i : ℕ} (x : Fin i → G)
    (g : G) (r : k) :
    single x (MonoidAlgebra.single g r) = resBarSingle (k := k) S x g r := rfl

/-- **Generator formula for `Df` at the `coinvariantsTensorMk`/`resBarSingle` spelling.** -/
lemma Df_resBarSingle (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) (a : A₁) :
    ModuleCat.Hom.hom (Df φ ψ hψ coeff i)
        (coinvariantsTensorMk A₁ (((resFunctor S₁.subtype).mapProjectiveResolution
          (barResolution k G₁)).complex.X i) a (resBarSingle S₁ x g r))
      = coinvariantsTensorMk A₂ (((resFunctor S₂.subtype).mapProjectiveResolution
          (barResolution k G₂)).complex.X i) (coeff.hom a) (resBarSingle S₂ (φ ∘ x) (φ g) r) :=
  Df_mk φ ψ hψ coeff i x g r a

/-- **The res-bar differential on a `resBarSingle` generator** (`barD_single` re-typed). -/
lemma resBarD_resBarSingle {G : Type u} [Group G] (S : Subgroup G) (i : ℕ)
    (x : Fin (i + 1) → G) (g : G) (r : k) :
    (((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex.d (i + 1) i).hom
        (resBarSingle S x g r)
      = resBarSingle S (fun j => x j.succ) (g * x 0) r
        + Finset.univ.sum fun jj : Fin (i + 1) =>
            resBarSingle S (Fin.contractNth jj (· * ·) x) g (r * (-1 : k) ^ ((jj : ℕ) + 1)) := by
  have h := barD_single (k := k) i x g r
  rw [← barComplex.d_def] at h
  exact h

end ResBarSingle

/-- **Single-generator differential-compatibility for `D`.**

The core `comm'` obligation for the chain map `D`, evaluated on a single coinvariants
generator `⟦a ⊗ₜ single x (single g r)⟧`.  The full `comm'` reduces to this by `k`-linearity
(the `Coinvariants`/`TensorProduct`/`Finsupp` inductions in `D` below).

Mathematically it holds because pushing `Df` through the bar differential replaces every
group element by its `φ`-image, matching the target differential since `φ` is a monoid hom
commuting with `Fin.contractNth` multiplication (`Fin.comp_contractNth`); the intended proof
rewrites `Df_mk`, `coinvResBarD_mk`, `barD_single` and matches the two combinatorial sums
termwise.  The proof moves the generator to Mathlib's `coinvariantsTensorMk` spelling and
re-types the bar generator onto the res-bar object (`single_eq_resBarSingle`), after which
`Df_resBarSingle`, `coinvariantsTensorObj_d_coinvariantsTensorMk` and `resBarD_resBarSingle`
rewrite by plain `rw`; the two combinatorial sums are matched termwise via `map_mul` (for the
leading `φ g * φ (x 0)`) and `Fin.comp_contractNth` (φ commutes with the `contractNth`
multiplication).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma Df_comm_single (j : ℕ) (a : A₁) (x : Fin (j + 1) → G₁) (g : G₁) (r : k) :
    ModuleCat.Hom.hom
        ((((resFunctor S₂.subtype).mapProjectiveResolution
            (barResolution k G₂)).complex.coinvariantsTensorObj A₂).d (j + 1) j)
        (ModuleCat.Hom.hom (Df φ ψ hψ coeff (j + 1))
          (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r))))
      = ModuleCat.Hom.hom (Df φ ψ hψ coeff j)
        (ModuleCat.Hom.hom
          ((((resFunctor S₁.subtype).mapProjectiveResolution
              (barResolution k G₁)).complex.coinvariantsTensorObj A₁).d (j + 1) j)
          (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))) := by
  rw [← coinvariantsTensorMk_apply (A := A₁) (B := ((resFunctor S₁.subtype).mapProjectiveResolution
      (barResolution k G₁)).complex.X (j + 1)) a (single x (MonoidAlgebra.single g r)),
    single_eq_resBarSingle S₁, Df_resBarSingle, coinvariantsTensorObj_d_coinvariantsTensorMk,
    coinvariantsTensorObj_d_coinvariantsTensorMk, resBarD_resBarSingle, resBarD_resBarSingle,
    map_add, map_add, map_sum, map_sum, map_add, map_sum, Df_resBarSingle, map_mul]
  refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun jj _ => ?_)
  rw [Df_resBarSingle, Fin.comp_contractNth (· * ·) (· * ·) (f := ⇑φ) φ.map_mul]

-- The generator-wise `d`-compatibility comparison is heartbeat-heavy.
set_option backward.isDefEq.respectTransparency false in
/-- **The cross-group res-based normal-form chain map `D`.**

Bundles the degreewise family `Df i` into a genuine `HomologicalComplex.Hom` of the two
`coinvariantsTensorObj` complexes, with the differential-compatibility `comm'` proved on
generators: pushing `Df` through the bar differential replaces every group element by its
`φ`-image, which matches because `φ` is a monoid hom commuting with `Fin.contractNth`
multiplication (`Fin.comp_contractNth`) and with the coefficient descent `coeff`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def D :
    ((resFunctor S₁.subtype).mapProjectiveResolution
          (barResolution k G₁)).complex.coinvariantsTensorObj A₁
      ⟶ ((resFunctor S₂.subtype).mapProjectiveResolution
          (barResolution k G₂)).complex.coinvariantsTensorObj A₂ where
  f i := Df φ ψ hψ coeff i
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    induction z using Representation.Coinvariants.induction_on with
    | h t =>
      induction t using TensorProduct.inductionOn with
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b =>
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        -- reduce to a free-module generator `single x (single g r)`
        induction b using Finsupp.induction_linear with
        | zero => simp only [tmul_zero, map_zero]
        | add p q hp hq =>
          simp only [tmul_add, map_add, hp, hq]
        | single x c =>
          induction c using MonoidAlgebra.induction_linear with
          | zero => simp only [Finsupp.single_zero, tmul_zero, map_zero]
          | add p q hp hq =>
            simp only [single_add, tmul_add, map_add, hp, hq]
          | single g r =>
            exact Df_comm_single φ ψ hψ coeff j a x g r

-- Transparent wrapper (`HomologicalComplex.Hom` literal whose components are `Df`).
attribute [implicit_reducible] D

/-- **Free-level generator commutation of `freeMapφ` with the bar differential.**

`freeMapφ` intertwines the two bar differentials on a generator `single x (single g r)`:
applying the differential then `φ`-ing every group element agrees with `φ`-ing first and
then applying the target differential.  Mathematically this is `barD_single` matched termwise
via `map_mul` (leading `φ (g * x 0) = φ g * φ (x 0)`) and `Fin.comp_contractNth` (`φ` commutes
with the `contractNth` multiplication).  This is the free-factor content of `Df_comm_single`,
before tensoring with `coeff` and descending to coinvariants.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma freeMapφ_comm_single (i : ℕ) (x : Fin (i + 1) → G₁) (g : G₁) (r : k) :
    freeMapφ (k := k) φ i ((barComplex.d k G₁ i).hom (single x (MonoidAlgebra.single g r)))
      = (barComplex.d k G₂ i).hom
          (freeMapφ (k := k) φ (i + 1) (single x (MonoidAlgebra.single g r))) := by
  rw [barD_single, freeMapφ_single_single, barD_single]
  simp only [map_add, map_sum, freeMapφ_single_single]
  congr 1
  · rw [map_mul]
    congr 2
  · refine Finset.sum_congr rfl fun jj _ => ?_
    rw [Fin.comp_contractNth (· * ·) (· * ·) (f := ⇑φ) φ.map_mul]

/-- **Full-module version of `freeMapφ_comm_single`.** -/
lemma freeMapφ_comm (i : ℕ) :
    freeMapφ (k := k) φ i ∘ₗ (barComplex.d k G₁ i).hom.toLinearMap
      = (barComplex.d k G₂ i).hom.toLinearMap ∘ₗ freeMapφ (k := k) φ (i + 1) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x c =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | single g r => exact freeMapφ_comm_single φ i x g r

/-- **Underlying `k`-linear map of the res-based bar differential** identifies with the plain
bar differential `barComplex.d` (both `res` and `mapHomologicalComplex`/`mapProjectiveResolution`
layers are transparent on the underlying map). -/
private lemma resBar_d_hom_toLinearMap {H : Type u} [Group H] (T : Subgroup H) (j : ℕ) :
    (((resFunctor T.subtype).mapProjectiveResolution (barResolution k H)).complex.d
          (j + 1) j).hom.toLinearMap
      = (barComplex.d k H j).hom.toLinearMap := by
  change ((((resFunctor T.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (barResolution k H).complex).d (j + 1) j).hom.toLinearMap = _
  rw [Functor.mapHomologicalComplex_obj_d]
  rw [resMap_hom_toLinearMap]
  change ((barComplex k H).d (j + 1) j).hom.toLinearMap = _
  rw [barComplex.d_def]

set_option backward.isDefEq.respectTransparency false in
/-- **Degreewise `Rep`-morphism underlying `barMapφ`.**

The `k`-linear map `freeMapφ φ i`, packaged as the degree-`i` morphism of the cross-group
bar chain map `barMapφ`: a morphism between the `.X i` objects of the two `res`-based bar
complexes.  Its `S₁`-equivariance into `res ψ` uses the compatibility
`S₂.subtype ∘ ψ = φ ∘ S₁.subtype`.  Extracted from `barMapφ` (ELABORATION.md technique 1/4:
the degreewise equivariance `isDefEq` and the differential-compatibility `comm'` each get
their own heartbeat budget, retiring the former single-declaration 4000000 override). -/
noncomputable def barFreeMapφ (i : ℕ) :
    (((resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁)).complex).X i ⟶
      (((resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)).complex)).X i :=
  Rep.ofHom ⟨freeMapφ (k := k) φ i, fun s => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [single_add, map_add, hp, hq]
      | single g r =>
        change freeMapφ (k := k) φ i
              ((Representation.free k G₁ (Fin i → G₁)) (S₁.subtype s)
                (single x (MonoidAlgebra.single g r)))
            = (Representation.free k G₂ (Fin i → G₂)) (S₂.subtype (ψ s))
                (freeMapφ (k := k) φ i (single x (MonoidAlgebra.single g r)))
        rw [Representation.free_single_single, freeMapφ_single_single, freeMapφ_single_single,
          Representation.free_single_single, map_mul,
          show φ (S₁.subtype s) = S₂.subtype (ψ s) from congrArg (fun η => η s) hψ.symm]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The free-level cross-group bar chain map `barMapφ`.**

The genuine `Rep`-chain-map packaging of the free-level shadow `freeMapφ`.  Because it
changes the ambient group along `φ` (and the subgroup along `ψ`), it is stated — like the
coefficient morphism `indChangeOfGroupMap` — as a morphism into the `res ψ` of the target
complex.  Degreewise its underlying morphism is `barFreeMapφ φ ψ hψ i`, and the differential
compatibility is `freeMapφ_comm`.  This is the free factor of the res-based normal-form chain
map `D`, before tensoring with `coeff` and descending to coinvariants.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def barMapφ :
    ((resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁)).complex ⟶
      ((resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)).complex) where
  f i := barFreeMapφ φ ψ hψ i
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext ?_
    refine Representation.IntertwiningMap.ext ?_
    rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap,
      Functor.mapHomologicalComplex_obj_d, resMap_hom_toLinearMap,
      resBar_d_hom_toLinearMap S₂, resBar_d_hom_toLinearMap S₁]
    exact (freeMapφ_comm (k := k) φ j).symm

-- Transparent wrappers, tagged like the `ψ`-side `barFreeMapψ`/`barCoinvψ`: `barFreeMapφ` is
-- `Rep.ofHom` of the known map `freeMapφ`, `barMapφ` the `HomologicalComplex.Hom` literal of it.
attribute [implicit_reducible] barFreeMapφ barMapφ

/-- **Generator formula for `barFreeMapφ` on `single x (single g r)`.** -/
@[simp] lemma barFreeMapφ_hom_single (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) :
    (barFreeMapφ φ ψ hψ i).hom (single x (MonoidAlgebra.single g r))
      = single (φ ∘ x) (MonoidAlgebra.single (φ g) r) :=
  freeMapφ_single_single φ i x g r

/-- **Generator formula for `barMapφ` on `single x (single g r)`.** -/
@[simp] lemma barMapφ_f_single (i : ℕ) (x : Fin i → G₁) (g : G₁) (r : k) :
    ((barMapφ φ ψ hψ).f i).hom (single x (MonoidAlgebra.single g r))
      = single (φ ∘ x) (MonoidAlgebra.single (φ g) r) :=
  freeMapφ_single_single φ i x g r

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
attribute [local implicit_reducible] CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution in
/-- **`D` is the `coinvariantsTensor` image of `(coeff, barMapφ)`, on generators.**

The degreewise map `(D φ ψ hψ coeff).f i` acts on a coinvariants generator `⟦a ⊗ₜ b⟧`
exactly as the `coinvariantsTensor` bifunctor acts on the pair `(coeff, barMapφ)`:
`⟦a ⊗ₜ b⟧ ↦ ⟦coeff.hom a ⊗ₜ (barMapφ).f i b⟧`.  This is the generator identification the
task requires; it is proved by reducing `b` to a free generator `single x (single g r)` and
applying `Df_mk` together with `barMapφ_f_single`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem D_eq_coinvariantsTensor_barMapφ_mk (i : ℕ) (a : A₁) (b : (barComplex k G₁).X i) :
    ModuleCat.Hom.hom ((D φ ψ hψ coeff).f i) (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] ((barMapφ φ ψ hψ).f i).hom b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp only [tmul_zero, map_zero]
  | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | single x c =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero, tmul_zero, map_zero]
    | add p q hp hq => simp only [single_add, tmul_add, map_add, hp, hq]
    | single g r =>
      rw [barMapφ_f_single]
      exact Df_mk φ ψ hψ coeff i x g r a

/-! ### STEP C target data: `res_ψ P₂` as an acyclic (non-projective) resolution

For the change-of-group normal-form witness (`LiftHomotopyAcyclic.liftHomotopyAcyclic`)
we need to compare two lifts into the target complex `res_ψ P₂.complex`, where
`P₂ := (resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)` is a projective
resolution over `S₂`.  Restricting along the group hom `ψ : S₁ →* S₂` (an EXACT functor)
keeps the complex acyclic but destroys projectivity of its objects, so it is not a
`ProjectiveResolution`; instead we assemble its augmentation and package its exactness as the
`LiftHomotopyAcyclic.ExactData`. -/

/-- The projective resolution `P₂` over `S₂` obtained by restricting the bar resolution of
`G₂` along the inclusion `S₂.subtype`.  Its resolved object is
`(resFunctor S₂.subtype).obj (trivial k G₂ k)`. -/
noncomputable abbrev stepCTargetP₂ (_ψ : S₁ →* S₂) :
    ProjectiveResolution ((Rep.resFunctor S₂.subtype).obj (Rep.trivial k G₂ k)) :=
  (Rep.resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)

/-- `Qcx := res_ψ P₂.complex`, the STEP C target chain complex over `S₁`. -/
noncomputable abbrev stepCTargetComplex : ChainComplex (Rep.{u} k S₁) ℕ :=
  ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (stepCTargetP₂ ψ).complex

/-- `Z := res_ψ` of `P₂`'s resolved object, the degree-`0` object the augmentation lands in. -/
noncomputable abbrev stepCTargetObj : Rep.{u} k S₁ :=
  (Rep.resFunctor ψ).obj ((Rep.resFunctor S₂.subtype).obj (Rep.trivial k G₂ k))

/-- **STEP C target augmentation `Qπ`.**  It is the `resFunctor ψ` image of `P₂.π`,
post-composed with the `singleMapHomologicalComplex` glue that identifies
`res_ψ (single₀ W)` with `single₀ (res_ψ W)` (both `single₀` and `res` are additive, so
this is the naturality iso of `single₀` under the additive functor `resFunctor ψ`).  This is
precisely the shape of `ProjectiveResolution.mapProjectiveResolution`'s `π`, except that
`resFunctor ψ` does not preserve projective objects, so we build it by hand.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def stepCTargetπ :
    stepCTargetComplex ψ ⟶ (ChainComplex.single₀ (Rep.{u} k S₁)).obj (stepCTargetObj ψ) :=
  ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).map (stepCTargetP₂ ψ).π ≫
    (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor ψ)
      (ComplexShape.down ℕ) 0).hom.app _

-- Transparent wrapper (two-factor composite of known chain maps).
attribute [implicit_reducible] stepCTargetπ

/-- Restriction along the group hom `ψ` preserves homology (it is exact: simultaneously a
left and a right adjoint), packaged from `Rep.shortExact_res` via `Functor.exact_tfae`. -/
instance : (Rep.resFunctor.{u} (k := k) ψ).PreservesHomology :=
  ((Rep.resFunctor.{u} (k := k) ψ).exact_tfae.out 1 3).mp
    (fun _ hS => (Rep.shortExact_res ψ).2 hS)

/-- **STEP C `ExactData` for `(Qcx, Qπ)`.**  Transports `P₂`'s exactness data
(`exact₀` / `exact_succ`) along the EXACT functor `resFunctor ψ` (`ShortComplex.Exact.map`,
using the `PreservesHomology` instance above).  In positive degrees the mapped short complex is
definitionally the required one (`Qcx.d = resFunctor ψ` on `P₂.complex.d`); in degree `0` the
mapped augmentation `resFunctor ψ (P₂.π.f 0)` differs from `Qπ.f 0` only by the
`singleMapHomologicalComplex` iso factor, absorbed by an isomorphism of short complexes.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem stepCTargetExactData :
    ContinuousCohomology.LiftHomotopyAcyclic.ExactData
      (stepCTargetComplex (k := k) ψ) (stepCTargetπ (k := k) ψ) where
  exact₀ := by
    have h := (stepCTargetP₂ ψ).exact₀.map (Rep.resFunctor.{u} (k := k) ψ)
    refine ShortComplex.exact_of_iso ?_ h
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      ((HomologicalComplex.eval (Rep.{u} k S₁) (ComplexShape.down ℕ) 0).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor ψ)
          (ComplexShape.down ℕ) 0).app _)) ?_ ?_
    · simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, Iso.refl_hom, Category.comp_id,
        Category.id_comp]
      rfl
    · simp only [ShortComplex.map_X₂, ShortComplex.map_X₃, Iso.refl_hom, Category.id_comp,
        Functor.mapIso_hom, HomologicalComplex.eval_map]
      rfl
  exactSucc n := by
    have h := ((stepCTargetP₂ ψ).exact_succ n).map (Rep.resFunctor.{u} (k := k) ψ)
    exact h

end CrossGroupResChainMap

section CrossGroupChainNaturality

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  (φ : G₁ →* G₂) {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

open Classical in
/-- **Generator content of the change-of-group chain-naturality square.**
The two `coinvariantsTensorIndHom` factors and the res-based normal-form map `Df`
agree on a generator `⟦⟦single h 1 ⊗ a⟧ ⊗ single g (single 1 1)⟧`, using
`coinvariantsTensorIndHom_mk_tmul_indVMk` on both sides, `free_single_single` to
reduce the bar-module actions, and `Df_mk`.  Stated at plain (non-`.X i`) types so
that `indChangeOfGroup_chainNaturality` can close its goal by `exact` up to defeq
(cf. `indHom_coinvTensorMap_gen`). -/
-- Made public (was `private`): see the note on `chainsIso_hom_f_single`.  This is the
-- generator content that closes the change-of-group naturality square, reused by
-- `HomologyIndIsoCoinf.coinflationRelabelNormalFormChainMap_eq_D`.
lemma crossIndHom_Df_gen (i : ℕ) (h : G₁) (a : A₁) (g : Fin i → G₁) :
    ModuleCat.Hom.hom (Rep.coinvariantsTensorIndHom S₂.subtype A₂ ((barComplex k G₂).X i))
        (Coinvariants.mk _ (Coinvariants.mk _
            (MonoidAlgebra.single (φ h) (1 : k) ⊗ₜ[k] coeff.hom a)
          ⊗ₜ[k] Finsupp.single (φ ∘ g) (MonoidAlgebra.single (1 : G₂) (1 : k))))
      = ModuleCat.Hom.hom (Df φ ψ hψ coeff i)
          (ModuleCat.Hom.hom
            (Rep.coinvariantsTensorIndHom S₁.subtype A₁ ((barComplex k G₁).X i))
            (Coinvariants.mk _ (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)
              ⊗ₜ[k] Finsupp.single g (MonoidAlgebra.single (1 : G₁) (1 : k))))) := by
  rw [show ModuleCat.Hom.hom
          (Rep.coinvariantsTensorIndHom S₂.subtype A₂ ((barComplex k G₂).X i))
        (Coinvariants.mk _ (Coinvariants.mk _
            (MonoidAlgebra.single (φ h) (1 : k) ⊗ₜ[k] coeff.hom a)
          ⊗ₜ[k] Finsupp.single (φ ∘ g) (MonoidAlgebra.single (1 : G₂) (1 : k))))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k]
          ((barComplex k G₂).X i).ρ (φ h)
            (Finsupp.single (φ ∘ g) (MonoidAlgebra.single (1 : G₂) (1 : k))))
      from Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S₂.subtype (φ h) (coeff.hom a) _]
  rw [show ModuleCat.Hom.hom
          (Rep.coinvariantsTensorIndHom S₁.subtype A₁ ((barComplex k G₁).X i))
        (Coinvariants.mk _ (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)
          ⊗ₜ[k] Finsupp.single g (MonoidAlgebra.single (1 : G₁) (1 : k))))
      = Coinvariants.mk _ (a ⊗ₜ[k]
          ((barComplex k G₁).X i).ρ h (Finsupp.single g (MonoidAlgebra.single (1 : G₁) (1 : k))))
      from Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S₁.subtype h a _]
  rw [show ((barComplex k G₂).X i).ρ (φ h)
          (Finsupp.single (φ ∘ g) (MonoidAlgebra.single (1 : G₂) (1 : k)))
        = Finsupp.single (φ ∘ g) (MonoidAlgebra.single (φ h) (1 : k)) from by
      rw [Representation.free_single_single]; rw [mul_one]]
  rw [show ((barComplex k G₁).X i).ρ h (Finsupp.single g (MonoidAlgebra.single (1 : G₁) (1 : k)))
        = Finsupp.single g (MonoidAlgebra.single h (1 : k)) from by
      rw [Representation.free_single_single]; rw [mul_one]]
  -- erw kept (T): the `curriedTensor`/`tprod` index of `Coinvariants.mk` differs
  erw [Df_mk]
  rfl

/-- **Folded-factor form of the change-of-group naturality square on a generator.**

This is the degreewise-on-generators identity that
`indChangeOfGroup_chainNaturality` produces internally, *before* the
`inhomogeneousChainsIso` (`chainsIso_hom_f_single'`) and
`coinvariantsTensorResProjectiveResolutionIso` (`resIso_inv_f`) factors are
unfolded — i.e. with those two comparison isos still folded and applied to the
`inhomogeneousChains` generator `single g ⟦single h 1 ⊗ a⟧` (resp. its
`indChangeOfGroupMap`-image `single (φ∘g) ⟦single (φ h) 1 ⊗ coeff a⟧`).

It is the exact generator goal reached by the descent in
`HomologyIndIsoCoinf.coinflationRelabelNormalFormChainMap_eq_D` after
`groupHomology.inhomogeneousChains.ext → IndV.hom_ext → LinearMap.ext →
chainsMap_f_single → indChangeOfGroupMap_hom_mk`.  That descent cannot unfold the
folded factors itself: downstream the `D.f i` codomain is presented in
`(barResolution _).complex.coinvariantsTensorObj` object form, so once the
residual `coinvariantsTensorResProjectiveResolutionIso.inv.f i` factor is rewritten
to `barComplex` form the surrounding `D.f i` application is no longer type-correct
at `instances` transparency and `rw`/`erw` on the remaining
`inhomogeneousChainsIso.hom.f i` factor either fails to build a motive or forces the
whole `Ind`/`coinvariantsTensor` boundary through `whnf` (deterministic timeout).
Here in the Shapiro file the same unfolding rewrites elaborate cheaply (native object
form, small `.X i` free-module vertices), closing on `crossIndHom_Df_gen`; the folded
statement then transports across the object seam by plain `exact` downstream because a
generator identity has no `≫` intermediate object to disambiguate.  Carries explicit
`[DecidableEq G₁] [DecidableEq G₂]` binders (rather than the ambient
`Classical.propDecidable`) so downstream users whose groups carry `DecidableEq`
instances match `chainsIso_hom_f_single'`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma indChangeOfGroup_chainNaturality_gen [DecidableEq G₁] [DecidableEq G₂]
    (i : ℕ) (h : G₁) (a : A₁) (g : Fin i → G₁) :
    ModuleCat.Hom.hom
        ((groupHomology.coinvariantsTensorResProjectiveResolutionIso S₂ A₂
              (barResolution k G₂)).inv.f i)
        (ModuleCat.Hom.hom
          ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S₂.subtype A₂)).hom.f i)
          (Finsupp.single (⇑φ ∘ g)
            (Representation.Coinvariants.mk _
              (MonoidAlgebra.single (φ h) (1 : k) ⊗ₜ[k] coeff.hom a))))
      = ModuleCat.Hom.hom ((D φ ψ hψ coeff).f i)
          (ModuleCat.Hom.hom
            ((groupHomology.coinvariantsTensorResProjectiveResolutionIso S₁ A₁
                  (barResolution k G₁)).inv.f i)
            (ModuleCat.Hom.hom
              ((groupHomology.inhomogeneousChainsIso
                  (Rep.ind.{_, _, _, u} S₁.subtype A₁)).hom.f i)
              (Finsupp.single g
                (Representation.Coinvariants.mk _
                  (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a))))) := by
  rw [chainsIso_hom_f_single', chainsIso_hom_f_single', resIso_inv_f, resIso_inv_f]
  exact crossIndHom_Df_gen φ ψ hψ coeff i h a g

-- The change-of-group generator computation is heartbeat-heavy.
attribute [local implicit_reducible] LinearMap.mk₂ CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution LinearMap.mk₂'ₛₗ Finsupp.singleAddHom HomologicalComplex.comp LinearMap.mk₂' TensorProduct.mk Finsupp.lsingle in
open Classical in
/-- **Change-of-group chain-level naturality square for Shapiro's iso (on generators).**

The group-change analogue of `indIso_chainNaturality`.  For `φ : G₁ →* G₂`,
subgroups `S₁ ≤ G₁`, `S₂ ≤ G₂`, a group hom `ψ : S₁ →* S₂` with
`S₂.subtype ∘ ψ = φ ∘ S₁.subtype`, and a compatible coefficient morphism
`coeff : A₁ ⟶ res ψ A₂`, the cross-group chain map
`groupHomology.chainsMap φ (indChangeOfGroupMap …)` (over the ambient groups
`G₁`, `G₂`, on the induced objects) intertwines, across the two
`inhomogeneousChainsIso` + `coinvariantsTensorResProjectiveResolutionIso` bridges,
the cross-group res-based normal-form chain map `D`.

This is a genuine CHAIN-LEVEL identity (not conjugated by any
`groupHomologyIso`/`torIso`), hence non-circular with respect to
`indIso_coinflation_corLayer_compat`.  It is proved on generators exactly like
`indIso_chainNaturality`, the point content being that the `G₂`-side action
`A₂.ρ (φ h) _` matches the `ψ`-side action under the compatibility
`S₂.subtype ∘ ψ = φ ∘ S₁.subtype` — the generator formula of
`indChangeOfGroupMap`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem indChangeOfGroup_chainNaturality :
    groupHomology.chainsMap φ (indChangeOfGroupMap φ ψ hψ coeff)
        ≫ ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S₂.subtype A₂)).hom
          ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S₂ A₂
              (barResolution k G₂)).inv)
      = ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S₁.subtype A₁)).hom
          ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S₁ A₁
              (barResolution k G₁)).inv)
        ≫ D φ ψ hψ coeff := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine groupHomology.inhomogeneousChains.ext (A := Rep.ind.{_, _, _, u} S₁.subtype A₁) (n := i)
    fun (g : Fin i → G₁) => ?_
  refine ModuleCat.hom_ext ?_
  refine IndV.hom_ext _ _ fun h => ?_
  refine LinearMap.ext fun a => ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, TensorProduct.mk_apply]
  rw [groupHomology.chainsMap_f_single]
  rw [chainsIso_hom_f_single, chainsIso_hom_f_single]
  rw [indChangeOfGroupMap_hom_mk]
  rw [resIso_inv_f, resIso_inv_f]
  -- Close on generators: the two `coinvariantsTensorIndHom` factors and `Df` ( = `D.f i`)
  -- agree, matched up to defeq (`.X i` vs plain types) via `crossIndHom_Df_gen`.
  exact crossIndHom_Df_gen φ ψ hψ coeff i h a g

end CrossGroupChainNaturality

open Classical in
attribute [local implicit_reducible] LinearMap.mk₂ CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution LinearMap.mk₂'ₛₗ Finsupp.singleAddHom HomologicalComplex.comp LinearMap.mk₂' TensorProduct.mk Finsupp.lsingle in
/-- **Chain-level naturality square for Shapiro's iso.**

The chain map `chainsMap (id G) (indMap S.subtype f)` intertwines, at the level
of the inhomogeneous-chains / bar-resolution presentation, the induced-coefficient
corestriction on the source with the map induced by `f` on the restricted bar
resolution `(Res(S) P)_S`.  This is the first constituent naturality of
`groupHomology.indIso` (the outer `inhomogeneousChainsIso` composed with the
`coinvariantsTensorIndNatIso`-based `coinvariantsTensorResProjectiveResolutionIso`).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem indIso_chainNaturality {G : Type u} [Group G] (S : Subgroup G)
    {A B : Rep.{u} k S} (f : A ⟶ B) :
    groupHomology.chainsMap (MonoidHom.id G) (Rep.indMap S.subtype f)
        ≫ ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype B)).hom
          ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S B
              (barResolution k G)).inv)
      = ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype A)).hom
          ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S A
              (barResolution k G)).inv)
        ≫ (((Rep.coinvariantsTensor k S).map f).mapHomologicalComplex (ComplexShape.down ℕ)).app
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (barResolution k G)).complex := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine groupHomology.inhomogeneousChains.ext (A := Rep.ind.{_, _, _, u} S.subtype A) (n := i)
    fun (g : Fin i → G) => ?_
  refine ModuleCat.hom_ext ?_
  refine IndV.hom_ext _ _ fun h => ?_
  refine LinearMap.ext fun a => ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, NatTrans.mapHomologicalComplex_app_f]
  rw [groupHomology.chainsMap_f_single]
  simp only [MonoidHom.coe_id, Function.id_comp, TensorProduct.mk_apply]
  rw [chainsIso_hom_f_single, chainsIso_hom_f_single]
  rw [indMap_hom_mk]
  rw [resIso_inv_f, resIso_inv_f]
  -- Both sides are now `coinvariantsTensorIndHom` applied to `⟦⟦h ⊗ ·⟧ ⊗ single g (single 1 1)⟧`.
  exact indHom_coinvTensorMap_gen S f ((barComplex k G).X i) h a
    (Finsupp.single g (MonoidAlgebra.single (1 : G) (1 : k)))

/-- **Chain-level naturality of `inhomogeneousChainsIso` in the coefficient.**
`chainsMap (id) f` on inhomogeneous chains corresponds, under `inhomogeneousChainsIso`, to
`(· ⊗ f)_S` applied degreewise to the bar complex.  Checked on generators `single g a`
via `chainsIso_hom_f_single'` and `coinvariantsTensor_map_app_mk`.  The `[DecidableEq S]`
binder (rather than `open Classical in`) lets it match the instance the `classical` consumer
synthesises on a subgroup carrier. -/
lemma inhomogeneousChainsIso_naturality_chainsMap_id {S : Type u} [Group S] [DecidableEq S]
    {A B : Rep.{u} k S} (f : A ⟶ B) :
    groupHomology.chainsMap (MonoidHom.id S) f
        ≫ (groupHomology.inhomogeneousChainsIso B).hom
      = (groupHomology.inhomogeneousChainsIso A).hom
        ≫ (((Rep.coinvariantsTensor k S).map f).mapHomologicalComplex
            (ComplexShape.down ℕ)).app (barComplex k S) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine groupHomology.inhomogeneousChains.ext (A := A) (n := i) fun (g : Fin i → S) => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, NatTrans.mapHomologicalComplex_app_f]
  rw [groupHomology.chainsMap_f_single]
  simp only [MonoidHom.coe_id, Function.id_comp]
  rw [chainsIso_hom_f_single', chainsIso_hom_f_single', coinvariantsTensor_map_app_mk]

/-- **Coefficient naturality of `torIso` on the bar resolution.**
`Tor_n(f)` at the trivial representation corresponds, under `torIso · (barResolution k S) n`,
to the homology map of `(· ⊗ f)_S` on the bar complex (`ProjectiveResolution.leftDerived_app_eq`
at `barResolution`). -/
lemma torIso_barResolution_naturality {S : Type u} [Group S] {A B : Rep.{u} k S} (f : A ⟶ B)
    (n : ℕ) :
    ((Rep.Tor k S n).map f).app (Rep.trivial k S k) ≫ (torIso B (barResolution k S) n).hom
      = (torIso A (barResolution k S) n).hom
        ≫ HomologicalComplex.homologyMap
            ((((Rep.coinvariantsTensor k S).map f).mapHomologicalComplex
              (ComplexShape.down ℕ)).app (barComplex k S)) n := by
  have derived : ((Rep.Tor k S n).map f).app (Rep.trivial k S k)
      = (torIso A (barResolution k S) n).hom
        ≫ HomologicalComplex.homologyMap
            ((((Rep.coinvariantsTensor k S).map f).mapHomologicalComplex
              (ComplexShape.down ℕ)).app (barResolution k S).complex) n
          ≫ (torIso B (barResolution k S) n).inv :=
    ProjectiveResolution.leftDerived_app_eq _ (barResolution k S) n
  rw [derived, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

open Classical in
/-- **Naturality of `groupHomologyIso` for a fixed projective resolution.**

For the fixed projective resolution `Res(S)(barResolution)` of the trivial
`S`-representation, the isomorphism `groupHomologyIso _ n P` identifying group
homology with the homology of `(· ⊗ P)_S` is natural in the coefficient `A`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
-- Long proof (~110 lines; rule 7). Necessary? Yes: it walks `groupHomologyIso` through its
-- definition chain (`groupHomologyIsoTor` → `Tor` → `leftDerived` → the projective-resolution
-- comparison) once for each of the two coefficient objects, and each hop needs its own
-- naturality square; the derived-functor API offers no single lemma for the composite.
-- Extraction attempted: the reusable halves are Mathlib's (`NatTrans.leftDerived`,
-- `ProjectiveResolution.isoLeftDerivedObj`), and the module-local halves (`chainsIso_hom_f_single`,
-- `resIso_inv_f`, `inhomogeneousChainsIso_naturality_chainsMap_id`) are already separate lemmas
-- above; what remains is the linear chain of rewrites.
-- Construction wrong? No — `groupHomologyIso` is Mathlib's. Not circular: only the lemmas above
-- are used.
theorem indIso_homologyIsoNaturality {G : Type u} [Group G] (S : Subgroup G)
    {A B : Rep.{u} k S} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k S).map f).mapHomologicalComplex (ComplexShape.down ℕ)).app
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G)).complex) n
        ≫ (groupHomologyIso B n
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G))).inv
      = (groupHomologyIso A n
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G))).inv
        ≫ groupHomology.map (MonoidHom.id S) f n := by
  classical
  set resP := (Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G)
    with hresP
  set α : (Rep.coinvariantsTensor k S).obj A ⟶ (Rep.coinvariantsTensor k S).obj B :=
    (Rep.coinvariantsTensor k S).map f with hα
  -- (1) `(groupHomologyIso C n Q).inv` splits through `torIso`/`groupHomologyIsoTor`.
  have giso : ∀ C : Rep.{u} k S,
      (groupHomologyIso C n resP).inv
        = (torIso C resP n).inv ≫ (groupHomologyIsoTor C n).inv := fun _ => rfl
  -- (2) `(groupHomologyIsoTor C n).inv` unfolds through the inhomogeneous-chains iso.
  have gtor : ∀ C : Rep.{u} k S,
      (groupHomologyIsoTor C n).inv
        = (torIso C (barResolution k S) n).hom
          ≫ (isoOfQuasiIsoAt
              (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).inv :=
    fun _ => rfl
  -- (3) coefficient naturality of `torIso` on any projective resolution `Q`, via
  -- `ProjectiveResolution.leftDerived_app_eq` (naturality of `NatTrans.leftDerived`).
  have derived : ∀ {Z : Rep.{u} k S} (Q : ProjectiveResolution Z),
      ((Rep.Tor k S n).map f).app Z
        = (torIso A Q n).hom
          ≫ HomologicalComplex.homologyMap
              ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app Q.complex) n
            ≫ (torIso B Q n).inv :=
    -- Rewritten through Mathlib's `Rep.Tor_map` / `homologyFunctor_map` rather than elaborating
    -- `leftDerived_app_eq` against this restated type: that unification ran `Tor`/`homologyFunctor`
    -- at default and was what pushed the declaration past the default heartbeat budget.
    fun Q => by
      rw [Rep.Tor_map, ProjectiveResolution.leftDerived_app_eq α Q n,
        HomologicalComplex.homologyFunctor_map]
      rfl
  -- (4) `groupHomology.map (id) f n` is `homologyMap (chainsMap (id) f) n`.
  have gm : groupHomology.map (MonoidHom.id S) f n
      = HomologicalComplex.homologyMap (groupHomology.chainsMap (MonoidHom.id S) f) n := rfl
  -- (5) `(isoOfQuasiIsoAt (ofIso e).hom n).inv = homologyMap e.inv n`.
  have chinv : ∀ C : Rep.{u} k S,
      (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).inv
        = HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso C).inv n := by
    intro C
    have h1 : (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).hom
        = HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso C).hom n := by
      rw [isoOfQuasiIsoAt_hom]; rfl
    rw [← cancel_epi (isoOfQuasiIsoAt
        (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).hom,
      Iso.hom_inv_id, h1, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  -- (6) chain-level naturality of `inhomogeneousChainsIso` against `chainsMap (id) f`.
  -- We prove the `hom`-form (whose source `inhomogeneousChains A` is a plain finsupp,
  -- so the generators are `single g a`) and then transpose to the `inv`-form.
  have chainNat :
      groupHomology.chainsMap (MonoidHom.id S) f
          ≫ (groupHomology.inhomogeneousChainsIso B).hom
        = (groupHomology.inhomogeneousChainsIso A).hom
          ≫ (α.mapHomologicalComplex (ComplexShape.down ℕ)).app (barComplex k S) := by
    exact inhomogeneousChainsIso_naturality_chainsMap_id f
  have chainNatInv :
      (α.mapHomologicalComplex (ComplexShape.down ℕ)).app (barComplex k S)
          ≫ (groupHomology.inhomogeneousChainsIso B).inv
        = (groupHomology.inhomogeneousChainsIso A).inv
          ≫ groupHomology.chainsMap (MonoidHom.id S) f := by
    rw [Iso.comp_inv_eq, Category.assoc, chainNat, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  -- (7) homology-level naturality of the inhomogeneous chains iso.
  have key : HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (barComplex k S)) n
        ≫ (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso B)).hom n).inv
      = (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A)).hom n).inv
        ≫ groupHomology.map (MonoidHom.id S) f n := by
    rw [chinv A, chinv B, gm, ← HomologicalComplex.homologyMap_comp, chainNatInv]
    exact HomologicalComplex.homologyMap_comp _ _ _
  -- (8) `torIso` inverse-form naturality on `resP` and hom-form on `barResolution`.
  have e1 : HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app resP.complex) n
        ≫ (torIso B resP n).inv
      = (torIso A resP n).inv ≫ ((Rep.Tor k S n).map f).app _ := by
    rw [derived resP, Iso.inv_hom_id_assoc]
  have e2 : ((Rep.Tor k S n).map f).app (Rep.trivial k S k)
        ≫ (torIso B (barResolution k S) n).hom
      = (torIso A (barResolution k S) n).hom
        ≫ HomologicalComplex.homologyMap
            ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (barComplex k S)) n := by
    exact torIso_barResolution_naturality f n
  -- (9) the trivial-coefficient / `groupHomologyIsoTor` naturality square `star`.
  have appeq : ((Rep.Tor k S n).map f).app
        ((Rep.resFunctor.{u} S.subtype).obj (Rep.trivial k G k))
      = ((Rep.Tor k S n).map f).app (Rep.trivial k S k) := rfl
  have star : ((Rep.Tor k S n).map f).app (Rep.trivial k S k)
        ≫ (groupHomologyIsoTor B n).inv
      = (groupHomologyIsoTor A n).inv ≫ groupHomology.map (MonoidHom.id S) f n := by
    rw [gtor A, gtor B]
    -- erw kept (C): the composite's intermediate objects match the lemma only up to defeq
    erw [reassoc_of% e2, Category.assoc, key, Category.assoc]
  -- assembly
  rw [giso A, giso B]
  -- erw kept (C): the composite's intermediate objects match the lemma only up to defeq
  erw [reassoc_of% e1]; rw [appeq]; erw [star, Category.assoc]

-- The change-of-group derived-functor/chain-level assembly is heartbeat-heavy.
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- **The named change-of-group normal-form witness `Φ_w`.**

The explicit mediating chain map produced by `groupHomologyIso_changeOfGroup_naturality`,
exposed as a `def` (rather than only existentially) so that downstream identifications
can compare a concrete route (e.g. `coinflationRelabelNormalFormChainMap`) with it at
the `homologyMap` level.  It is the composite of (a) the `coinvariantsTensor`-image of
the comparison lift `P₁.complex ⟶ (barResolution k G₁).complex`, (b) the inhomogeneous
chains iso, (c) the change-of-group `chainsMap φ coeff`, (d) the inverse chains iso, and
(e) the `coinvariantsTensor`-image of the comparison lift
`(barResolution k G₂).complex ⟶ P₂.complex`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def changeOfGroupNormalFormWitness
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] [DecidableEq G₁] [DecidableEq G₂]
    (φ : G₁ →* G₂) {A₁ : Rep.{u} k G₁} {A₂ : Rep.{u} k G₂}
    (coeff : A₁ ⟶ Rep.res φ A₂)
    (P₁ : ProjectiveResolution (Rep.trivial k G₁ k))
    (P₂ : ProjectiveResolution (Rep.trivial k G₂ k)) :
    P₁.complex.coinvariantsTensorObj A₁ ⟶ P₂.complex.coinvariantsTensorObj A₂ :=
  (((Rep.coinvariantsTensor k G₁).obj A₁).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift (𝟙 (Rep.trivial k G₁ k)) P₁ (barResolution k G₁))
    ≫ (groupHomology.inhomogeneousChainsIso A₁).inv
    ≫ groupHomology.chainsMap φ coeff
    ≫ (groupHomology.inhomogeneousChainsIso A₂).hom
    ≫ (((Rep.coinvariantsTensor k G₂).obj A₂).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift (𝟙 (Rep.trivial k G₂ k)) (barResolution k G₂) P₂)

-- The change-of-group derived-functor/chain-level assembly is heartbeat-heavy.
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor groupHomologyIso Rep.barResolution CategoryTheory.ConcreteCategory.hom HomotopyEquiv.ofIso Rep.Tor groupHomologyIsoTor in
open Classical in
/-- **Non-existential change-of-group naturality of `groupHomologyIso` for the named
witness `changeOfGroupNormalFormWitness`.** -/
-- blueprint.tex foundations:shapiro (Prop 1.13) -/
-- Long proof (~65 lines; rule 7). Necessary? Yes: the witness is a four-factor composite
-- (comparison lift, `barMapφ`, `res φ` of the second comparison lift, coinvariants tensor), and
-- the naturality square must be checked factor by factor against `groupHomology.map`. Lemma to
-- extract? The per-factor facts are the `set`-bound abbreviations' own lemmas proved above
-- (`indIso_homologyIsoNaturality`, `barMapψ_chainNaturality`); the assembly is what this lemma
-- *is*. No construction problem; not circular (it consumes only earlier results).
theorem changeOfGroupNormalFormWitness_naturality
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] [DecidableEq G₁] [DecidableEq G₂]
    (φ : G₁ →* G₂) {A₁ : Rep.{u} k G₁} {A₂ : Rep.{u} k G₂}
    (coeff : A₁ ⟶ Rep.res φ A₂) (n : ℕ)
    (P₁ : ProjectiveResolution (Rep.trivial k G₁ k))
    (P₂ : ProjectiveResolution (Rep.trivial k G₂ k)) :
      HomologicalComplex.homologyMap (changeOfGroupNormalFormWitness φ coeff P₁ P₂) n
          ≫ (groupHomologyIso A₂ n P₂).inv
        = (groupHomologyIso A₁ n P₁).inv
          ≫ groupHomology.map φ coeff n := by
  classical
  rw [changeOfGroupNormalFormWitness]
  set F₁ : Rep.{u} k G₁ ⥤ ModuleCat k := (Rep.coinvariantsTensor k G₁).obj A₁ with hF₁
  set F₂ : Rep.{u} k G₂ ⥤ ModuleCat k := (Rep.coinvariantsTensor k G₂).obj A₂ with hF₂
  set cmp₁ : P₁.complex ⟶ (barResolution k G₁).complex :=
    ProjectiveResolution.lift (𝟙 (Rep.trivial k G₁ k)) P₁ (barResolution k G₁) with hcmp₁
  set cmp₂ : (barResolution k G₂).complex ⟶ P₂.complex :=
    ProjectiveResolution.lift (𝟙 (Rep.trivial k G₂ k)) (barResolution k G₂) P₂ with hcmp₂
  set c₁ := (F₁.mapHomologicalComplex (ComplexShape.down ℕ)).map cmp₁ with hc₁
  set c₂ := (F₂.mapHomologicalComplex (ComplexShape.down ℕ)).map cmp₂ with hc₂
  -- (1) `(groupHomologyIso C n P).inv` splits through `torIso`/`groupHomologyIsoTor`.
  have giso₁ : (groupHomologyIso A₁ n P₁).inv
      = (torIso A₁ P₁ n).inv ≫ (groupHomologyIsoTor A₁ n).inv := rfl
  have giso₂ : (groupHomologyIso A₂ n P₂).inv
      = (torIso A₂ P₂ n).inv ≫ (groupHomologyIsoTor A₂ n).inv := rfl
  have gtor₁ : (groupHomologyIsoTor A₁ n).inv
      = (torIso A₁ (barResolution k G₁) n).hom
        ≫ (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₁)).hom n).inv := rfl
  have gtor₂ : (groupHomologyIsoTor A₂ n).inv
      = (torIso A₂ (barResolution k G₂) n).hom
        ≫ (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₂)).hom n).inv := rfl
  -- (2) `homologyMap` of the chains iso in either direction.
  have hj₂ : HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A₂).hom n
      = (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₂)).hom n).hom := by
    rw [isoOfQuasiIsoAt_hom]; rfl
  have hi₁ : HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A₁).inv n
      = (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₁)).hom n).inv := by
    have h1 : (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₁)).hom n).hom
        = HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A₁).hom n := by
      rw [isoOfQuasiIsoAt_hom]; rfl
    rw [← cancel_epi (isoOfQuasiIsoAt
        (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A₁)).hom n).hom,
      Iso.hom_inv_id, h1, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  -- (3) the two comparison-lift factors via `Functor.leftDerived_map_eq`.
  have key₁ := Functor.leftDerived_map_eq F₁ n (𝟙 (Rep.trivial k G₁ k)) cmp₁
    (ProjectiveResolution.lift_commutes (𝟙 (Rep.trivial k G₁ k)) P₁ (barResolution k G₁))
  rw [CategoryTheory.Functor.map_id] at key₁
  have key₂ := Functor.leftDerived_map_eq F₂ n (𝟙 (Rep.trivial k G₂ k)) cmp₂
    (ProjectiveResolution.lift_commutes (𝟙 (Rep.trivial k G₂ k)) (barResolution k G₂) P₂)
  rw [CategoryTheory.Functor.map_id] at key₂
  have hc₁map : HomologicalComplex.homologyMap c₁ n
      = (torIso A₁ P₁ n).inv ≫ (torIso A₁ (barResolution k G₁) n).hom := by
    rw [← cancel_epi (torIso A₁ P₁ n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (torIso A₁ (barResolution k G₁) n).inv, Category.assoc, Iso.hom_inv_id]
    exact key₁.symm
  have hc₂map : HomologicalComplex.homologyMap c₂ n
      = (torIso A₂ (barResolution k G₂) n).inv ≫ (torIso A₂ P₂ n).hom := by
    rw [← cancel_epi (torIso A₂ (barResolution k G₂) n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (torIso A₂ P₂ n).inv, Category.assoc, Iso.hom_inv_id]
    exact key₂.symm
  -- (4) `groupHomology.map` is `homologyMap (chainsMap …)`.
  have hM : HomologicalComplex.homologyMap (groupHomology.chainsMap φ coeff) n
      = groupHomology.map φ coeff n := rfl
  -- assembly
  simp only [HomologicalComplex.homologyMap_comp]
  rw [hc₁map, hc₂map, hj₂, hi₁, hM, giso₁, giso₂, gtor₁, gtor₂]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, Category.comp_id]

open Classical in
/-- **General change-of-group naturality of `groupHomologyIso`.**

This is the group-change analogue of `indIso_homologyIsoNaturality`.  For a group
homomorphism `φ : G₁ →* G₂`, coefficient representations `A₁ : Rep k G₁`,
`A₂ : Rep k G₂`, a compatible-pair coefficient morphism `coeff : A₁ ⟶ Res(φ) A₂`
(so that `groupHomology.map φ coeff n` is defined), and *arbitrary* projective
resolutions `P₁`, `P₂` of the trivial representations over `G₁`, `G₂`, there
exists a morphism `Φ` of the two `coinvariantsTensorObj` complexes with

    homologyMap Φ n ≫ (groupHomologyIso A₂ n P₂).inv
      = (groupHomologyIso A₁ n P₁).inv ≫ groupHomology.map φ coeff n.

The witness `Φ` is the composite of (a) the `coinvariantsTensor`-image of the
comparison lift `P₁.complex ⟶ (barResolution k G₁).complex`, (b) the
inhomogeneous-chains iso, (c) the change-of-group `chainsMap φ coeff`, (d) the
inverse chains iso, and (e) the `coinvariantsTensor`-image of the comparison lift
`(barResolution k G₂).complex ⟶ P₂.complex`.  No `Rep.ind` appears, so the lemma
is non-circular with respect to `indIso_coinflation_corLayer_compat`.  The proof
mirrors `indIso_homologyIsoNaturality`: it splits each `groupHomologyIso` inverse
through `torIso`/`groupHomologyIsoTor`, identifies the two comparison-lift factors
via `Functor.leftDerived_map_eq`, and identifies the chains-iso factors via
`isoOfQuasiIsoAt`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem groupHomologyIso_changeOfGroup_naturality
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] [DecidableEq G₁] [DecidableEq G₂]
    (φ : G₁ →* G₂) {A₁ : Rep.{u} k G₁} {A₂ : Rep.{u} k G₂}
    (coeff : A₁ ⟶ Rep.res φ A₂) (n : ℕ)
    (P₁ : ProjectiveResolution (Rep.trivial k G₁ k))
    (P₂ : ProjectiveResolution (Rep.trivial k G₂ k)) :
    ∃ Φ : P₁.complex.coinvariantsTensorObj A₁ ⟶ P₂.complex.coinvariantsTensorObj A₂,
      HomologicalComplex.homologyMap Φ n
          ≫ (groupHomologyIso A₂ n P₂).inv
        = (groupHomologyIso A₁ n P₁).inv
          ≫ groupHomology.map φ coeff n :=
  ⟨changeOfGroupNormalFormWitness φ coeff P₁ P₂,
    changeOfGroupNormalFormWitness_naturality φ coeff n P₁ P₂⟩

open Classical in
/-- **Coefficient naturality of Mathlib's group-homology Shapiro isomorphism
`groupHomology.indIso`.**

For a subgroup `S ≤ G`, an `S`-representation morphism `f : A ⟶ B`, and a degree
`n`, the induced-coefficient corestriction commutes with Shapiro's iso:

    groupHomology.map (MonoidHom.id G) (Rep.indMap S.subtype f) n
        ≫ (groupHomology.indIso S B n).hom
      = (groupHomology.indIso S A n).hom
        ≫ groupHomology.map (MonoidHom.id S) f n.

This is the naturality square of `groupHomology.indIso` in its coefficient; it is
not provided by Mathlib (`indIso` is defined objectwise) but follows from the
naturality of the constituent isomorphisms `inhomogeneousChainsIso`,
`coinvariantsTensorIndNatIso` and `groupHomologyIso`, isolated here as
`indIso_chainNaturality` and `indIso_homologyIsoNaturality`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem _root_.groupHomology.indIso_naturality {G : Type u} [Group G] (S : Subgroup G)
    {A B : Rep.{u} k S} (f : A ⟶ B) (n : ℕ) :
    groupHomology.map (MonoidHom.id G) (Rep.indMap S.subtype f) n
        ≫ (groupHomology.indIso S B n).hom
      = (groupHomology.indIso S A n).hom
        ≫ groupHomology.map (MonoidHom.id S) f n := by
  classical
  -- Unfold `(indIso _ n).hom` into
  -- `homologyMap (chainsIso.hom ≫ coinvIso.inv) ≫ groupHomologyIso.inv`.
  have hom_eq : ∀ (C : Rep.{u} k S),
      (groupHomology.indIso S C n).hom
        = HomologicalComplex.homologyMap
              ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
                ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                    (barResolution k G)).inv) n
            ≫ (groupHomologyIso C n
                ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G))).inv :=
    fun C => rfl
  -- `groupHomology.map (id) φ n` is `homologyMap (chainsMap (id) φ) n` by definition.
  have map_eq : ∀ {X Y : Rep.{u} k G} (φ : X ⟶ Y),
      groupHomology.map (MonoidHom.id G) φ n
        = HomologicalComplex.homologyMap (groupHomology.chainsMap (MonoidHom.id G) φ) n :=
    fun φ => rfl
  rw [hom_eq A, hom_eq B]
  rw [map_eq (Rep.indMap S.subtype f)]
  -- erw kept (C): the composite's intermediate objects match the lemma only up to defeq
  erw [← HomologicalComplex.homologyMap_comp_assoc]
  rw [indIso_chainNaturality S f, HomologicalComplex.homologyMap_comp_assoc,
    indIso_homologyIsoNaturality S f n]
  exact (Category.assoc _ _ _).symm

variable (A : Rep k G) (K : Subgroup G) (n : ℕ)

open Classical in
/-- **Unfolded description of `(homologyCoindIso A K n).hom`.**

`homologyCoindIso` is `(functor).mapIso (indCoindIso).symm ≪≫ indIso`; this states
its `.hom` in the two-factor `groupHomology.map`/`indIso` normal form used by the
gluing task `-1-3`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem homologyCoindIso_hom :
    (homologyCoindIso A K n).hom
      = groupHomology.map (MonoidHom.id G)
          (Rep.indCoindIso (Rep.res K.subtype A)).inv n
        ≫ (groupHomology.indIso K (Rep.res K.subtype A) n).hom := by
  rfl

open Classical in
/-- **Coefficient naturality of `homologyCoindIso` in the `G`-representation.**

For a morphism `f : A ⟶ B` of `G`-representations, the homology Shapiro iso
intertwines the coinduced-coefficient corestriction on the source `Hₙ(G, ·)` with
the restricted-coefficient corestriction on the target `Hₙ(K, ·)`:

    groupHomology.map (MonoidHom.id G)
        (Rep.coindMap K.subtype ((Rep.resFunctor K.subtype).map f)) n
        ≫ (homologyCoindIso B K n).hom
      = (homologyCoindIso A K n).hom
        ≫ groupHomology.map (MonoidHom.id K) ((Rep.resFunctor K.subtype).map f) n.

Proof: unfold both sides via `homologyCoindIso_hom`, push the coinduced
corestriction through `(indCoindIso).inv` using the naturality of Mathlib's
`indCoindNatIso`, then apply `groupHomology.indIso_naturality`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem homologyCoindIso_naturality {B : Rep k G} (f : A ⟶ B) :
    groupHomology.map (MonoidHom.id G)
          (Rep.coindMap K.subtype ((Rep.resFunctor K.subtype).map f)) n
        ≫ (homologyCoindIso B K n).hom
      = (homologyCoindIso A K n).hom
        ≫ groupHomology.map (MonoidHom.id K) ((Rep.resFunctor K.subtype).map f) n := by
  -- naturality square of Mathlib's `indCoindNatIso` on `Res f`, read on `.inv`
  have hindcoind :
      Rep.coindMap K.subtype ((Rep.resFunctor K.subtype).map f)
          ≫ (Rep.indCoindIso (Rep.res K.subtype B)).inv
        = (Rep.indCoindIso (Rep.res K.subtype A)).inv
          ≫ Rep.indMap K.subtype ((Rep.resFunctor K.subtype).map f) := by
    have := (Rep.indCoindNatIso k K).inv.naturality
      ((Rep.resFunctor K.subtype).map f)
    simpa [Rep.indCoindNatIso, Rep.indFunctor, Rep.coindFunctor] using this
  rw [homologyCoindIso_hom, homologyCoindIso_hom, ← Category.assoc,
    ← groupHomology.map_id_comp, hindcoind, groupHomology.map_id_comp,
    Category.assoc, groupHomology.indIso_naturality, ← Category.assoc]

section CrossGroupBarChainMap

open Finsupp TensorProduct

variable {S₁ S₂ : Type u} [Group S₁] [Group S₂] (ψ : S₁ →* S₂)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

/-- **Equivariance of `freeMapφ ψ i`.**  The free-level map `freeMapφ ψ i` intertwines the
left-regular `S₁`-action with the `ψ`-transported left-regular `S₂`-action on the bar
free module: `freeMapφ ψ i ∘ ρ_{S₁}(s) = ρ_{S₂}(ψ s) ∘ freeMapφ ψ i`.  Point content of
the `barMapψ` degreewise `Rep`-morphism.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma freeMapφ_equivariance (i : ℕ) (s : S₁) :
    freeMapφ (k := k) ψ i ∘ₗ (Representation.free k S₁ (Fin i → S₁)) s
      = (Representation.free k S₂ (Fin i → S₂)) (ψ s) ∘ₗ freeMapφ (k := k) ψ i := by
  refine LinearMap.ext fun z => ?_
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.comp_apply] at hp hq ⊢
    rw [hp, hq]
  | single x c =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [single_add, map_add, LinearMap.comp_apply] at hp hq ⊢
      rw [hp, hq]
    | single g r =>
      simp only [LinearMap.comp_apply, Representation.free_single_single,
        freeMapφ_single_single, map_mul]

/-- **Degreewise `Rep`-morphism underlying `barMapψ`.**
The `k`-linear map `freeMapφ ψ i`, packaged as a morphism of `S₁`-representations
`free k S₁ (Fin i → S₁) ⟶ res ψ (free k S₂ (Fin i → S₂))`, using `freeMapφ_comm`. -/
noncomputable def barFreeMapψ (i : ℕ) :
    Rep.free k S₁ (Fin i → S₁) ⟶ Rep.res ψ (Rep.free k S₂ (Fin i → S₂)) :=
  Rep.ofHom ⟨freeMapφ (k := k) ψ i, fun s => freeMapφ_equivariance ψ i s⟩

-- Transparent wrapper (`Rep.ofHom` of the known linear map `freeMapφ`).
attribute [implicit_reducible] barFreeMapψ

@[simp] lemma barFreeMapψ_hom_single (i : ℕ) (x : Fin i → S₁) (g : S₁) (r : k) :
    (barFreeMapψ ψ i).hom (single x (MonoidAlgebra.single g r))
      = single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r) := by
  simp only [barFreeMapψ, Rep.hom_ofHom]
  exact freeMapφ_single_single ψ i x g r

/-- **`freeMapφ ψ` intertwines the bar differentials.**
On a generator `single x (single g r)`, pushing through the `S₁`-bar differential and then
`freeMapφ ψ j` equals pushing through `freeMapφ ψ (j+1)` and then the `S₂`-bar differential:
`φ` is a monoid hom commuting with the `Fin.contractNth` multiplication (`Fin.comp_contractNth`).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma freeMapφ_comm_barD (j : ℕ) (x : Fin (j + 1) → S₁) (g : S₁) (r : k) :
    freeMapφ (k := k) ψ j ((barComplex.d k S₁ j).hom (single x (MonoidAlgebra.single g r)))
      = (barComplex.d k S₂ j).hom
          (freeMapφ (k := k) ψ (j + 1) (single x (MonoidAlgebra.single g r))) :=
  freeMapφ_comm_single (k := k) ψ j x g r

/-- **The cross-group bar-resolution chain map `barMapψ`.**
The `S`-level analogue of `freeMapφ`: a genuine chain map from the bar resolution of `S₁`
to the `ψ`-restriction of the bar resolution of `S₂`, degreewise `freeMapφ ψ i`.  The
differential-compatibility is `freeMapφ_comm_barD`, closed on free-module generators.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def barMapψ :
    barComplex k S₁ ⟶
      ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj (barComplex k S₂) where
  f i := barFreeMapψ ψ i
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      rw [hp, hq]
    | single x c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [single_add, map_add] at hp hq ⊢
        rw [hp, hq]
      | single g r =>
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
          Representation.IntertwiningMap.toLinearMap_apply, LinearMap.comp_apply,
          Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d,
          resMap_hom_toLinearMap, Rep.hom_ofHom, barFreeMapψ,
          ]
        exact (freeMapφ_comm_barD ψ j x g r).symm

-- Transparent wrapper: the `HomologicalComplex.Hom` literal with components `barFreeMapψ ψ i`
-- (tagged like `barMapφ` and `barFreeMapψ`).
attribute [implicit_reducible] barMapψ

/-- **Generator formula for `barMapψ` on `single x (single g r)`** (twin of `barMapφ_f_single`,
stated at the `(barComplex k S₁).X i` spelling consumers see). -/
@[simp] lemma barMapψ_f_single (i : ℕ) (x : Fin i → S₁) (g : S₁) (r : k) :
    ((barMapψ ψ).f i).hom (single x (MonoidAlgebra.single g r))
      = single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r) :=
  freeMapφ_single_single ψ i x g r

/-- **Underlying `k`-linear map of the coinvariants cross-group bar chain map.**
The `Coinvariants.lift` (along the `ψ`-compatible datum) of
`Coinvariants.mk ∘ (coeff.hom ⊗ freeMapφ ψ i)`.  This is `barCoinvψ` degreewise: the
coinvariants-tensor image of the pair `(coeff, barMapψ)`.  Well-definedness (`S₁`-invariance)
uses the `S₁`-equivariance of `coeff` and `freeMapφ_comm`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def barCoinvψUnderlying (i : ℕ) :
    (A₁.ρ.tprod (Rep.free k S₁ (Fin i → S₁)).ρ).Coinvariants →ₗ[k]
      (A₂.ρ.tprod (Rep.free k S₂ (Fin i → S₂)).ρ).Coinvariants :=
  Coinvariants.lift _
    (Coinvariants.mk _ ∘ₗ
      TensorProduct.map coeff.hom.toLinearMap (freeMapφ (k := k) ψ i))
    (fun s => by
      refine TensorProduct.ext' fun a x => ?_
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [tmul_add, map_add, map_add, hp, hq]
      | single x c =>
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          rw [single_add, tmul_add, map_add, map_add, hp, hq]
        | single g r =>
          simp only [LinearMap.coe_comp, Function.comp_apply, tprod_apply,
            TensorProduct.map_tmul,
            Representation.IntertwiningMap.coe_toLinearMap, Representation.free_single_single,
            freeMapφ_single_single, map_mul]
          rw [hom_comm_apply coeff s a, Rep.coe_res_obj_ρ']
          rw [show (A₂.ρ (ψ s) (coeff.hom a)) ⊗ₜ[k]
                  single (ψ ∘ x) (MonoidAlgebra.single (ψ s * ψ g) r)
              = (A₂.ρ.tprod (Rep.free k S₂ (Fin i → S₂)).ρ) (ψ s)
                  (coeff.hom a ⊗ₜ[k] single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r)) from by
                simp [tprod_apply]]
          exact Coinvariants.mk_self_apply _ (ψ s) _)

@[simp] lemma barCoinvψUnderlying_mk (i : ℕ) (x : Fin i → S₁) (g : S₁) (r : k) (a : A₁) :
    barCoinvψUnderlying ψ coeff i
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r)) := by
  rw [barCoinvψUnderlying, Coinvariants.lift_mk, LinearMap.comp_apply, TensorProduct.map_tmul,
    Representation.IntertwiningMap.coe_toLinearMap, freeMapφ_single_single]

/-- **Generator formula for the differential of the plain bar `coinvariantsTensorObj`
complex.**  The differential of `(barResolution k S)_S ⊗ A` at `(i+1) ⟶ i` acts on a
coinvariants generator `⟦a ⊗ₜ b⟧` by applying the bar differential to the free-module factor. -/
lemma coinvBarD_mk {G : Type u} [Group G] {A : Rep.{u} k G} (i : ℕ)
    (a : A) (b : (barComplex k G).X (i + 1)) :
    ModuleCat.Hom.hom
        (((barComplex k G).coinvariantsTensorObj A).d (i + 1) i)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (a ⊗ₜ[k] (barComplex.d k G i).hom b) := by
  rw [← barComplex.d_def]
  exact coinvTensorObj_map_mk (k := k) (S := G) (A := A) ((barComplex k G).d (i + 1) i) a b

/-- **`coinvBarD_mk` at the `tprod` spelling** of the coinvariants index, i.e. on the generator
`Coinvariants.mk (A.ρ.tprod (free k G (Fin (i+1) → G)).ρ) (a ⊗ₜ b)` that the `Coinvariants.lift`
descents (`barCoinvψUnderlying`, `DfUnderlying`) produce.  The `tprod`/`tensorObj` crossing
happens once, in this statement's typing. -/
lemma coinvBarD_mk_tprod {G : Type u} [Group G] {A : Rep.{u} k G} (i : ℕ)
    (a : A) (b : Rep.free k G (Fin (i + 1) → G)) :
    ModuleCat.Hom.hom
        (((barComplex k G).coinvariantsTensorObj A).d (i + 1) i)
        (Coinvariants.mk (A.ρ.tprod (Rep.free k G (Fin (i + 1) → G)).ρ) (a ⊗ₜ[k] b))
      = Coinvariants.mk (A.ρ.tprod (Rep.free k G (Fin i → G)).ρ)
          (a ⊗ₜ[k] (barComplex.d k G i).hom b) :=
  coinvBarD_mk i a b

/-- **`barCoinvψUnderlying_mk` on a generator spelled through the bar complex's
`coinvariantsTensorObj`** (the spelling `coinvBarD_mk` produces): the coinvariants index is
`(A₁ ⊗ (barComplex k S₁).X i).ρ` rather than `A₁.ρ.tprod (free k S₁ (Fin i → S₁)).ρ`.  The
`tensorObj`/`tprod` crossing happens once, in this statement's typing. -/
lemma barCoinvψUnderlying_mk_tensorObj (i : ℕ) (x : Fin i → S₁) (g : S₁) (r : k) (a : A₁) :
    barCoinvψUnderlying ψ coeff i
        (Coinvariants.mk _ (a ⊗ₜ[k] (single x (MonoidAlgebra.single g r) :
            Rep.free k S₁ (Fin i → S₁))) : ((barComplex k S₁).coinvariantsTensorObj A₁).X i)
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r)) :=
  barCoinvψUnderlying_mk ψ coeff i x g r a

/-- **Single-generator differential-compatibility for `barCoinvψ`.** -/
lemma barCoinvψ_comm_single (j : ℕ) (a : A₁) (x : Fin (j + 1) → S₁) (g : S₁) (r : k) :
    ModuleCat.Hom.hom
        (((barComplex k S₂).coinvariantsTensorObj A₂).d (j + 1) j)
        (barCoinvψUnderlying ψ coeff (j + 1)
          (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r))))
      = barCoinvψUnderlying ψ coeff j
        (ModuleCat.Hom.hom
          (((barComplex k S₁).coinvariantsTensorObj A₁).d (j + 1) j)
          (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))) := by
  rw [barCoinvψUnderlying_mk, coinvBarD_mk_tprod]
  rw [coinvBarD_mk (G := S₁) (A := A₁), barD_single, barD_single]
  simp only [tmul_add, tmul_sum, map_add, map_sum]
  congr 1
  · rw [barCoinvψUnderlying_mk_tensorObj]
    rw [map_mul]
    congr 2
  · refine Finset.sum_congr rfl fun jj _ => ?_
    rw [barCoinvψUnderlying_mk_tensorObj]
    rw [Fin.comp_contractNth (· * ·) (· * ·) (f := ⇑ψ) ψ.map_mul]

/-- **The coinvariants-tensor image of `(coeff, barMapψ)`.**
The middle factor of the change-of-group normal-form witness at the bar resolutions of the
subgroups `S₁, S₂`: a chain map of the `coinvariantsTensorObj` complexes, degreewise
`barCoinvψUnderlying`.  This is the `coinvariantsTensor` bifunctor image of the pair
`(coeff, barMapψ)`; cf. `barCoinvψ_f_mk`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def barCoinvψ :
    (barComplex k S₁).coinvariantsTensorObj A₁ ⟶ (barComplex k S₂).coinvariantsTensorObj A₂ where
  f i := ModuleCat.ofHom (barCoinvψUnderlying ψ coeff i)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    induction z using Representation.Coinvariants.induction_on with
    | h t =>
      induction t using TensorProduct.inductionOn with
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b =>
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
        induction b using Finsupp.induction_linear with
        | zero => simp only [tmul_zero, map_zero]
        | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
        | single x c =>
          induction c using MonoidAlgebra.induction_linear with
          | zero => simp only [Finsupp.single_zero, tmul_zero, map_zero]
          | add p q hp hq => simp only [single_add, tmul_add, map_add, hp, hq]
          | single g r => exact barCoinvψ_comm_single ψ coeff j a x g r

-- Transparent wrapper (`HomologicalComplex.Hom` literal whose components are
-- `ModuleCat.ofHom (barCoinvψUnderlying …)`).
attribute [implicit_reducible] barCoinvψ

/-- **Generator formula for `barCoinvψ`.** -/
lemma barCoinvψ_f_mk (i : ℕ) (x : Fin i → S₁) (g : S₁) (r : k) (a : A₁) :
    ModuleCat.Hom.hom ((barCoinvψ ψ coeff).f i)
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] single (ψ ∘ x) (MonoidAlgebra.single (ψ g) r)) := by
  simp only [barCoinvψ]
  exact barCoinvψUnderlying_mk ψ coeff i x g r a

/-- **`barCoinvψ` on an `inhomogeneousChainsIso` generator.**  `barCoinvψ_f_mk` applied to the
generator `chainsIso_hom_f_single'` produces, stated with the coinvariants element spelled as that
lemma elaborates it (index and carrier unified from the iso's codomain, not from `barCoinvψ`'s
domain), so consumers rewrite it by plain `rw`.  The carrier crossing happens once, here. -/
lemma barCoinvψ_f_chainsIso_single [DecidableEq S₁] (i : ℕ) (g : Fin i → S₁) (a : A₁) :
    ModuleCat.Hom.hom ((barCoinvψ ψ coeff).f i)
        (ModuleCat.Hom.hom ((groupHomology.inhomogeneousChainsIso A₁).hom.f i) (Finsupp.single g a))
      = Coinvariants.mk _
          (coeff.hom a ⊗ₜ[k] Finsupp.single (ψ ∘ g) (MonoidAlgebra.single (1 : S₂) (1 : k))) := by
  rw [chainsIso_hom_f_single']
  exact (barCoinvψ_f_mk ψ coeff i g 1 1 a).trans (by rw [map_one])

-- Coinvariants.lift / bar-differential generator computation is heartbeat-heavy.
/-- **STEP B: chain-level normal-form identity for the middle factor of `Φ_w`.**

Over the subgroups `S₁, S₂` as ambient groups, the middle factor
`chainsIso.inv ≫ chainsMap ψ coeff ≫ chainsIso.hom` of the change-of-group normal-form
witness equals the `coinvariantsTensor`-image `barCoinvψ` of the `Rep` chain map `barMapψ`.
This is a genuine CHAIN-LEVEL identity (no homology isos), proved on generators exactly like
`indIso_chainNaturality`: `chainsMap ψ coeff` sends `single g a ↦ single (ψ ∘ g) (coeff.hom a)`,
and the two `inhomogeneousChainsIso` bridges match the `Coinvariants.lift` descent `barCoinvψ`.

Stated with explicit `[DecidableEq S₁] [DecidableEq S₂]` binders (rather than under
`open Classical in`) so the two `groupHomology.inhomogeneousChainsIso` factors resolve their
`[DecidableEq G]` instance from the shared binder.  This lets downstream users
(`changeOfGroupNormalFormWitness_eq_coinvChangeMap`) `rw [barMapψ_chainNaturality]` with
syntactically matching instances instead of the defeq-only `Classical.propDecidable` bridge.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem barMapψ_chainNaturality [DecidableEq S₁] [DecidableEq S₂] :
    (groupHomology.inhomogeneousChainsIso A₁).inv ≫ groupHomology.chainsMap ψ coeff
        ≫ (groupHomology.inhomogeneousChainsIso A₂).hom
      = barCoinvψ ψ coeff := by
  classical
  rw [Iso.inv_comp_eq]
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine groupHomology.inhomogeneousChains.ext (A := A₁) (n := i) fun g => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]
  rw [barCoinvψ_f_chainsIso_single, groupHomology.chainsMap_f_single, chainsIso_hom_f_single']

end CrossGroupBarChainMap

section CoinvChangeMap

open Finsupp TensorProduct

variable {S₁ S₂ : Type u} [Group S₁] [Group S₂] (ψ : S₁ →* S₂)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

/-- **Generic change-of-group coinvariants-tensor map on a single `Rep` morphism.**

For an `S₁`-representation `X`, an `S₂`-representation `Y`, and a morphism
`η : X ⟶ Rep.res ψ Y`, this is the `Coinvariants.lift` (along the `ψ`-compatible datum)
of `Coinvariants.mk ∘ (coeff.hom ⊗ η.hom)`.  On a generator `⟦a ⊗ₜ b⟧` it returns
`⟦coeff.hom a ⊗ₜ η.hom b⟧`.  Well-definedness (`S₁`-invariance) uses the `S₁`-equivariance
of `coeff` and of `η` into `res ψ`.  This is the common building block of `DfUnderlying`
and `barCoinvψUnderlying`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def coinvChangeHom {X : Rep.{u} k S₁} {Y : Rep.{u} k S₂}
    (η : X ⟶ Rep.res ψ Y) :
    (A₁.ρ.tprod X.ρ).Coinvariants →ₗ[k] (A₂.ρ.tprod Y.ρ).Coinvariants :=
  Coinvariants.lift _
    (Coinvariants.mk _ ∘ₗ
      TensorProduct.map coeff.hom.toLinearMap η.hom.toLinearMap)
    (fun s => by
      refine TensorProduct.ext' fun a b => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, tprod_apply,
        TensorProduct.map_tmul, Representation.IntertwiningMap.coe_toLinearMap]
      rw [hom_comm_apply coeff s a, hom_comm_apply η s b, Rep.coe_res_obj_ρ',
        Rep.coe_res_obj_ρ']
      rw [show (A₂.ρ (ψ s) (coeff.hom a)) ⊗ₜ[k] (Y.ρ (ψ s) (η.hom b))
            = (A₂.ρ.tprod Y.ρ) (ψ s) (coeff.hom a ⊗ₜ[k] η.hom b) from by
          simp [tprod_apply]]
      exact Coinvariants.mk_self_apply _ (ψ s) _)

@[simp] lemma coinvChangeHom_mk {X : Rep.{u} k S₁} {Y : Rep.{u} k S₂}
    (η : X ⟶ Rep.res ψ Y) (a : A₁) (b : X) :
    coinvChangeHom ψ coeff η (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] η.hom b) := by
  simp only [coinvChangeHom, Coinvariants.lift_mk, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, Representation.IntertwiningMap.coe_toLinearMap]

/-- **Generator formula for `coinvChangeHom` at Mathlib's `coinvariantsTensorMk` spelling.**
This is the one place the `Rep` tensor diamond is crossed for `coinvChangeHom`: its type is
indexed through `A.ρ.tprod X.ρ`, `coinvariantsTensorMk`'s codomain through the functor object
`((coinvariantsTensor k S).obj A).obj X`; consumers then rewrite by plain `rw`. -/
lemma coinvChangeHom_coinvariantsTensorMk {X : Rep.{u} k S₁} {Y : Rep.{u} k S₂}
    (η : X ⟶ Rep.res ψ Y) (a : A₁) (b : X) :
    coinvChangeHom ψ coeff η (coinvariantsTensorMk A₁ X a b)
      = coinvariantsTensorMk A₂ Y (coeff.hom a) (η.hom b) := rfl

/-- **Additivity of `coinvChangeHom` in the `Rep` morphism.** -/
lemma coinvChangeHom_add {X : Rep.{u} k S₁} {Y : Rep.{u} k S₂}
    (η₁ η₂ : X ⟶ Rep.res ψ Y) :
    coinvChangeHom ψ coeff (η₁ + η₂)
      = coinvChangeHom ψ coeff η₁ + coinvChangeHom ψ coeff η₂ := by
  refine LinearMap.ext fun z => ?_
  induction z using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq, LinearMap.add_apply]
    | tmul a b =>
      simp only [LinearMap.add_apply, coinvChangeHom_mk, Rep.add_hom,
        Representation.IntertwiningMap.coe_add, Pi.add_apply, tmul_add, map_add]

/-- **`coinvChangeHom` of the zero morphism is zero.** -/
lemma coinvChangeHom_zero {X : Rep.{u} k S₁} {Y : Rep.{u} k S₂} :
    coinvChangeHom ψ coeff (0 : X ⟶ Rep.res ψ Y) = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq, LinearMap.zero_apply, add_zero]
    | tmul a b => simp only [LinearMap.zero_apply, coinvChangeHom_mk, Rep.zero_hom,
        Representation.IntertwiningMap.coe_zero, Pi.zero_apply, tmul_zero, map_zero]

variable {C₁ : ChainComplex (Rep.{u} k S₁) ℕ} {C₂ : ChainComplex (Rep.{u} k S₂) ℕ}

/-- **Generator formula for the differential of an arbitrary `coinvariantsTensorObj`
complex.** -/
lemma coinvChange_d_mk {S : Type u} [Group S] {A : Rep.{u} k S}
    {C : ChainComplex (Rep.{u} k S) ℕ} (i : ℕ) (a : A) (b : C.X (i + 1)) :
    ModuleCat.Hom.hom ((C.coinvariantsTensorObj A).d (i + 1) i)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (a ⊗ₜ[k] (C.d (i + 1) i).hom b) :=
  coinvTensorObj_map_mk (k := k) (S := S) (A := A) (C.d (i + 1) i) a b

/-- **Chain-map compatibility of `M` at the underlying level.**
The generator-level content of `M.comm`: the `S₂`-differential commutes with the degreewise
`M.f`.  Isolated as a standalone lemma (under default transparency) so the `ofHom`/`res`
coercion bridging is discharged by `exact` rather than inside the heartbeat-heavy chain-map
definition. -/
lemma coinvChangeMap_comm_key
    (M : C₁ ⟶ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C₂)
    (j : ℕ) (b : C₁.X (j + 1)) :
    (C₂.d (j + 1) j).hom ((M.f (j + 1)).hom b)
      = (M.f j).hom ((C₁.d (j + 1) j).hom b) := by
  have hMc := congrArg (fun (f : C₁.X (j + 1) ⟶ _) => f.hom b) (M.comm (j + 1) j)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Functor.mapHomologicalComplex_obj_d] at hMc
  exact hMc

/-- **DELIVERABLE 1: the generic change-of-group coinvariants-tensor chain map.**

For chain complexes `C₁` of `S₁`-reps and `C₂` of `S₂`-reps and a `Rep` chain map
`M : C₁ ⟶ (resFunctor ψ).mapHomologicalComplex.obj C₂`, this bundles the degreewise family
`coinvChangeHom coeff (M.f i)` into a chain map of the `coinvariantsTensorObj` complexes.
Its specialisations are `D` (via `barMapφ`) and the middle factor of the change-of-group
normal-form witness (via `barMapψ`).  The `comm'` obligation follows on generators from
`M` being a chain map plus `coinvChange_d_mk`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def coinvChangeMap
    (M : C₁ ⟶ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C₂) :
    C₁.coinvariantsTensorObj A₁ ⟶ C₂.coinvariantsTensorObj A₂ where
  f i := ModuleCat.ofHom (coinvChangeHom ψ coeff (M.f i))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine coinvariantsTensor_hom_ext (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
    rw [LinearMap.compr₂_apply (coinvariantsTensorMk A₁ (C₁.X (j + 1))),
      LinearMap.compr₂_apply (coinvariantsTensorMk A₁ (C₁.X (j + 1))), ModuleCat.hom_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom]
    rw [coinvariantsTensorObj_d_coinvariantsTensorMk, coinvChangeHom_coinvariantsTensorMk,
      coinvChangeHom_coinvariantsTensorMk, coinvariantsTensorObj_d_coinvariantsTensorMk,
      coinvChangeMap_comm_key ψ M j b]

-- Transparent wrapper: a `HomologicalComplex.Hom` literal with components
-- `ModuleCat.ofHom (coinvChangeHom ψ coeff (M.f i))` (plus the `comm'` proof), as `barMapψ`.
attribute [implicit_reducible] coinvChangeMap

/-- **Generator formula for `coinvChangeMap`.** -/
@[simp] lemma coinvChangeMap_f_mk
    (M : C₁ ⟶ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C₂)
    (i : ℕ) (a : A₁) (b : C₁.X i) :
    ModuleCat.Hom.hom ((coinvChangeMap ψ coeff M).f i)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (coeff.hom a ⊗ₜ[k] (M.f i).hom b) :=
  coinvChangeHom_mk ψ coeff (M.f i) a b

/-- **`barCoinvψ` is the generic `coinvChangeMap` of `barMapψ`.**

The middle factor `barCoinvψ ψ coeff` of the change-of-group normal-form witness at the bar
resolutions is exactly `coinvChangeMap ψ coeff (barMapψ ψ)`.  Both agree on the single
coinvariants generators (`barCoinvψ_f_mk` on the left, `coinvChangeMap_f_mk` +
`barFreeMapψ_hom_single` on the right).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem barCoinvψ_eq_coinvChangeMap :
    barCoinvψ ψ coeff = coinvChangeMap ψ coeff (barMapψ ψ) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  induction z using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b =>
      induction b using Finsupp.induction_linear with
      | zero => simp only [tmul_zero, map_zero]
      | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
      | single x c =>
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp only [Finsupp.single_zero, tmul_zero, map_zero]
        | add p q hp hq => simp only [single_add, tmul_add, map_add, hp, hq]
        | single g r =>
          rw [barCoinvψ_f_mk]
          rw [coinvChangeMap_f_mk ψ coeff (barMapψ ψ) i a (single x (MonoidAlgebra.single g r))]
          rw [barMapψ_f_single]

/-- **Generic generator formula for a `coinvariantsTensorObj` differential.**
At arbitrary indices `i j`, the differential of `C.coinvariantsTensorObj A` sends a
coinvariants generator `⟦a ⊗ₜ b⟧` to `⟦a ⊗ₜ (C.d i j).hom b⟧`.  Extends `coinvChange_d_mk`
to non-adjacent indices (needed for `dNext`/`prevD` at index `0`). -/
lemma coinvChange_d_mk' {S : Type u} [Group S] {A : Rep.{u} k S}
    {C : ChainComplex (Rep.{u} k S) ℕ} (i j : ℕ) (a : A) (b : C.X i) :
    ModuleCat.Hom.hom ((C.coinvariantsTensorObj A).d i j)
        (Coinvariants.mk _ (a ⊗ₜ[k] b))
      = Coinvariants.mk _ (a ⊗ₜ[k] (C.d i j).hom b) :=
  coinvTensorObj_map_mk (k := k) (S := S) (A := A) (C.d i j) a b

/-- **`coinvChangeHom` transports `dNext`.**
The degreewise transport `p q ↦ coinvChangeHom coeff (H p q)` of a homotopy family `H`
commutes with `dNext`: pre-composition with the source differential `C₁.d i (i-1)` (an
`S₁`-morphism) is absorbed on generators via `coinvChange_d_mk'` + `coinvChangeHom_mk`. -/
lemma coinvChangeHom_dNext
    (H : ∀ p q, C₁.X p ⟶ (((Rep.resFunctor ψ).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj C₂).X q) (i : ℕ) :
    dNext (C := C₁.coinvariantsTensorObj A₁) (D := C₂.coinvariantsTensorObj A₂) i
        (fun p q => ModuleCat.ofHom (coinvChangeHom ψ coeff (H p q)))
      = ModuleCat.ofHom (coinvChangeHom ψ coeff (dNext i H)) := by
  rw [dNext_nat, dNext_nat]
  refine coinvariantsTensor_hom_ext (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
  rw [LinearMap.compr₂_apply (coinvariantsTensorMk A₁ (C₁.X i)),
    LinearMap.compr₂_apply (coinvariantsTensorMk A₁ (C₁.X i)), ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    coinvariantsTensorObj_d_coinvariantsTensorMk, coinvChangeHom_coinvariantsTensorMk,
    coinvChangeHom_coinvariantsTensorMk, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]

/-- `prevD` on a `ChainComplex _ ℕ` (down shape) in the explicit composition form, with a
generic family so it rewrites cheaply (analogue of `dNext_nat`). -/
lemma prevD_chain_nat {V : Type*} [CategoryTheory.Category V]
    [CategoryTheory.Preadditive V] (C D : ChainComplex V ℕ) (i : ℕ)
    (f : ∀ i j, C.X i ⟶ D.X j) :
    prevD i f = f i (i + 1) ≫ D.d (i + 1) i :=
  prevD_eq f (ComplexShape.down_mk (i + 1) i rfl)

/-- Underlying-map transparency of the restriction functor: `(resFunctor φ).map p` acts on a
vector exactly as `p` does (restriction changes only the action, not the module or map). -/
@[simp] lemma resFunctor_map_hom_apply {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H)
    {A B : Rep.{u} k H} (p : A ⟶ B) (v : A) :
    ((Rep.resFunctor φ).map p).hom v = p.hom v := rfl

/-- **Post-composition naturality of `coinvChangeHom`.**
Composing on generators with the `coinvariantsTensor`-image of an `S₂`-morphism `θ` equals
`coinvChangeHom` of the post-composite `η ≫ (resFunctor ψ).map θ`.  Proved on single
coinvariants generators at Mathlib's `coinvariantsTensorMk` spelling (the diamond is crossed
once, in `coinvChangeHom_coinvariantsTensorMk`).  This is the engine for the `prevD`
transport. -/
lemma coinvChangeHom_map_comp {X : Rep.{u} k S₁} {Y Y' : Rep.{u} k S₂}
    (η : X ⟶ Rep.res ψ Y) (θ : Y ⟶ Y') :
    ModuleCat.ofHom (coinvChangeHom ψ coeff η) ≫ ((coinvariantsTensor k S₂).obj A₂).map θ
      = ModuleCat.ofHom (coinvChangeHom ψ coeff (η ≫ (Rep.resFunctor ψ).map θ)) := by
  refine coinvariantsTensor_hom_ext (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
  rw [LinearMap.compr₂_apply (coinvariantsTensorMk A₁ X),
    LinearMap.compr₂_apply (coinvariantsTensorMk A₁ X), ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    coinvChangeHom_coinvariantsTensorMk, coinvChangeHom_coinvariantsTensorMk,
    coinvTensorObj_map_coinvariantsTensorMk, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, resFunctor_map_hom_apply]

/-- **`coinvChangeHom` transports `prevD`.**
The degreewise transport of a homotopy family `H` commutes with `prevD`.  The composition
form of `prevD` (`prevD_chain_nat`) reduces this to the post-composition naturality
`coinvChangeHom_map_comp` at `θ = C₂.d (i+1) i`. -/
lemma coinvChangeHom_prevD
    (H : ∀ p q, C₁.X p ⟶ (((Rep.resFunctor ψ).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj C₂).X q) (i : ℕ) :
    prevD (C := C₁.coinvariantsTensorObj A₁) (D := C₂.coinvariantsTensorObj A₂) i
        (fun p q => ModuleCat.ofHom (coinvChangeHom ψ coeff (H p q)))
      = ModuleCat.ofHom (coinvChangeHom ψ coeff (prevD i H)) := by
  rw [prevD_chain_nat, prevD_chain_nat]
  exact coinvChangeHom_map_comp ψ coeff (H i (i + 1)) (C₂.d (i + 1) i)

/-- **DELIVERABLE 2: `coinvChangeMap` transports a `Rep`-level homotopy.**

Given two `Rep` chain maps `M N : C₁ ⟶ (resFunctor ψ).mapHomologicalComplex.obj C₂` and a
`Homotopy M N`, the degreewise transport `⟦a ⊗ₜ b⟧ ↦ ⟦coeff.hom a ⊗ₜ (Hty.hom i j).hom b⟧`
is a homotopy of the `coinvariantsTensorObj` chain maps.  The `comm` field follows from
`Hty.comm` by additivity of `coinvChangeHom` (`coinvChangeHom_add`) together with the
`dNext`/`prevD` naturality lemmas.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def coinvChangeHomotopy
    {M N : C₁ ⟶ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C₂}
    (Hty : Homotopy M N) :
    Homotopy (coinvChangeMap ψ coeff M) (coinvChangeMap ψ coeff N) where
  hom i j := ModuleCat.ofHom (coinvChangeHom ψ coeff (Hty.hom i j))
  zero i j hij := by
    rw [Hty.zero i j hij, coinvChangeHom_zero, ModuleCat.ofHom_zero]
  comm i := by
    rw [coinvChangeHom_dNext ψ coeff Hty.hom i, coinvChangeHom_prevD ψ coeff Hty.hom i]
    change ModuleCat.ofHom (coinvChangeHom ψ coeff (M.f i)) = _
    rw [Hty.comm i, coinvChangeHom_add, coinvChangeHom_add,
        ModuleCat.ofHom_add, ModuleCat.ofHom_add]
    rfl

/-- **DELIVERABLE 2 corollary: equal homology maps.**
A `Rep`-level homotopy `M ≃ N` is sent by `coinvChangeMap` to equal homology maps in every
degree.  Immediate from `coinvChangeHomotopy` and `Homotopy.homologyMap_eq`. -/
theorem coinvChangeMap_homologyMap_eq
    {M N : C₁ ⟶ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C₂}
    (Hty : Homotopy M N) (n : ℕ) :
    HomologicalComplex.homologyMap (coinvChangeMap ψ coeff M) n
      = HomologicalComplex.homologyMap (coinvChangeMap ψ coeff N) n :=
  (coinvChangeHomotopy ψ coeff Hty).homologyMap_eq n

end CoinvChangeMap

section CoinvChangeIdentifications

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  (φ : G₁ →* G₂) {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

attribute [local implicit_reducible] CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution in
/-- **DELIVERABLE 3(a): `D` is the generic `coinvChangeMap` of `barMapφ`.**

The res-based cross-group normal-form chain map `D` is exactly the generic change-of-group
coinvariants-tensor operation applied to the `Rep` chain map `barMapφ`.  Both are chain maps
of the same `coinvariantsTensorObj` complexes agreeing on coinvariants generators
(`D_eq_coinvariantsTensor_barMapφ_mk` on the left, `coinvChangeMap_f_mk` on the right).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem D_eq_coinvChangeMap :
    D φ ψ hψ coeff = coinvChangeMap ψ coeff (barMapφ φ ψ hψ) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  induction z using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b =>
      rw [D_eq_coinvariantsTensor_barMapφ_mk]
      rw [coinvChangeMap_f_mk ψ coeff (barMapφ φ ψ hψ) i a b]

set_option backward.isDefEq.respectTransparency false in
/-- **DELIVERABLE 3(b): the change-of-group normal-form witness is the generic
`coinvChangeMap` of the comparison-lifted `barMapψ`.**

Specialised to the subgroups (`G₁ := ↥S₁`, `G₂ := ↥S₂`, `φ`-slot `= ψ`), the concrete
mediating chain map `changeOfGroupNormalFormWitness ψ coeff P₁ P₂` (with `Pᵢ` the
`resFunctor Sᵢ.subtype`-image of the ambient bar resolutions) equals the generic
change-of-group coinvariants-tensor operation applied to the `Rep` chain map
`cmp₁ ≫ barMapψ ψ ≫ res_ψ cmp₂`.  The middle three factors of the witness collapse to
`barCoinvψ = coinvChangeMap (barMapψ)` via `barMapψ_chainNaturality` +
`barCoinvψ_eq_coinvChangeMap` (now a syntactic `rw` since `barMapψ_chainNaturality`
carries the shared `[DecidableEq ↥S₁] [DecidableEq ↥S₂]` binders); the two outer
comparison lifts are matched on coinvariants generators via `coinvTensorObj_map_mk` +
`coinvChangeMap_f_mk`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
-- Long proof (~45 lines; rule 7). Necessary? Yes: it identifies a five-factor composite with
-- the generic `coinvChangeMap`, and the middle collapse plus the two outer comparison lifts are
-- three separate rewrites checked on coinvariants generators. Lemma to extract? Already done —
-- `barMapψ_chainNaturality`, `barCoinvψ_eq_coinvChangeMap`, `coinvChangeMap_f_mk` are the
-- extracted pieces this proof composes. Not circular.
theorem changeOfGroupNormalFormWitness_eq_coinvChangeMap
    [DecidableEq ↥S₁] [DecidableEq ↥S₂] :
    changeOfGroupNormalFormWitness ψ coeff
        ((Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁))
        ((Rep.resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂))
      = coinvChangeMap ψ coeff
          (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥S₁ k))
              ((Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁))
              (barResolution k ↥S₁)
            ≫ barMapψ ψ
            ≫ ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).map
                (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥S₂ k))
                  (barResolution k ↥S₂)
                  ((Rep.resFunctor S₂.subtype).mapProjectiveResolution
                    (barResolution k G₂)))) := by
  rw [changeOfGroupNormalFormWitness]
  set F₁ : Rep.{u} k ↥S₁ ⥤ ModuleCat k := (Rep.coinvariantsTensor k ↥S₁).obj A₁ with hF₁
  set F₂ : Rep.{u} k ↥S₂ ⥤ ModuleCat k := (Rep.coinvariantsTensor k ↥S₂).obj A₂ with hF₂
  set cmp₁ :
      ((Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁)).complex ⟶
        (barResolution k ↥S₁).complex :=
    ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥S₁ k))
      ((Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁))
      (barResolution k ↥S₁) with hcmp₁
  set cmp₂ :
      (barResolution k ↥S₂).complex ⟶
        ((Rep.resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)).complex :=
    ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥S₂ k))
      (barResolution k ↥S₂)
      ((Rep.resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂)) with hcmp₂
  set c₁ := (F₁.mapHomologicalComplex (ComplexShape.down ℕ)).map cmp₁ with hc₁
  set c₂ := (F₂.mapHomologicalComplex (ComplexShape.down ℕ)).map cmp₂ with hc₂
  -- Collapse the middle three factors to `coinvChangeMap (barMapψ)` (now a syntactic
  -- rewrite thanks to the shared `[DecidableEq ↥Sᵢ]` binders on `barMapψ_chainNaturality`).
  have hmid :
      (groupHomology.inhomogeneousChainsIso A₁).inv ≫ groupHomology.chainsMap ψ coeff
          ≫ (groupHomology.inhomogeneousChainsIso A₂).hom
        = coinvChangeMap ψ coeff (barMapψ ψ) := by
    rw [barMapψ_chainNaturality ψ coeff, barCoinvψ_eq_coinvChangeMap ψ coeff]
  rw [reassoc_of% hmid]
  -- Match the outer comparison lifts on coinvariants generators.
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  induction z using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b =>
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hc₁, hc₂]
      -- erw kept (T): the `curriedTensor`/`tprod` index of `Coinvariants.mk` differs
      erw [coinvTensorObj_map_mk (k := k) (S := ↥S₁) (A := A₁) (cmp₁.f i) a b]
      -- erw kept (T): the `curriedTensor`/`tprod` index of `Coinvariants.mk` differs
      erw [coinvChangeMap_f_mk ψ coeff (barMapψ ψ) i a ((cmp₁.f i).hom b)]
      -- erw kept (T): the `curriedTensor`/`tprod` index of `Coinvariants.mk` differs
      erw [coinvTensorObj_map_mk (k := k) (S := ↥S₂) (A := A₂) (cmp₂.f i)
        (coeff.hom a) ((barMapψ ψ).f i |>.hom ((cmp₁.f i).hom b))]
      -- The RHS `coinvChangeMap RHS_rep` generator is `⟦coeff.hom a ⊗ (RHS_rep.f i).hom b⟧`
      -- with `(RHS_rep.f i).hom b = (cmp₂.f i).hom ((barMapψ.f i).hom ((cmp₁.f i).hom b))`
      -- (underlying of `res ψ cmp₂` is `cmp₂`), which is defeq to the reduced LHS, so the
      -- previous `erw` already closes the goal by reflexivity.

end CoinvChangeIdentifications

section StepCPsiRelabel

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  (φ : G₁ →* G₂) {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)

/-- **Degree-0 `single₀`-glue of an additive functor is the identity.**
The naturality iso `singleMapHomologicalComplex F (down ℕ) 0` (which identifies `F` applied
to a degree-0 single complex with the single complex of `F`'s image) has, in degree `0`,
underlying map the identity of `F.obj X`. Used to strip the augmentation glue in
`stepCTargetπ`/`mapProjectiveResolution.π` at degree `0`. -/
lemma singleMapHC_down_hom_app_f0 {W₁ W₂ : Type*} [CategoryTheory.Category W₁]
    [CategoryTheory.Category W₂] [CategoryTheory.Limits.HasZeroObject W₁]
    [CategoryTheory.Limits.HasZeroObject W₂] [CategoryTheory.Preadditive W₁]
    [CategoryTheory.Preadditive W₂] (F : W₁ ⥤ W₂) [F.Additive] (X : W₁) :
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app X).f 0
      = CategoryTheory.CategoryStruct.id (F.obj X) := by
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, ChainComplex.single₀ObjXSelf]
  simp

/-- **Application form of `singleMapHC_down_hom_app_f0`.**  Evaluates the degree-0
`singleMapHomologicalComplex` glue on a vector: it is the identity.  Stated at the element level
so the underlying `𝟙 (F.obj X)` sits at the head of the goal (its natural type) rather than inside
a `≽`-composition, where the `singleMapHomologicalComplex` naturality defeq would strand it in a
type-incorrect (hence `simp`-inert) position. -/
lemma singleMapHC_down_hom_app_f0_hom_apply {W₁ : Type*} [CategoryTheory.Category W₁]
    [CategoryTheory.Limits.HasZeroObject W₁] [CategoryTheory.Preadditive W₁]
    {H : Type u} [Monoid H] (F : W₁ ⥤ Rep.{u} k H) [F.Additive] (X : W₁)
    (v : F.obj X) :
    (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app X).f
        0).hom v
      = v := by
  rw [singleMapHC_down_hom_app_f0]
  rfl

/-- **STEP C.2 DELIVERABLE 1: the trivial-rep `ψ`-relabel map `f`.**

The natural relabelling `trivial k S₁ k ⟶ res_ψ (res_{S₂.subtype} (trivial k G₂ k))`: it is the
identity on the underlying module `k`, and equivariant because both source and target carry the
trivial action (`res` of a trivial representation is trivial, and `ψ` transports triviality).
This is the degree-`0` object map that the two augmentation-lift equations `lhs_comm`/`rhs_comm`
certify `barMapφ` and the `cmp₁ ≫ barMapψ ≫ res_ψ cmp₂` composite both cover.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def stepCPsiRelabel :
    Rep.trivial k S₁ k ⟶ stepCTargetObj (k := k) ψ :=
  Rep.ofHom ⟨LinearMap.id, fun s => by
    refine LinearMap.ext fun v => ?_
    simp⟩

-- Transparent wrapper: `Rep.ofHom` of `LinearMap.id` with its equivariance proof.
attribute [implicit_reducible] stepCPsiRelabel

attribute [local implicit_reducible] Representation.Equiv.symm Representation.IntertwiningMap.comp MulAction.toEndHom MulEquiv.toMonoidHom Representation.Equiv.mk Representation.ofMulAction Representation.linearizeOfMulActionIso LinearEquiv.refl Representation.linearizeTrivialIso MonoidAlgebra.mapDomainLinearMap Action.ofMulAction Equiv.refl Representation.linearize TypeCat.endEquiv in
/-- **Bar/standard iso on the degree-0 free generator: the tensor/`μ` structural step.**
Unfolding `Rep.diagonalSuccIsoTensorTrivial` (`Mathlib/RepresentationTheory/Rep/Iso.lean`) and
pushing the free generator `single g 1 ⊗ₜ single x r` through the reversed chain
(`tensorIso ≫ μIso ≫ mapIso ≫ linearizationOfMulActionIso`) reduces the two type-change tensor
factors (`linearizationOfMulActionIso`/`linearizationTrivialIso`) to identities, exposing the
monoidal `μ` on a pair of `single`s.  This structural step is separated out because it uses the
Mathlib mkIso/tensor rewrite lemmas at the *default* transparency (the following `μ`-evaluation
step needs `backward.isDefEq.respectTransparency false`, which conversely breaks these rewrites).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
private lemma barPi_f0_tensorStep {G : Type u} [Group G] (x : Fin 0 → G) (g : G) (r : k) :
    (diagonalSuccIsoTensorTrivial k G 0).inv.hom
        (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single x r)
      = (linearizationOfMulActionIso k G (Fin (0 + 1) → G)).inv.hom
          ((Rep.ofHom
              (Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial G 0).inv)).hom
            ((Representation.LinearizeMonoidal.μ (Action.leftRegular G)
                (Action.trivial G (Fin 0 → G)))
              (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single x r))) := by
  simp only [Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv, Iso.symm_inv,
    MonoidalCategory.tensorIso_inv, Functor.mapIso_inv,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    CategoryTheory.Functor.Monoidal.μIso_hom, μ_hom, Rep.hom_tensorHom]
  rw [Representation.IntertwiningMap.tensor_apply,
    Rep.mkIso_inv_hom_apply, Rep.mkIso_inv_hom_apply]
  -- BUMP: `Representation.linearizeOfMulActionIso_symm_apply` was removed (BUMP.md B.3); both
  -- type-change equivalences are `Representation.Equiv.mk (.refl ..) _`, so `.symm` is `rfl`.
  rfl

attribute [local implicit_reducible] Representation.Equiv.symm MulAction.toEndHom MulEquiv.toMonoidHom Representation.Equiv.mk Representation.ofMulAction Representation.linearizeOfMulActionIso LinearEquiv.refl MonoidAlgebra.mapDomainLinearMap Action.ofMulAction Equiv.refl Representation.linearize TypeCat.endEquiv in
/-- **Bar/standard iso on the degree-0 free generator: the `μ`-evaluation step.**
Evaluates the monoidal multiplication `μ (single g 1 ⊗ₜ single x r) = single (g, x) (1 · r)`
(`Representation.LinearizeMonoidal.μ_apply_single_single`), transports it along
`linearizeMap (Action.diagonalSuccIsoTensorTrivial G 0).inv`
(`Representation.linearizeMap_single`) and strips the outer type-change
`linearizationOfMulActionIso`.  This step needs `backward.isDefEq.respectTransparency false`
to see through the `Rep.diagonal`/`Rep.ofMulAction` and `Action.trivial`-`.V` defeqs that the
Mathlib bar-resolution API relies on (see the `unif_hint`s guarding
`Mathlib/.../Homological/Resolution.lean:d_comp_diagonalSuccIsoFree_inv_eq`).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
private lemma barPi_f0_muStep {G : Type u} [Group G] (x : Fin 0 → G) (g : G) (r : k) :
    (linearizationOfMulActionIso k G (Fin (0 + 1) → G)).inv.hom
        ((Rep.ofHom (Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial G 0).inv)).hom
          ((Representation.LinearizeMonoidal.μ (Action.leftRegular G)
              (Action.trivial G (Fin 0 → G)))
            (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single x r)))
      = MonoidAlgebra.single
          ((Action.diagonalSuccIsoTensorTrivial G 0).inv.hom (g, x)) (1 * r) := by
  simp only [Rep.hom_ofHom, Rep.linearizationOfMulActionIso]
  rw [Representation.LinearizeMonoidal.μ_apply_single_single,
    Representation.linearizeMap_single, Rep.mkIso_inv_hom_apply]
  rfl

attribute [local implicit_reducible] Rep.barResolution Representation.IntertwiningMap.comp MulAction.toEndHom Rep.standardComplex.εToSingle₀ MulEquiv.toMonoidHom Representation.ofMulAction classifyingSpaceUniversalCover Rep.standardComplex.ε Rep.barComplex.isoStandardComplex Rep.standardComplex MonoidAlgebra.mapDomainLinearMap Action.ofMulAction Representation.linearize HomologicalComplex.single TypeCat.endEquiv MonoidAlgebra.single in
/-- **Degree-0 augmentation of the bar resolution on a free generator.**
The augmentation `(barResolution k G).π.f 0 : free k G (Fin 0 → G) ⟶ trivial k G k` sends a
generator `single x (single g r)` to `r` (it is `ε`, the coefficient-sum map, precomposed with
the standard/bar iso). Group-uniform and reusable.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma barPi_f0_single {G : Type u} [Group G] (x : Fin 0 → G) (g : G) (r : k) :
    ((barResolution k G).π.f 0).hom (single x (MonoidAlgebra.single g r)) = r := by
  have hpi : (barResolution k G).π
      = (barComplex.isoStandardComplex k G).hom ≫ standardComplex.εToSingle₀ k G := rfl
  rw [hpi, HomologicalComplex.comp_f]
  -- `(barResolution k G).π.f 0 = (isoStandardComplex.hom ≫ εToSingle₀).f 0`; strip the
  -- augmentation to `ε` and the bar/standard iso to `(diagonalSuccIsoFree k G 0).inv`.
  simp only [barComplex.isoStandardComplex, HomologicalComplex.Hom.isoOfComponents_hom_f,
    standardComplex.εToSingle₀, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rw [Iso.symm_hom]
  change (standardComplex.ε k G).hom
        ((diagonalSuccIsoTensorTrivial k G 0).inv.hom
          ((leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom
            (single x (MonoidAlgebra.single g r)))) = r
  -- `leftRegularTensorTrivialIsoFree.inv` sends `single x (single g r)` to
  -- `single g 1 ⊗ₜ single x r`;
  -- then the two structural helpers evaluate `diagonalSuccIsoTensorTrivial.inv` on it, leaving
  -- `ε (single _ (1·r)) = r` (the coefficient-sum map on a single basis vector).
  rw [Rep.leftRegularTensorTrivialIsoFree, Rep.mkIso_inv_hom_apply,
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single,
    barPi_f0_tensorStep, barPi_f0_muStep]
  simp [standardComplex.ε]

/-- The source projective resolution `P₁` over `S₁`, obtained by restricting the bar resolution
of `G₁` along `S₁.subtype`; its resolved object is defeq to `trivial k S₁ k`. -/
noncomputable abbrev stepCSourceP₁ (_ψ : S₁ →* S₂) :
    ProjectiveResolution ((Rep.resFunctor S₁.subtype).obj (Rep.trivial k G₁ k)) :=
  (Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁)

/-- **Degree-0 target augmentation `Qπ` on a free generator (seam lemma, ELABORATION
technique 1).**  Evaluates `(stepCTargetπ ψ).f 0` — the `resFunctor ψ` image of the `G₂` bar
augmentation, glued to the degree-0 single complex — on a generator `single y (single h s)`,
getting `s`.  Extracted as its own lemma so the `singleMapHomologicalComplex` degree-0 glue
(`singleMapHC_down_hom_app_f0`) and the two `resFunctor` layers are collapsed here, where the
category types are folded and correct, rather than inside `stepCLhsComm`'s composite (where the
unfolded `≽ 1` glue would sit in a defeq-only-correct — hence `simp`-inert — type position). -/
lemma stepCTargetπ_f0_single (y : Fin 0 → G₂) (h : G₂) (s : k) :
    ((stepCTargetπ (k := k) ψ).f 0).hom (single y (MonoidAlgebra.single h s)) = s := by
  simp only [stepCTargetπ, stepCTargetP₂, HomologicalComplex.comp_f,
    Functor.mapProjectiveResolution_π,
    singleMapHC_down_hom_app_f0]
  exact barPi_f0_single y h s

/-- **Degree-0 source augmentation `P₁.π` on a free generator (seam lemma, ELABORATION
technique 1).**  Evaluates `(stepCSourceP₁ ψ).π.f 0` — the `resFunctor S₁.subtype` image of the
`G₁` bar augmentation, glued to the degree-0 single complex — on a generator
`single x (single g r)`,
getting `r`.  Extracted for the same reason as `stepCTargetπ_f0_single`: the
`singleMapHomologicalComplex` degree-0 glue is collapsed here where the category types are folded
and correct, avoiding the `simp`-inert defeq-only-typed `𝟙` inside `stepCLhsComm`'s composite. -/
lemma stepCSourceP₁π_f0_single (x : Fin 0 → G₁) (g : G₁) (r : k) :
    ((stepCSourceP₁ (k := k) ψ).π.f 0).hom (single x (MonoidAlgebra.single g r)) = r := by
  simp only [stepCSourceP₁, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapProjectiveResolution_π,
    singleMapHC_down_hom_app_f0]
  exact barPi_f0_single x g r

attribute [local implicit_reducible] CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution Representation.trivial Representation.IntertwiningMap.comp HomologicalComplex.comp Function.Injective HomologicalComplex.single in
/-- **STEP C.2 DELIVERABLE 2: LHS lifts `f`.** -/
-- Long proof (~45 lines; rule 7). Necessary? Yes: both sides are maps into a
-- `ChainComplex.single₀`, so the proof must pass through `ChainComplex.toSingle₀Equiv` and then
-- evaluate the degree-0 augmentation on a free generator. Lemma to extract? The generator
-- evaluations were extracted above (`stepCTargetπ_f0_single`, `stepCSourceP₁π_f0_single`,
-- `barPi_f0_single`, `singleMapHC_down_hom_app_f0`); this proof is their assembly. Not circular:
-- those lemmas do not use this one.
theorem stepCLhsComm :
    barMapφ φ ψ hψ ≫ stepCTargetπ (k := k) ψ
      = (stepCSourceP₁ (k := k) ψ).π ≫
          (ChainComplex.single₀ (Rep.{u} k S₁)).map (stepCPsiRelabel (k := k) ψ) := by
  apply (ChainComplex.toSingle₀Equiv _ (stepCTargetObj ψ)).injective
  apply Subtype.ext
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
    ChainComplex.single₀_map_f_zero]
  refine Rep.hom_ext ?_
  -- **Element-level descent (ELABORATION technique 7), following the `barMapψ`-`comm'` pattern.**
  -- Descend through `IntertwiningMap.ext` + `LinearMap.ext` to the underlying `k`-linear map
  -- (so `map_add`/`map_zero` fire on the `LinearMap` FunLike) and reduce to the free generator
  -- by `Finsupp` induction.  At the generator leaf the degree-0 augmentation glue
  -- (`singleMapHomologicalComplex`) collapses to the identity via `singleMapHC_down_hom_app_f0`,
  -- and the `.toLinearMap`/`∘ₗ` composite evaluates via `comp_toLinearMap`/`toLinearMap_apply`/
  -- `LinearMap.comp_apply`, consuming `barMapφ_f_single`/`barPi_f0_single` (both sides map the
  -- generator to `1`).
  refine Representation.IntertwiningMap.ext ?_
  refine LinearMap.ext fun z => ?_
  -- Keep each side's underlying map as a single `.toLinearMap` (do NOT `comp_toLinearMap` it
  -- into `∘ₗ`, which strands the ModuleCat-carrier `LinearMap.comp_apply` on the res seam):
  -- `map_add`/`map_zero` then fire on that one `LinearMap` and the `Finsupp` induction reduces
  -- to the free generator.  Only at the `single`-`single` leaf do we cross to the
  -- `IntertwiningMap` FunLike (via `coe_toLinearMap`, on the correctly-typed generator) and
  -- evaluate the composite through `comp_apply`, collapsing the degree-0 augmentation glue
  -- (`singleMapHC_down_hom_app_f0`) and consuming `barMapφ_f_single`/`barPi_f0_single`.
  induction z using Finsupp.induction_linear with
    -- erw kept (L): `LinearMap.map_*` on a `Rep`-morphism `.toLinearMap` (carrier `FunLike`)
  | zero => erw [LinearMap.map_zero, LinearMap.map_zero]
  | add p q hp hq =>
    -- erw kept (L): `LinearMap.map_*` on a `Rep`-morphism `.toLinearMap` (carrier `FunLike`)
    erw [LinearMap.map_add, LinearMap.map_add]
    rw [hp, hq]
  | single x c =>
    induction c using MonoidAlgebra.induction_linear with
      -- erw kept (L): `LinearMap.map_*` on a `Rep`-morphism `.toLinearMap` (carrier `FunLike`)
    | zero => rw [Finsupp.single_zero]; erw [LinearMap.map_zero, LinearMap.map_zero]
    | add p q hp hq =>
      rw [single_add]
      -- erw kept (L): `LinearMap.map_*` on a `Rep`-morphism `.toLinearMap` (carrier `FunLike`)
      erw [LinearMap.map_add, LinearMap.map_add]
      rw [hp, hq]
    | single g r =>
      -- Cross to the `IntertwiningMap` FunLike on the (correctly-typed) generator, decompose
      -- both degree-0 composites via `comp_apply`, and evaluate: LHS through
      -- `barMapφ_f_single` then the `stepCTargetπ_f0_single` seam lemma; RHS through the
      -- `resFunctor S₁` bar augmentation (`barPi_f0_single`) and the degree-0 `single₀` glue
      -- (`single₀_map_f_zero`) which is the identity relabel `stepCPsiRelabel`.
      simp only [Representation.IntertwiningMap.coe_toLinearMap,
        stepCPsiRelabel,
        Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        barMapφ_f_single, stepCTargetπ_f0_single]
      rw [stepCSourceP₁π_f0_single]
      rfl

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
/-- **`barMapψ` covers the `ψ`-relabel of the degree-0 augmentation.**
The `S`-level cross-group bar chain map `barMapψ`, postcomposed with the `resFunctor ψ` image
of the `S₂`-bar augmentation and the `singleMapHomologicalComplex` glue, equals the `S₁`-bar
augmentation followed by the `single₀`-image of the trivial-rep `ψ`-relabel `f`.  This is the
degree-0 generator core shared by the RHS augmentation-lift equation `stepCRhsComm`. -/
private lemma stepC_barMapψ_covers_aug :
    barMapψ ψ ≫
        (((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).map
            (barResolution k S₂).π ≫
          (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor ψ)
            (ComplexShape.down ℕ) 0).hom.app
              ((Rep.resFunctor S₂.subtype).obj (Rep.trivial k G₂ k)))
      = (barResolution k S₁).π ≫
          (ChainComplex.single₀ (Rep.{u} k S₁)).map (stepCPsiRelabel (k := k) ψ) := by
  apply (ChainComplex.toSingle₀Equiv _ (stepCTargetObj ψ)).injective
  apply Subtype.ext
  rw [ChainComplex.toSingle₀Equiv_apply_coe, ChainComplex.toSingle₀Equiv_apply_coe]
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
    Functor.mapHomologicalComplex_map_f, singleMapHC_down_hom_app_f0]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z => ?_))
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
  | single x' c =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [Finsupp.single_add, map_add] at hp hq ⊢; rw [hp, hq]
    | single g' r =>
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.toLinearMap_apply]
      rw [barMapψ_f_single]
      -- erw kept (B): after the `singleMapHC_down_hom_app_f0` simp the goal is not type-correct
      -- at `.implicit` (the `𝟙` sits at `single₀`/`mapHomologicalComplex` object types)
      erw [barPi_f0_single, barPi_f0_single]
      rfl

attribute [local implicit_reducible] CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution Representation.trivial in
/-- **STEP C.2 DELIVERABLE 3: RHS lifts `f`.** -/
theorem stepCRhsComm :
    (ProjectiveResolution.lift (𝟙 (Rep.trivial k S₁ k)) (stepCSourceP₁ ψ) (barResolution k S₁)
        ≫ barMapψ ψ ≫
          ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (𝟙 (Rep.trivial k S₂ k)) (barResolution k S₂)
              (stepCTargetP₂ ψ))) ≫ stepCTargetπ (k := k) ψ
      = (stepCSourceP₁ (k := k) ψ).π ≫
          (ChainComplex.single₀ (Rep.{u} k S₁)).map (stepCPsiRelabel (k := k) ψ) := by
  simp only [stepCTargetπ, Category.assoc]
  rw [← Functor.map_comp_assoc]
  simp only [ProjectiveResolution.lift_commutes, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [stepC_barMapψ_covers_aug, ← Category.assoc, ProjectiveResolution.lift_commutes]
  simp

/-- **STEP C.3 (final assembly): the `Rep`-level homotopy `barMapφ ~ cmp₁ ≫ barMapψ ≫ res_ψ cmp₂`.**

The two chain maps `LHS := barMapφ φ ψ hψ` and
`RHS := cmp₁ ≫ barMapψ ψ ≫ res_ψ cmp₂` both lift the trivial-rep `ψ`-relabel
`f := stepCPsiRelabel ψ` along the augmentation `Qπ := stepCTargetπ ψ` of the acyclic
(but no longer projective) target `Qcx := res_ψ P₂.complex` — the two augmentation-lift
equations are `stepCLhsComm`/`stepCRhsComm`.  Since the source `P₁` is a genuine
projective resolution and the target is acyclic (`stepCTargetExactData`), the general
`liftHomotopyAcyclic` lemma produces the homotopy between them.  This is the STEP C
deliverable feeding the change-of-group normal-form comparison of parent `-4-2-3`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def stepCHomotopy :
    Homotopy (barMapφ φ ψ hψ)
      (ProjectiveResolution.lift (𝟙 (Rep.trivial k S₁ k)) (stepCSourceP₁ ψ) (barResolution k S₁)
          ≫ barMapψ ψ ≫
            ((Rep.resFunctor ψ).mapHomologicalComplex (ComplexShape.down ℕ)).map
              (ProjectiveResolution.lift (𝟙 (Rep.trivial k S₂ k)) (barResolution k S₂)
                (stepCTargetP₂ ψ))) :=
  ContinuousCohomology.LiftHomotopyAcyclic.liftHomotopyAcyclic
    (stepCTargetComplex (k := k) ψ) (stepCTargetπ (k := k) ψ)
    (stepCTargetExactData (k := k) ψ) (stepCPsiRelabel (k := k) ψ)
    (barMapφ φ ψ hψ) _ (stepCLhsComm φ ψ hψ) (stepCRhsComm ψ)

end StepCPsiRelabel

section HomologyMapDEq

open Finsupp TensorProduct

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  (φ : G₁ →* G₂) {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (ψ : S₁ →* S₂)
  (hψ : S₂.subtype.comp ψ = φ.comp S₁.subtype)
  {A₁ : Rep.{u} k S₁} {A₂ : Rep.{u} k S₂} (coeff : A₁ ⟶ Rep.res ψ A₂)

/-- **Final assembly (`-4-2-3`): `homologyMap D = homologyMap Φ_w`.**

The res-based cross-group normal-form chain map `D φ ψ hψ coeff` and the named
change-of-group witness `changeOfGroupNormalFormWitness ψ coeff P₁ P₂` — instantiated at the
res-based projective resolutions `Pᵢ = (resFunctor Sᵢ.subtype).mapProjectiveResolution
(barResolution k Gᵢ)` (ambient groups the subgroups `Sᵢ`, `φ`-slot `= ψ`) — induce the same
map on homology in every degree.

The proof is entirely at the chain and chain-homotopy level, never touching `groupHomologyIso`
or `indIso` (the homology-conjugation route is circular via Shapiro change-of-group
naturality — see task
notes).  Both `D` and `Φ_w` are the generic change-of-group coinvariants-tensor operation
`coinvChangeMap ψ coeff` applied to two `Rep` chain maps of projective resolutions of
`trivial k ↥Sᵢ k` (`D_eq_coinvChangeMap`, `changeOfGroupNormalFormWitness_eq_coinvChangeMap`).
Those two `Rep` chain maps — `barMapφ` and `cmp₁ ≫ barMapψ ≫ res_ψ cmp₂` — both lift the
`ψ`-relabel of the trivial augmentation, hence are chain-homotopic (`stepCHomotopy`, via the
acyclic-target `liftHomotopyAcyclic`); the additive operation `coinvChangeMap` transports that
homotopy to equal homology maps (`coinvChangeMap_homologyMap_eq`).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem homologyMap_D_eq_changeOfGroupNormalFormWitness (n : ℕ)
    [DecidableEq ↥S₁] [DecidableEq ↥S₂] :
    HomologicalComplex.homologyMap (D φ ψ hψ coeff) n
      = HomologicalComplex.homologyMap
          (changeOfGroupNormalFormWitness ψ coeff
            ((Rep.resFunctor S₁.subtype).mapProjectiveResolution (barResolution k G₁))
            ((Rep.resFunctor S₂.subtype).mapProjectiveResolution (barResolution k G₂))) n := by
  rw [D_eq_coinvChangeMap, changeOfGroupNormalFormWitness_eq_coinvChangeMap]
  exact coinvChangeMap_homologyMap_eq ψ coeff (stepCHomotopy φ ψ hψ) n

end HomologyMapDEq

end ContinuousCohomology
