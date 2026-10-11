/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModule

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexGroupIso


/-! Companion of `SplittingModule`: the carrier `C.V × ℤ[G∖{1}]` is a bare product of abelian
groups with every `ℤ`-linear map over `AddCommGroup.toIntModule`; keep that pre-Mathlib-#44219
convention in this file as well (see the note in `TateCohomology.SplittingModule`). -/

@[expose] public section

/-!
# Part 5/9: group-relabel isomorphism of the splitting module

Let `e : G₁ ≃* G₂` be an isomorphism of finite groups, `C₂ : Rep ℤ G₂` with a
`2`-cocycle `c₂ : cocycles₂ C₂`, and let `C₁ : Rep ℤ G₁` be equipped with a
`Rep`-iso `φ : C₁ ≅ Rep.res e.toMonoidHom C₂`.  Transport the cocycle along `e`
and `φ` (Mathlib `groupCohomology.mapCocycles₂`) to obtain
`c₁ : cocycles₂ C₁`, exactly as in
`CFT/ClassFormations/ReciprocityInflGamma.lean reciprocityCocycleLayer`.

This file scaffolds the canonical relabel isomorphism

`splittingModuleGroupIso : Rep.res e.toMonoidHom (SplittingModule C₂ c₂)
    ≅ SplittingModule C₁ c₁`

built from a `ℤ`-linear carrier isomorphism `splittingCarrierEquiv`
(`φ` on the `C`-summand, the `e`-relabel of the free `Finsupp` basis on the
`B`-summand).  The equivariance of the carrier iso — the statement that it
intertwines the two `splittingRhoMap` actions — is proved here.

We also expose the two auxiliary relabel isos on the coefficient modules of the
four-term sequence: on `ℤ[G]` (`Rep.leftRegular`) and on the trivial module `ℤ`
(reusing `TateCohomology.resTrivialIso`).

## Reuse

The trivial-module relabel iso is `TateCohomology.resTrivialIso e`
(`res e (trivial ℤ G₂ ℤ) ≅ trivial ℤ G₁ ℤ`, definitionally the identity).  The
`ℤ[G]`-relabel iso is built here from `Finsupp.domCongr e.symm`
(`Rep.leftRegular` is `Representation.ofMulAction`), with the equivariance proof
deferred.  The subtype relabel `{σ : G₂ // σ ≠ 1} ≃ {σ : G₁ // σ ≠ 1}` comes from
`Equiv.subtypeEquiv e.symm` (`e σ = 1 ↔ σ = 1`).
-/

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace TateCohomology

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/TateNakayama/Theorem.lean`).
noncomputable local instance instFintypeOfFiniteSplittingModuleGroupIso (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- The source removed `Rep.hV2` with a file-level `attribute [-instance] Rep.hV2`, which the port
-- standard (rule 1) forbids. Every `ℤ`-linear map in this module is meant over
-- `AddCommGroup.toIntModule` on the carrier of a `Rep ℤ G` (the pre-Mathlib-#44219 default, as in
-- `TateCohomology.SplittingModule`). This named local instance outranks `Rep.hV2` (priority
-- 1100) and is instance-reducible, so it unfolds to `AddCommGroup.toIntModule` at `.implicit`
-- transparency and the statements stay interchangeable with the source's spelling.
noncomputable local instance (priority := 1200) instIntModuleRepSplittingGroupIso {G : Type}
    [Group G] (A : Rep ℤ G) : Module ℤ A :=
  AddCommGroup.toIntModule A

universe u

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

/-- The transported `G₁`-cocycle `c₁`, obtained from `c₂` by
`groupCohomology.mapCocycles₂` along `e.toMonoidHom` and `φ.inv`
(cf. `ReciprocityInflGamma.reciprocityCocycleLayer`). -/
-- blueprint.tex tn:splitting-module (relabel of the representing cocycle)
-- Transparent wrapper (`mapCocycles₂ e.toMonoidHom φ.inv` applied to `c₂`): consumers state
-- hypotheses on either spelling (`invTop_naturality_groupIso`).
@[implicit_reducible]
noncomputable def splittingCocycleRelabel : cocycles₂ C₁ :=
  (groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂

/-- The relabel equivalence on the free index set `{σ ≠ 1}`, induced by `e`.
Since `e` (hence `e.symm`) is a group isomorphism, `e.symm σ = 1 ↔ σ = 1`, so
`e.symm` restricts to a bijection `{σ : G₂ // σ ≠ 1} ≃ {σ : G₁ // σ ≠ 1}`. -/
-- blueprint.tex tn:splitting-module (relabel of the basis `b_σ`)
@[implicit_reducible]
def splittingIndexEquiv : {σ : G₂ // σ ≠ 1} ≃ {σ : G₁ // σ ≠ 1} :=
  Equiv.subtypeEquiv e.symm.toEquiv (fun a => by
    rw [not_iff_not, show e.symm.toEquiv a = e.symm a from rfl,
      map_eq_one_iff e.symm e.symm.injective])

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
@[simp] lemma splittingIndexEquiv_apply (τ : {σ : G₂ // σ ≠ 1}) :
    (splittingIndexEquiv e τ : G₁) = e.symm (τ : G₂) := rfl

/-- The `C`-summand relabel: the additive isomorphism `C₂.V ≃+ C₁.V` underlying
`φ` (`φ.inv` forward, `φ.hom` backward). -/
@[implicit_reducible]
noncomputable def splittingCoeffAddEquiv : C₂.V ≃+ C₁.V where
  toFun x := φ.inv.hom x
  invFun y := φ.hom.hom y
  left_inv x := Rep.hom_inv_apply (A := C₁) (B := Rep.res e.toMonoidHom C₂) φ x
  right_inv y := Rep.inv_hom_apply (A := C₁) (B := Rep.res e.toMonoidHom C₂) φ y
  map_add' x y := map_add φ.inv.hom x y

/-- **The underlying `ℤ`-linear carrier isomorphism**
`SplittingCarrier C₂ ≃ₗ[ℤ] SplittingCarrier C₁`: `φ` (as `φ.inv`) on the
`C`-summand and the `e`-relabel (`Finsupp.domLCongr (splittingIndexEquiv e)`) of
the free `B`-summand.  This is oriented to match the `Rep`-iso
`Rep.res e (SplittingModule C₂ c₂) ≅ SplittingModule C₁ c₁`. -/
-- blueprint.tex tn:splitting-module (carrier relabel `C₂ ⊕ B₂ ≃ C₁ ⊕ B₁`)
@[implicit_reducible]
noncomputable def splittingCarrierEquiv :
    SplittingCarrier C₂ ≃ₗ[ℤ] SplittingCarrier C₁ :=
  LinearEquiv.prodCongr (splittingCoeffAddEquiv e C₂ C₁ φ).toIntLinearEquiv
    (Finsupp.domLCongr (splittingIndexEquiv e))

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- On the `C`-summand, the carrier iso is `φ.inv`. -/
@[simp] lemma splittingCarrierEquiv_inl (x : C₂.V) :
    splittingCarrierEquiv e C₂ C₁ φ (x, 0) = (φ.inv.hom x, 0) := by
  simp [splittingCarrierEquiv, splittingCoeffAddEquiv]

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- On a free generator `b_τ` (`τ ≠ 1`), the carrier iso relabels the index by
`e.symm`: `(0, single τ 1) ↦ (0, single (splittingIndexEquiv e τ) 1)`. -/
@[simp] lemma splittingCarrierEquiv_single (τ : {σ : G₂ // σ ≠ 1}) :
    splittingCarrierEquiv e C₂ C₁ φ (0, Finsupp.single τ 1) =
      (0, Finsupp.single (splittingIndexEquiv e τ) 1) := by
  simp [splittingCarrierEquiv]

omit [Finite G₁] [Finite G₂] in
/-- The carrier iso sends the free generator `b_τ` (`τ ≠ 1` in `C₂(γ₂)`) onto the
free generator `b_{e.symm τ}` in `C₁(γ₁)`. -/
lemma splittingCarrierEquiv_bElt_ne_one (τ : G₂) (hτ : τ ≠ 1) :
    splittingCarrierEquiv e C₂ C₁ φ (bElt C₂ c₂ τ) =
      bElt C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) (e.symm τ) := by
  have h1 : bElt C₂ c₂ τ = ((0 : C₂.V), Finsupp.single ⟨τ, hτ⟩ 1) := by
    rw [bElt, dite_eq_right hτ]
  have h2 : bElt C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) (e.symm τ)
      = ((0 : C₁.V), Finsupp.single ⟨e.symm τ, by simpa using hτ⟩ 1) := by
    rw [bElt, dite_eq_right (by simpa using hτ)]
  rw [h1, splittingCarrierEquiv_single, h2]
  rfl

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- Pointwise value of the transported cocycle `c₁`: `c₁(σ,τ) = φ.inv (c₂(e σ, e τ))`.
Unfolds `groupCohomology.mapCocycles₂` via `coe_mapCocycles₂`/`cochainsMap₂`. -/
-- blueprint.tex tn:splitting-module (cocycle transport under relabel)
lemma splittingCocycleRelabel_apply (σ τ : G₁) :
    (splittingCocycleRelabel e C₂ c₂ C₁ φ).1 (σ, τ) = φ.inv.hom (c₂.1 (e σ, e τ)) := by
  rw [splittingCocycleRelabel, cocycles₂.val_eq_coe, coe_mapCocycles₂]
  rfl

omit [Finite G₁] [Finite G₂] in
/-- The carrier iso sends `b_ρ` to `b_{e.symm ρ}` for *all* `ρ` (including `ρ = 1`,
where it uses the cocycle transport `c₁(1,1) = φ.inv (c₂(1,1))`). -/
-- blueprint.tex tn:splitting-module (`b_ρ ↦ b_{e⁻¹ ρ}`, uniform)
lemma splittingCarrierEquiv_bElt (ρ : G₂) :
    splittingCarrierEquiv e C₂ C₁ φ (bElt C₂ c₂ ρ) =
      bElt C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) (e.symm ρ) := by
  by_cases h : ρ = 1
  · subst h
    rw [bElt, dite_eq_left rfl, splittingCarrierEquiv_inl, map_one e.symm, bElt, dite_eq_left rfl]
    congr 1
    rw [splittingCocycleRelabel_apply]
    simp
  · exact splittingCarrierEquiv_bElt_ne_one e C₂ c₂ C₁ φ ρ h

omit [Finite G₁] [Finite G₂] in
/-- **Equivariance of the carrier iso** (pointwise form).  `splittingCarrierEquiv`
intertwines `splittingRhoMap C₂ c₂ (e σ)` (the action of `σ` restricted along `e`)
with `splittingRhoMap C₁ c₁ σ`. -/
-- blueprint.tex tn:splitting-module (equivariance of the relabel iso)
lemma splittingCarrierEquiv_splittingRhoMap (σ : G₁) (v : SplittingCarrier C₂) :
    splittingCarrierEquiv e C₂ C₁ φ (splittingRhoMap C₂ c₂ (e σ) v) =
      splittingRhoMap C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) σ
        (splittingCarrierEquiv e C₂ C₁ φ v) := by
  have key :
      (splittingCarrierEquiv e C₂ C₁ φ : SplittingCarrier C₂ →ₗ[ℤ] SplittingCarrier C₁) ∘ₗ
          splittingRhoMap C₂ c₂ (e σ) =
        splittingRhoMap C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) σ ∘ₗ
          (splittingCarrierEquiv e C₂ C₁ φ : SplittingCarrier C₂ →ₗ[ℤ] SplittingCarrier C₁) := by
    refine splitting_ext' C₂ (fun x => ?_) (fun τ => ?_)
    · -- `C`-summand: naturality of `φ.inv`.
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        splittingRhoMap_inl, splittingCarrierEquiv_inl]
      congr 1
      exact Rep.hom_comm_apply φ.inv σ x
    · -- free summand: the uniform generator rule + cocycle transport.
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [splittingRhoMap_single, map_add, map_sub, splittingCarrierEquiv_bElt,
        splittingCarrierEquiv_bElt, splittingCarrierEquiv_inl, splittingCarrierEquiv_single,
        splittingRhoMap_single, splittingIndexEquiv_apply]
      rw [show e.symm (e σ * τ.1) = σ * e.symm τ.1 by simp,
        show e.symm (e σ) = σ by simp,
        show (splittingCocycleRelabel e C₂ c₂ C₁ φ).1 (σ, e.symm τ.1)
            = φ.inv.hom (c₂.1 (e σ, τ.1)) by
          rw [splittingCocycleRelabel_apply]; simp]
  exact LinearMap.congr_fun key v

/-- **The `G`-relabel isomorphism of the splitting module.**
`Rep.res e.toMonoidHom (SplittingModule C₂ c₂) ≅ SplittingModule C₁ c₁`, built
from the carrier iso `splittingCarrierEquiv`.  Its `G₁`-equivariance
(intertwining `splittingRhoMap C₂ c₂ (e σ)` with `splittingRhoMap C₁ c₁ σ`) is
the sibling proof child `class-formations-9-1-4-2-3-3-1-1-1-2`. -/
-- blueprint.tex tn:splitting-module (functoriality under group relabel `e`)
@[implicit_reducible]
noncomputable def splittingModuleGroupIso :
    Rep.res e.toMonoidHom (SplittingModule C₂ c₂)
      ≅ SplittingModule C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) :=
  Rep.mkIso <| Representation.Equiv.mk (splittingCarrierEquiv e C₂ C₁ φ)
    (fun σ => LinearMap.ext fun v =>
      splittingCarrierEquiv_splittingRhoMap e C₂ c₂ C₁ φ σ v)

omit [Finite G₁] [Finite G₂] in
/-- The forward map of `splittingModuleGroupIso` is `splittingCarrierEquiv`. -/
@[simp] lemma splittingModuleGroupIso_hom_apply (v : SplittingCarrier C₂) :
    (splittingModuleGroupIso e C₂ c₂ C₁ φ).hom.hom v = splittingCarrierEquiv e C₂ C₁ φ v := rfl

/-! ## Coefficient relabel isos (`ℤ[G]` and `ℤ`) -/

/-- The `ℤ[G]`-relabel equivalence `Rep.res e (leftRegular ℤ G₂) ≅ leftRegular ℤ G₁`,
via `Finsupp.domCongr e.symm` (`leftRegular` is `Representation.ofMulAction`).
The equivariance is proved directly: `domCongr e.symm` intertwines left
multiplication because `e.symm (e g * a) = g * e.symm a`. -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `ℤ[G]`-relabel)
@[implicit_reducible]
noncomputable def resLeftRegularRelabel :
    Rep.res e.toMonoidHom (Rep.leftRegular ℤ G₂) ≅ Rep.leftRegular ℤ G₁ :=
  -- BUMP (bump-final-green-16): B.1 — `k[G]` is a structure; `Finsupp.domLCongr` →
  -- `MonoidAlgebra.mapDomainLinearEquiv`, `Finsupp.lhom_ext` → `MonoidAlgebra.lhom_ext'`.
  Rep.mkIso <| Representation.Equiv.mk
    (MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e.symm.toEquiv :
      MonoidAlgebra ℤ G₂ ≃ₗ[ℤ] MonoidAlgebra ℤ G₁)
    (fun g => MonoidAlgebra.lhom_ext' fun a => LinearMap.ext fun n => by
      have h : e.symm.toEquiv (e.toMonoidHom g * a) = g * e.symm.toEquiv a := by
        change e.symm (e g * a) = g * e.symm a
        rw [map_mul, MulEquiv.symm_apply_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change (MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e.symm.toEquiv)
          (((Rep.leftRegular ℤ G₂).ρ.comp e.toMonoidHom) g (MonoidAlgebra.single a n))
        = (Rep.leftRegular ℤ G₁).ρ g
            ((MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e.symm.toEquiv) (MonoidAlgebra.single a n))
      simp only [MonoidHom.comp_apply, Representation.ofMulAction_single, smul_eq_mul,
        MonoidAlgebra.mapDomainLinearEquiv_single, h])

/-- The trivial-module relabel iso `Rep.res e (trivial ℤ G₂ ℤ) ≅ trivial ℤ G₁ ℤ`,
reusing `TateCohomology.resTrivialIso` (definitionally the identity). -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `ℤ`-relabel)
noncomputable abbrev resTrivialRelabel :
    Rep.res e.toMonoidHom (Rep.trivial ℤ G₂ ℤ) ≅ Rep.trivial ℤ G₁ ℤ :=
  TateCohomology.resTrivialIso e

/-! ## Compatibility squares and the `splitAugIdeal` transport iso

The following data exhibits `(e, splittingModuleGroupIso, resLeftRegularRelabel,
resTrivialRelabel, splitAugIdealGroupIso, φ.symm)` as a *compatible pair* of the
two short exact sequences `splittingSes1` / `splittingSes2` (`Theorem.lean`) in
the exact shape consumed by
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality`: for each SES
leg `fⱼ : Xⱼ ⟶ Xⱼ₊₁` we record the intertwining square
`(resFunctor e).map fⱼ ≫ φⱼ₊₁.hom = φⱼ.hom ≫ gⱼ`.

The proofs are deferred to `class-formations-9-1-4-2-3-3-1-1-1-4`. -/

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- **Intertwining square for the augmentation `ε = splittingAug`** (the `g` leg
of `splittingSes1` `0 → I_G → ℤ[G] → ℤ → 0`): the `e`-relabels on `ℤ[G]` and on
the trivial module `ℤ` intertwine the two augmentations.  This square is also the
commuting datum used to build `splitAugIdealGroupIso` on kernels. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1`, `ε`-relabel square)
lemma resSplittingAug_intertwine :
    (Rep.resFunctor e.toMonoidHom).map (splittingAug (G := G₂)) ≫ (resTrivialRelabel e).hom
      = (resLeftRegularRelabel e).hom ≫ splittingAug (G := G₁) := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  -- BUMP (bump-final-green-16): B.1 — `MonoidAlgebra.lhom_ext'`/`mapDomainLinearEquiv`/
  -- `coeff_single`.
  refine MonoidAlgebra.lhom_ext' (fun a => LinearMap.ext fun n => ?_)
  -- LHS: `ε₂` then identity on `ℤ`; RHS: relabel then `ε₁`.
  change (splittingAug (G := G₂)).hom (MonoidAlgebra.single a n)
      = (splittingAug (G := G₁)).hom
          ((MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e.symm.toEquiv :
              MonoidAlgebra ℤ G₂ ≃ₗ[ℤ] MonoidAlgebra ℤ G₁)
            (MonoidAlgebra.single a n))
  rw [MonoidAlgebra.mapDomainLinearEquiv_single, splittingAug_hom_apply, splittingAug_hom_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-- **The `splitAugIdeal` (augmentation-ideal) transport iso**
`Rep.res e (I_{G₂}) ≅ I_{G₁}`.  Since `splitAugIdeal = kernel splittingAug` and
restriction preserves finite limits (`preservesFiniteLimits_resFunctor`), it
preserves this kernel; composing that preservation iso with the kernel iso
`kernel.mapIso` induced by the commuting square `resSplittingAug_intertwine`
(on `ℤ[G]` via `resLeftRegularRelabel`, on `ℤ` via `resTrivialRelabel`) gives the
transport iso on the augmentation ideal `I_G = ker ε`. -/
-- blueprint.tex tn:splitting-module (`I_G`-relabel on kernels)
noncomputable def splitAugIdealGroupIso :
    Rep.res e.toMonoidHom (splitAugIdeal (G := G₂)) ≅ splitAugIdeal (G := G₁) :=
  (PreservesKernel.iso (Rep.resFunctor e.toMonoidHom) (splittingAug (G := G₂))) ≪≫
    kernel.mapIso (f := (Rep.resFunctor e.toMonoidHom).map (splittingAug (G := G₂)))
      (splittingAug (G := G₁)) (resLeftRegularRelabel e) (resTrivialRelabel e)
      (resSplittingAug_intertwine e)

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- **Intertwining square for the inclusion `I_G ↪ ℤ[G]`** (the `f` leg of
`splittingSes1`, `kernel.ι ε`): the transport iso on `I_G` and the `ℤ[G]`-relabel
intertwine the two kernel inclusions. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1`, `I_G ↪ ℤ[G]` square)
lemma resKernelι_intertwine :
    (Rep.resFunctor e.toMonoidHom).map (kernel.ι (splittingAug (G := G₂)))
        ≫ (resLeftRegularRelabel e).hom
      = (splitAugIdealGroupIso e).hom ≫ kernel.ι (splittingAug (G := G₁)) := by
  rw [splitAugIdealGroupIso, Iso.trans_hom, kernel.mapIso_hom, Category.assoc,
    kernel.lift_ι, PreservesKernel.iso_hom, ← Category.assoc,
    kernelComparison_comp_ι]

omit [Finite G₁] [Finite G₂] in
/-- **Intertwining square for the inclusion `i : C ↪ C(γ)`** (the `f` leg of
`splittingSes2` `0 → C → C(γ) → I_G → 0`): the carrier iso restricted to the
`C`-summand is `φ` (here `φ.symm : Rep.res e C₂ ≅ C₁`), so `i` is intertwined by
`φ.symm` and `splittingModuleGroupIso`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`, `i`-relabel square)
lemma resSplittingIncl_intertwine :
    (Rep.resFunctor e.toMonoidHom).map (splittingIncl C₂ c₂)
        ≫ (splittingModuleGroupIso e C₂ c₂ C₁ φ).hom
      = φ.symm.hom ≫ splittingIncl C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  rw [Rep.hom_comp, Rep.hom_comp]
  simp only [Representation.IntertwiningMap.comp_apply]
  change splittingCarrierEquiv e C₂ C₁ φ ((splittingIncl C₂ c₂).hom x)
    = (splittingIncl C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)).hom (φ.symm.hom.hom x)
  rw [splittingIncl_hom_apply, splittingCarrierEquiv_inl, splittingIncl_hom_apply,
    Iso.symm_hom]

omit [Finite G₁] [Finite G₂] in
/-- **Intertwining square for `φ : C(γ) → ℤ[G]`** (the four-term middle map): the
`e`-relabel on `ℤ[G]` (`resLeftRegularRelabel`) intertwines the two `φ`s via
`splittingModuleGroupIso`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-four-term`, `φ`-relabel square)
lemma resSplittingφ_intertwine :
    (Rep.resFunctor e.toMonoidHom).map (splittingφ C₂ c₂) ≫ (resLeftRegularRelabel e).hom
      = (splittingModuleGroupIso e C₂ c₂ C₁ φ).hom
          ≫ splittingφ C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) := by
  apply Rep.hom_ext
  refine @Representation.IntertwiningMap.ext ℤ G₁ _ _ _ _ _ _
    ((Rep.resFunctor e.toMonoidHom).obj (SplittingModule C₂ c₂)).hV2 _ _ _ _ _ ?_
  refine splitting_ext' C₂ (fun x => ?_) (fun τ => ?_)
  · change (resLeftRegularRelabel e).hom.hom ((splittingφ C₂ c₂).hom ((x, 0) : SplittingCarrier C₂))
        = (splittingφ C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)).hom
            ((splittingModuleGroupIso e C₂ c₂ C₁ φ).hom.hom ((x, 0) : SplittingCarrier C₂))
    rw [splittingφ_hom_apply, splittingφMap_inl, map_zero, splittingModuleGroupIso_hom_apply,
      splittingCarrierEquiv_inl, splittingφ_hom_apply, splittingφMap_inl]
  · change (resLeftRegularRelabel e).hom.hom
          ((splittingφ C₂ c₂).hom ((0, Finsupp.single τ 1) : SplittingCarrier C₂))
        = (splittingφ C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)).hom
            ((splittingModuleGroupIso e C₂ c₂ C₁ φ).hom.hom
              ((0, Finsupp.single τ 1) : SplittingCarrier C₂))
    rw [show ((0 : C₂.V), Finsupp.single τ 1) = bElt C₂ c₂ τ.1 by rw [bElt, dite_eq_right τ.2],
      splittingφ_hom_apply, splittingφMap_bElt, splittingModuleGroupIso_hom_apply,
      splittingCarrierEquiv_bElt, splittingφ_hom_apply, splittingφMap_bElt]
    -- BUMP (bump-final-green-16): B.1 — `MonoidAlgebra.single` / `mapDomainLinearEquiv_single`.
    change MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e.symm.toEquiv
        (MonoidAlgebra.single τ.1 (1 : ℤ) - MonoidAlgebra.single (1 : G₂) 1)
      = MonoidAlgebra.single (e.symm τ.1) (1 : ℤ) - MonoidAlgebra.single (1 : G₁) 1
    rw [map_sub, MonoidAlgebra.mapDomainLinearEquiv_single,
      MonoidAlgebra.mapDomainLinearEquiv_single]
    change MonoidAlgebra.single (e.symm τ.1) (1 : ℤ) - MonoidAlgebra.single (e.symm 1) 1
      = MonoidAlgebra.single (e.symm τ.1) (1 : ℤ) - MonoidAlgebra.single (1 : G₁) 1
    rw [map_one e.symm]

omit [Finite G₁] [Finite G₂] in
/-- **Intertwining square for the corestriction `φ : C(γ) ↠ I_G`** (the `g` leg of
`splittingSes2`): the transport iso on `I_G` intertwines the two corestricted
surjections via `splittingModuleGroupIso`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`, `φ ↠ I_G` square)
lemma resSplittingφToAug_intertwine :
    (Rep.resFunctor e.toMonoidHom).map (splittingφToAug C₂ c₂) ≫ (splitAugIdealGroupIso e).hom
      = (splittingModuleGroupIso e C₂ c₂ C₁ φ).hom
          ≫ splittingφToAug C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) := by
  apply (cancel_mono (kernel.ι (splittingAug (G := G₁)))).1
  rw [Category.assoc, Category.assoc, ← resKernelι_intertwine,
    splittingφToAug_comp_ι, ← Category.assoc, ← Functor.map_comp,
    splittingφToAug_comp_ι]
  exact resSplittingφ_intertwine e C₂ c₂ C₁ φ

/-! ## `⊤`-restricted compatible-pair packaging (child `-5`)

The two Tate connecting maps composing into `splitDeltaSq C c ⊤ n` live over the
*restricted* short complexes `restrictedShortComplex splittingSesⱼ ⊤`, i.e. over
the group `↥(⊤ : Subgroup Gᵢ)`.  To intertwine `splitDeltaSq C₁ c₁ ⊤ n` with
`splitDeltaSq C₂ c₂ ⊤ n` a downstream task calls
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality` once per SES,
with the group iso `splittingTopEquiv e : ↥(⊤ : Subgroup G₁) ≃* ↥(⊤ : Subgroup G₂)`.

This section exposes:
* `splittingTopEquiv e` — `Subgroup.topEquiv` conjugated by `e`;
* `resTopSwapIso` / `resTopRelabel` — transport of a full-group relabel iso
  `Rep.res e A₂ ≅ A₁` to the `⊤`-restricted form
  `Rep.res (splittingTopEquiv e) (Rep.res ⊤.subtype A₂) ≅ Rep.res ⊤.subtype A₁`;
* `resTop_intertwine` — transport of a full-group intertwining square to the
  `⊤`-restricted square consumed by `…_δ_naturality`;
* the two per-SES δ-naturality theorems `splittingSes1_top_δ_naturality`,
  `splittingSes2_top_δ_naturality` obtained by the two calls, reusing the
  sibling isos/squares.

No new mathematics is restated: everything is a mechanical `⊤`-transport of the
sibling data. -/

open TateCohomology

/-- The group isomorphism `↥(⊤ : Subgroup G₁) ≃* ↥(⊤ : Subgroup G₂)` induced by
`e`: transport along `Subgroup.topEquiv` on both sides. -/
-- blueprint.tex tn:splitting-module (`H = ⊤` relabel of the acting group)
@[implicit_reducible]
def splittingTopEquiv : ↥(⊤ : Subgroup G₁) ≃* ↥(⊤ : Subgroup G₂) :=
  (Subgroup.topEquiv (G := G₁)).trans (e.trans (Subgroup.topEquiv (G := G₂)).symm)

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
@[simp] lemma splittingTopEquiv_coe (g : ↥(⊤ : Subgroup G₁)) :
    ((splittingTopEquiv e g : G₂)) = e (g : G₁) := by
  simp [splittingTopEquiv]

variable {A₂ B₂ : Rep ℤ G₂} {A₁ B₁ : Rep ℤ G₁}

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- **The `res`/`res` transpose iso.**  Since `⊤.subtype ∘ splittingTopEquiv e =
e ∘ ⊤.subtype` on the acting groups, restricting `A₂` first to `⊤` and then
relabelling by `splittingTopEquiv e` gives the same representation as first
relabelling `A₂` along `e` and then restricting to `⊤`.  The underlying linear
map is the identity on `A₂.V`. -/
-- blueprint.tex tn:splitting-module (`⊤`-restriction commutes with `e`-relabel)
-- Transparent wrapper: `Iso.refl` between two definitionally equal restrictions.
@[implicit_reducible]
noncomputable def resTopSwapIso (A : Rep ℤ G₂) :
    Rep.res (splittingTopEquiv e).toMonoidHom (Rep.res (⊤ : Subgroup G₂).subtype A)
      ≅ Rep.res (⊤ : Subgroup G₁).subtype (Rep.res e.toMonoidHom A) :=
  -- The two representations are *definitionally* equal (both have carrier `A.V`
  -- and action `σ ↦ A.ρ (e σ.val)`), since `⊤.subtype ∘ splittingTopEquiv e =
  -- e ∘ ⊤.subtype` reduces on elements; so the transpose iso is the identity.
  Iso.refl _

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- Naturality of `resTopSwapIso` in the coefficient module. -/
lemma resTopSwapIso_naturality (f : A₂ ⟶ B₂) :
    (Rep.resFunctor (splittingTopEquiv e).toMonoidHom).map
          ((Rep.resFunctor (⊤ : Subgroup G₂).subtype).map f) ≫ (resTopSwapIso e B₂).hom
      = (resTopSwapIso e A₂).hom
          ≫ (Rep.resFunctor (⊤ : Subgroup G₁).subtype).map
              ((Rep.resFunctor e.toMonoidHom).map f) := by
  rfl

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- **`⊤`-transport of a full-group relabel iso.**  Given `ψ : Rep.res e A₂ ≅
A₁`, produce the `⊤`-restricted relabel iso `Rep.res (splittingTopEquiv e)
(Rep.res ⊤.subtype A₂) ≅ Rep.res ⊤.subtype A₁`. -/
-- blueprint.tex tn:splitting-module (`⊤`-restricted relabel iso)
-- Transparent wrapper: the iso composite `resTopSwapIso e A₂ ≪≫ (resFunctor ⊤.subtype).mapIso ψ`.
@[implicit_reducible]
noncomputable def resTopRelabel (ψ : Rep.res e.toMonoidHom A₂ ≅ A₁) :
    Rep.res (splittingTopEquiv e).toMonoidHom (Rep.res (⊤ : Subgroup G₂).subtype A₂)
      ≅ Rep.res (⊤ : Subgroup G₁).subtype A₁ :=
  resTopSwapIso e A₂ ≪≫ (Rep.resFunctor (⊤ : Subgroup G₁).subtype).mapIso ψ

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
lemma resTopRelabel_hom (ψ : Rep.res e.toMonoidHom A₂ ≅ A₁) :
    (resTopRelabel e ψ).hom
      = (resTopSwapIso e A₂).hom
          ≫ (Rep.resFunctor (⊤ : Subgroup G₁).subtype).map ψ.hom := rfl

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- **`⊤`-transport of an intertwining square.**  A full-group compatibility
square `(res e).map f ≫ ψY.hom = ψX.hom ≫ g` transports to the `⊤`-restricted
square in the exact shape consumed by
`tateCohomologyIsoOfCompatiblePair_δ_naturality`. -/
-- blueprint.tex tn:splitting-module (`⊤`-restricted compatibility square)
lemma resTop_intertwine (f : A₂ ⟶ B₂) (g : A₁ ⟶ B₁)
    (ψX : Rep.res e.toMonoidHom A₂ ≅ A₁) (ψY : Rep.res e.toMonoidHom B₂ ≅ B₁)
    (h : (Rep.resFunctor e.toMonoidHom).map f ≫ ψY.hom = ψX.hom ≫ g) :
    (Rep.resFunctor (splittingTopEquiv e).toMonoidHom).map
          ((Rep.resFunctor (⊤ : Subgroup G₂).subtype).map f) ≫ (resTopRelabel e ψY).hom
      = (resTopRelabel e ψX).hom
          ≫ (Rep.resFunctor (⊤ : Subgroup G₁).subtype).map g := by
  rw [resTopRelabel_hom, resTopRelabel_hom, ← Category.assoc, resTopSwapIso_naturality,
    Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc]

/-! ### The two per-SES δ-naturality calls -/

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **δ-naturality of the `⊤`-restricted `splittingSes1`** (`0 → I_G → ℤ[G] → ℤ → 0`)
under the group relabel `splittingTopEquiv e`, as a compatible pair with
component isos `splitAugIdealGroupIso`, `resLeftRegularRelabel`,
`resTrivialRelabel` and squares `resKernelι_intertwine`,
`resSplittingAug_intertwine`.  One of the two calls the downstream
`splitDeltaSq` intertwining needs. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1`, `⊤`-restricted δ-naturality)
theorem splittingSes1_top_δ_naturality (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
          (resTopRelabel e (resTrivialRelabel e)) n).hom
        ≫ TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2
            (splittingSes1_shortExact (G := G₁))) n
      = TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2
            (splittingSes1_shortExact (G := G₂))) n
          ≫ (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
              (resTopRelabel e (splitAugIdealGroupIso e)) (n + 1)).hom :=
  tateCohomologyIsoOfCompatiblePair_δ_naturality (splittingTopEquiv e)
    ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2 (splittingSes1_shortExact (G := G₁)))
    ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2 (splittingSes1_shortExact (G := G₂)))
    (resTopRelabel e (splitAugIdealGroupIso e))
    (resTopRelabel e (resLeftRegularRelabel e))
    (resTopRelabel e (resTrivialRelabel e))
    (resTop_intertwine e (kernel.ι (splittingAug (G := G₂))) (kernel.ι (splittingAug (G := G₁)))
      (splitAugIdealGroupIso e) (resLeftRegularRelabel e) (resKernelι_intertwine e))
    (resTop_intertwine e (splittingAug (G := G₂)) (splittingAug (G := G₁))
      (resLeftRegularRelabel e) (resTrivialRelabel e) (resSplittingAug_intertwine e))
    n

/-- **δ-naturality of the `⊤`-restricted `splittingSes2`** (`0 → C → C(γ) → I_G → 0`)
under the group relabel `splittingTopEquiv e`, as a compatible pair with
component isos `φ.symm`, `splittingModuleGroupIso`, `splitAugIdealGroupIso` and
squares `resSplittingIncl_intertwine`, `resSplittingφToAug_intertwine`.  The
second of the two calls the downstream `splitDeltaSq` intertwining needs. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`, `⊤`-restricted δ-naturality)
theorem splittingSes2_top_δ_naturality (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
          (resTopRelabel e (splitAugIdealGroupIso e)) n).hom
        ≫ TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2
            (splittingSes2_shortExact C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ))) n
      = TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2
            (splittingSes2_shortExact C₂ c₂)) n
          ≫ (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
              (resTopRelabel e φ.symm) (n + 1)).hom :=
  tateCohomologyIsoOfCompatiblePair_δ_naturality (splittingTopEquiv e)
    ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2
      (splittingSes2_shortExact C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)))
    ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2 (splittingSes2_shortExact C₂ c₂))
    (resTopRelabel e φ.symm)
    (resTopRelabel e (splittingModuleGroupIso e C₂ c₂ C₁ φ))
    (resTopRelabel e (splitAugIdealGroupIso e))
    (resTop_intertwine e (splittingIncl C₂ c₂)
      (splittingIncl C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ))
      φ.symm (splittingModuleGroupIso e C₂ c₂ C₁ φ) (resSplittingIncl_intertwine e C₂ c₂ C₁ φ))
    (resTop_intertwine e (splittingφToAug C₂ c₂)
      (splittingφToAug C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ))
      (splittingModuleGroupIso e C₂ c₂ C₁ φ) (splitAugIdealGroupIso e)
      (resSplittingφToAug_intertwine e C₂ c₂ C₁ φ))
    n

end TateCohomology
