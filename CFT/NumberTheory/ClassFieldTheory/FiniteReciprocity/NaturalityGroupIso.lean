/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# Part 6: group-iso change-of-group naturality of the norm cokernel (degree 0)

This file provides the **degree-0 half** of the group-iso change-of-group
naturality of the finite reciprocity map, needed by `class-formations-9-1-4`
(`cf: rec naturality under the layer group iso e`).

Setting: a group isomorphism `e : G₁ ≃* G₂` of finite groups, coefficient
representations `C₂ : Rep ℤ G₂`, `C₁ : Rep ℤ G₁`, and a compatible coefficient
iso `φ : C₁ ≅ Rep.res e.toMonoidHom C₂`.  (Its inverse
`φ.symm : Rep.res e.toMonoidHom C₂ ≅ C₁` is exactly the *compatible pair*
convention of `TateCohomology.groupHomologyIsoOfCompatiblePair` /
`groupCohomologyIsoOfCompatiblePair`, so we phrase the degree-0 (co)homology
transports through those isos.)

## Main results

* `tateH0Norm_naturality_groupIso` — the group-iso analogue of the same-group
  `TateCohomology.tateH0Norm_naturality` (which is stated only for
  `MonoidHom.id`): the abstract norm `N_G : H₀ → H⁰` commutes with the degree-0
  (co)homology transports `groupHomologyIsoOfCompatiblePair` /
  `groupCohomologyIsoOfCompatiblePair` along `e`.
* `cokernelNormTransport e φ : cokernel (tateH0Norm C₁) ⟶ cokernel (tateH0Norm C₂)`
  — the transport of the norm quotient `C₁ᴳ¹/N C₁ ⟶ C₂ᴳ²/N C₂`, built with
  `Limits.cokernel.map` from those two transports and the naturality square above.
* `recProjection_naturality` — the projection square
  `recProjection C₁ ≫ cokernelNormTransport e φ = q ≫ recProjection C₂`,
  where `q` is the degree-0 cohomology transport; immediate from `cokernel.π_desc`.

The degree-0 cohomology transport is exposed as
`groupCohomologyIsoOfCompatiblePair e φ.symm 0`, whose forward map is
`groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ.symm) 0`
(`groupCohomologyIsoOfCompatiblePair_hom`); the consumer bridge in
`class-formations-9-1-4` rewrites this against `recDomainTransport`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
  TateCohomology TateCohomology groupCohomology

namespace ClassFieldTheory

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNaturalityGroupIso (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
  [DecidableEq G₁] [DecidableEq G₂]
variable (e : G₁ ≃* G₂) {C₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁}
  (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Group-iso naturality of `tateH0Norm`.** The abstract norm
`N_G : H₀(G, -) → H⁰(G, -)` commutes with the degree-0 (co)homology transports
along a group isomorphism `e : G₁ ≃* G₂` (with a compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂`).  This is the group-iso analogue of the same-group
naturality `TateCohomology.tateH0Norm_naturality` (which is only for
`MonoidHom.id`).

The homology/cohomology transports are the forward maps of
`groupHomologyIsoOfCompatiblePair` / `groupCohomologyIsoOfCompatiblePair`
along `φ.symm : Rep.res e C₂ ≅ C₁`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of `N_G` under a group iso.
lemma tateH0Norm_naturality_groupIso :
    (groupHomologyIsoOfCompatiblePair e φ.symm 0).hom ≫ tateH0Norm C₂
      = tateH0Norm C₁ ≫ (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom := by
  -- Length (~65 lines): necessary — cancel the epi `H0π` and the mono `H0Iso.hom ≫ f`
  -- around the norm, push the change-of-group maps through Mathlib's `H0Iso` squares, then
  -- the cross-group norm identity `hres`. `hres` (`res_e (N_{G₂}) = N_{res C₂}`, reindexing
  -- along `e`) is the one general lemma; it is kept local as it has no other consumer here.
  -- Half of the length is explanatory comments. Strategy direct, not circular.
  -- Reduce the two transports to the ordinary functoriality maps on group
  -- (co)homology (`groupHomology.map` / `groupCohomology.map`) along the
  -- underlying `MonoidHom` `e.toMonoidHom` with coefficient map `φ.symm.inv = φ.hom`.
  rw [groupHomologyIsoOfCompatiblePair_hom, groupCohomologyIsoOfCompatiblePair_hom]
  simp only [Iso.symm_inv]
  dsimp only [tateH0Norm]
  -- Cancel the degree-0 homology quotient `H0π` (epi) on the left, and on the
  -- right the iso `H0Iso.hom` and the mono `invariants.subtype`.
  refine (cancel_epi (groupHomology.H0π C₁)).1 ?_
  -- Cancel the composite mono `H0Iso.hom ≫ shortComplexH0.f` (invariants
  -- inclusion) as a single unit, so `H0Iso.hom ≫ shortComplexH0.f` stays grouped
  -- and matches the tail of Mathlib's `map_H0Iso_hom_f`.
  have hmi1 : Mono (groupCohomology.H0Iso C₂).hom := inferInstance
  have hmi2 : Mono (groupCohomology.shortComplexH0 C₂).f := inferInstance
  have : Mono ((groupCohomology.H0Iso C₂).hom
    ≫ (groupCohomology.shortComplexH0 C₂).f) := mono_comp' hmi1 hmi2
  refine (cancel_mono ((groupCohomology.H0Iso C₂).hom
    ≫ (groupCohomology.shortComplexH0 C₂).f)).1 ?_
  -- Push the homology change-of-group map through the Mathlib naturality squares of
  -- `H0Iso` (`H0π_comp_map`, `H0π_comp_H0Iso_hom`).
  simp only [Category.assoc, groupHomology.H0π_comp_map_assoc,
    groupHomology.H0π_comp_H0Iso_hom_assoc]
  -- The `C₁` side: push the cohomology map through `H0Iso` (Mathlib's `map_H0Iso_hom_f`) and
  -- cancel `inv ≫ hom`.  Stated as a separate square because `map_H0Iso_hom_f` is stated with the
  -- two codomain spellings `(shortComplexH0 C₂).X₂` / `↧C₂` on its two sides: rewriting with it
  -- inside the goal leaves a composite no `Iso.inv_hom_id_assoc` instance matches.
  have hC₁ : (groupCohomology.H0Iso C₁).inv
        ≫ groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ.symm) 0
        ≫ (groupCohomology.H0Iso C₂).hom ≫ (groupCohomology.shortComplexH0 C₂).f
      = (groupCohomology.shortComplexH0 C₁).f
        ≫ Rep.Hom.toModuleCatHom (A := Rep.res e.symm.toMonoidHom C₁)
            (compatResSymmHom e φ.symm) :=
    (Iso.inv_comp_eq _).2 (groupCohomology.map_H0Iso_hom_f _ _)
  -- Cancel `inv ≫ hom` on the `C₂` side (`h` given explicitly: the object it starts at is
  -- `↧invariants`, the domain of `(shortComplexH0 C₂).f` only after unfolding), then fold `hC₁`.
  rw [(groupCohomology.H0Iso C₂).inv_hom_id_assoc (groupCohomology.shortComplexH0 C₂).f, hC₁]
  -- The residual square is the cross-group naturality of the concrete norm
  -- `N : A_G → Aᴳ`.  We prove it at the `Rep`-hom level (dodging the `ModuleCat ℤ`
  -- module diamond `AddCommGroup.toIntModule` vs `hV2`) and transport it through
  -- `toModuleCatHom`.  Key: the bijective reindexing `∑_{g∈G₁} ρ(e g) = ∑_{h∈G₂} ρ(h)`
  -- (this is where `e` being a `MulEquiv`, not just a hom, is essential).
  -- The restricted-coefficient norm agrees with the transported norm (proved at
  -- the `Rep`-hom / element level, where the coercion `↑(Rep.res e C₂)` carries the
  -- representation's own `ℤ`-module instance, avoiding the diamond).
  -- Underlying norms `∑_{h∈G₂} ρ(h)` (transported) and `∑_{g∈G₁} ρ(e g)` (restricted)
  -- agree by the bijective reindexing `Equiv.sum_comp e`.
  have hres : (Rep.resFunctor e.toMonoidHom).map (Rep.norm C₂).asHom
      = (Rep.norm (Rep.res e.toMonoidHom C₂)).asHom := by
    -- Pin the canonical `ℤ`-module on the restricted carrier (`.hV2`) so the
    -- `LinearMap` extensionality below does not silently pick up the
    -- `AddCommGroup.toIntModule` diamond.
    let : Module ℤ (↑(Rep.res e.toMonoidHom C₂) : Type) :=
      (Rep.res e.toMonoidHom C₂).hV2
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    change Representation.norm C₂.ρ = Representation.norm (Rep.res e.toMonoidHom C₂).ρ
    rw [Rep.res_obj_ρ]
    simp only [Representation.norm, MonoidHom.comp_apply]
    exact (Equiv.sum_comp e.toEquiv (fun h => C₂.ρ h)).symm
  -- …so the square is the same-group naturality of `Rep.norm` for the `G₁`-hom
  -- `φ.hom : C₁ ⟶ Res_e C₂`.
  have hrep : φ.hom ≫ (Rep.resFunctor e.toMonoidHom).map (Rep.norm C₂).asHom
      = (Rep.norm C₁).asHom ≫ φ.hom := by
    rw [hres]; exact Rep.norm_comm φ.hom
  exact congrArg Rep.Hom.toModuleCatHom hrep

/-- **Transport of the norm quotient under a group iso.**  The map
`C₁ᴳ¹/N_{G₁} C₁ ⟶ C₂ᴳ²/N_{G₂} C₂` induced by `e` and the compatible coefficient
iso `φ`, built with `Limits.cokernel.map` from the degree-0 (co)homology
transports and the naturality square `tateH0Norm_naturality_groupIso`. -/
-- blueprint.tex def:finrec-rec (transport of `Cᴳ/N_G C` under a group iso)
@[implicit_reducible] noncomputable def cokernelNormTransport :
    cokernel (tateH0Norm C₁) ⟶ cokernel (tateH0Norm C₂) :=
  cokernel.map (f := tateH0Norm C₁) (tateH0Norm C₂)
    (groupHomologyIsoOfCompatiblePair e φ.symm 0).hom
    (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom
    (tateH0Norm_naturality_groupIso e φ).symm

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Naturality of the reciprocity projection under a group iso.**  The
cokernel projection `recProjection = π : Cᴳ ↠ Cᴳ/N_G C` intertwines the degree-0
cohomology transport `q = (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom`
with the norm-quotient transport `cokernelNormTransport e φ`.  Immediate from
`cokernel.π_desc` once `cokernelNormTransport` is defined via `cokernel.map`. -/
-- blueprint.tex def:finrec-rec (naturality of `π` under a group iso)
theorem recProjection_naturality :
    recProjection C₁ ≫ cokernelNormTransport e φ
      = (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom ≫ recProjection C₂ := by
  simp only [recProjection, cokernelNormTransport]
  rw [cokernel.π_desc]

/-! ## Group-iso relabel-invariance of `tnTargetDual` (`class-formations-9-1-4-2-4`)

`tnTargetDual : (Ĥ²(G,ℤ))ᵛ ≅ Gᵃᵇ` is the target-end factor of `rho`
(`NakayamaMap.lean`).  It is the factor where `Group.Abelianization.map e` enters, so it
is the crux of the group-iso naturality of `rho`.  We first package the three
shared relabel maps (`abMapModule`, `tateZDualGroupIso`, `charModuleTateZMap` —
also used by `class-formations-9-1-4-2-3`/`-2-5`), then state and prove the
naturality square. -/

/-- **Group.Abelianization relabel as a `ℤ`-linear `ModuleCat` hom.**  Packages
`Group.Abelianization.map e.toMonoidHom` (via `TateCohomology.abMap`) as a `ModuleCat ℤ`
morphism `Additive (Ab G₁) ⟶ Additive (Ab G₂)`; the `Gᵃᵇ`-end edge of the
`tnTargetDual` naturality square. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20): abelianization relabel under a group iso.
-- `@[implicit_reducible]`: transparent wrapper, `TateCohomology.abMap e.toMonoidHom`
-- (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def abMapModule (e : G₁ ≃* G₂) :
    ModuleCat.of ℤ (Additive (Group.Abelianization G₁)) ⟶
      ModuleCat.of ℤ (Additive (Group.Abelianization G₂)) :=
  TateCohomology.abMap e.toMonoidHom

/-- **Group-iso relabel of `Ĥⁿ(G,ℤ)`** (trivial `ℤ` coefficients).  The compatible
coefficient iso is the canonical `TateCohomology.resTrivialIso e : res e (ℤ) ≅ ℤ`, so
this is `TateCohomology.tateCohomologyIsoOfCompatiblePair e (resTrivialIso e) n`,
an iso `Ĥⁿ(G₂,ℤ) ≅ Ĥⁿ(G₁,ℤ)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18): group-iso relabel of Ĥⁿ(-,ℤ).
@[implicit_reducible] noncomputable def tateZDualGroupIso (e : G₁ ≃* G₂) (n : ℤ) :
    tateCohomology (Zrep (G := G₂)) n ≅
      tateCohomology (Zrep (G := G₁)) n :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair e (TateCohomology.resTrivialIso e) n

/-- **Pontryagin-dual functoriality of the `Ĥⁿ(G,ℤ)` relabel.**  The
`CharacterModule.dual` of `(tateZDualGroupIso e n).hom` (contravariant on the
relabel iso `Ĥⁿ(G₂,ℤ) ≅ Ĥⁿ(G₁,ℤ)`, hence covariant `CM(Ĥⁿ(G₁,ℤ)) → CM(Ĥⁿ(G₂,ℤ))`),
packaged as a `ModuleCat ℤ` hom; the `(Ĥⁿ(G,ℤ))ᵛ`-end edge of the square. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20): dual of the Ĥ²(-,ℤ) relabel.
noncomputable def charModuleTateZMap (e : G₁ ≃* G₂) (n : ℤ) :
    ModuleCat.of ℤ (CharacterModule (tateCohomology (Zrep (G := G₁)) n)) ⟶
      ModuleCat.of ℤ (CharacterModule (tateCohomology (Zrep (G := G₂)) n)) :=
  ModuleCat.ofHom (CharacterModule.dual (tateZDualGroupIso e n).hom.hom)

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- Value of `charModuleTateZMap`: the dual relabel precomposes a character of `Ĥⁿ(G₁,ℤ)` with
the relabel iso `Ĥⁿ(G₂,ℤ) ≅ Ĥⁿ(G₁,ℤ)`.  The interface consumers rewrite with instead of
unfolding `charModuleTateZMap`. -/
lemma charModuleTateZMap_hom_apply (e : G₁ ≃* G₂) (n : ℤ)
    (χ : CharacterModule (tateCohomology (Zrep (G := G₁)) n))
    (β : tateCohomology (Zrep (G := G₂)) n) :
    (charModuleTateZMap e n).hom χ β = χ ((tateZDualGroupIso e n).hom.hom β) :=
  rfl

/-- The degree-`2` Tate–group comparison iso on trivial `ℤ`-coefficients, as a
`ℤ`-linear equivalence `Ĥ²(K, ℤ) ≃ₗ H²(K, ℤ)` (local copy of the `compZ` used in
`Naturality.lean`). -/
@[implicit_reducible] private noncomputable def compZ (K : Type) [Group K] [Finite K] :
    tateCohomology (Zrep (G := K)) 2 ≃ₗ[ℤ]
      groupCohomology (Zrep (G := K)) 2 :=
  (tateCohomologyIsoGroupCohomology (Zrep (G := K)) 2).toLinearEquiv

/-- `eqToIso` on `ModuleCat ℤ` is the identity on elements (local copy). -/
private theorem eqToIso_hom_apply {A : Type} [AddCommGroup A] {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).hom) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

/-- Unfolding of `tnTargetDual` as a `ℤ`-linear equiv: on a character `w` of
`Ĥ²(K, ℤ)` it is `hTwoZDualIsoAbelianization` applied to `w ∘ (compZ K).symm`. -/
private theorem tnTargetDual_toLinearEquiv_apply (K : Type) [Group K] [Finite K]
    (w : CharacterModule (tateCohomology (Zrep (G := K)) 2)) :
    (tnTargetDual (G := K)).toLinearEquiv w
      = (hTwoZDualIsoAbelianization K).toLinearEquiv
          (CharacterModule.dual (compZ K).symm.toLinearMap w) := by
  rw [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
  simp only [tnTargetDual, CategoryTheory.Iso.trans_hom]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    eqToIso_hom_apply, eqToIso_hom_apply]
  rfl

/-- Unfolding of `tnTargetDual` as a `ℤ`-linear (ModuleCat) map. -/
private theorem tnTargetDual_hom_apply (K : Type) [Group K] [Finite K]
    (w : CharacterModule (tateCohomology (Zrep (G := K)) 2)) :
    (tnTargetDual (G := K)).hom w
      = (hTwoZDualIsoAbelianization K).hom
          (CharacterModule.dual (compZ K).symm.toLinearMap w) := by
  rw [← CategoryTheory.Iso.toLinearEquiv_apply, tnTargetDual_toLinearEquiv_apply,
    CategoryTheory.Iso.toLinearEquiv_apply]

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Group-iso relabel-invariance of `tnTargetDual`.**  The target-end iso
`(Ĥ²(G,ℤ))ᵛ ≅ Gᵃᵇ` intertwines the Pontryagin-dual relabel `charModuleTateZMap e 2`
with the abelianization relabel `abMapModule e`.  This is the crux factor of the
group-iso naturality of the Nakayama map `rho` (assembled in
`class-formations-9-1-4-2-5`): it factors through the naturality of
`hTwoZDualIsoAbelianization` (`TateCohomology.hTwoZDualIsoAbelianization_naturality`)
and of `tateCohomologyIsoGroupCohomology`
(`TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`),
dualised through `CharacterModule.congr`/`dual`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20): naturality of tnTargetDual under a group iso.
theorem tnTargetDual_naturality (e : G₁ ≃* G₂) :
    charModuleTateZMap e 2 ≫ (tnTargetDual (G := G₂)).hom
      = (tnTargetDual (G := G₁)).hom ≫ abMapModule e := by
  -- Length (~45 lines): necessary — the square is assembled from two Foundations naturality
  -- lemmas (`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`,
  -- `hTwoZDualIsoAbelianization_naturality`) evaluated pointwise; `hpt` is their glue. No
  -- construction issue left (`compZ`, `tateZDualGroupIso` tagged). Not circular.
  -- The Ĥ²-relabel map, and the identity-on-ℤ coefficient morphism agreement.
  have hcoh : (TateCohomology.resTrivialIso e).hom
      = TateCohomology.trivialResHom e.toMonoidHom ℤ := by
    apply Rep.hom_ext; rfl
  -- The middle comparison-dual square, element-wise.
  have hcomp := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    e (TateCohomology.resTrivialIso (k := ℤ) e) 2
  simp only [Nat.cast_ofNat] at hcomp
  have hpt : ∀ y : groupCohomology (Zrep (G := G₂)) 2,
      (tateZDualGroupIso e 2).hom.hom ((compZ G₂).symm y)
        = (compZ G₁).symm ((TateCohomology.hTwoZInduced e.toMonoidHom).hom y) := by
    intro y
    have hy := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ((compZ G₂).symm y)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy
    -- Cancel `compZ G₂` on the right argument.
    have hG2 : (tateCohomologyIsoGroupCohomology (Zrep (G := G₂)) 2).hom.hom
        ((compZ G₂).symm y) = y := by
      change (compZ G₂) ((compZ G₂).symm y) = y
      rw [LinearEquiv.apply_symm_apply]
    rw [hG2, hcoh] at hy
    -- hy : compZ G₁ (t ((compZ G₂).symm y)) = (hTwoZInduced e).hom y
    apply (compZ G₁).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  -- Assemble the naturality square element-wise.
  -- `ext w : 2` (hom ext, then linear-map ext): an unbounded `ext` keeps applying the
  -- `Additive`/`Group.Abelianization` ext lemmas to the codomain and blows the recursion depth.
  ext w : 2
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  rw [charModuleTateZMap, ModuleCat.ofHom_apply, tnTargetDual_hom_apply,
    tnTargetDual_hom_apply, abMapModule, TateCohomology.abMap, ModuleCat.ofHom_apply]
  -- The abelianization square, element-wise at `z = dual (compZ G₁).symm w`.
  have habel := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (TateCohomology.hTwoZDualIsoAbelianization_naturality (A := G₁) (B := G₂) e.toMonoidHom))
    (CharacterModule.dual (compZ G₁).symm.toLinearMap w)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, TateCohomology.abMap,
    TateCohomology.charDualInduced, ModuleCat.hom_ofHom] at habel
  rw [habel]
  -- Reduce to the inner comparison-dual identity `hkey`.
  refine congrArg (fun z => (hTwoZDualIsoAbelianization G₂).hom z) ?_
  -- hkey: the two duals agree.
  apply CharacterModule.ext
  intro y
  simp only [CharacterModule.dual_apply]
  exact congrArg (⇑w) (hpt y)

/-- **Group-iso relabel of `Ĥ⁰`, oriented `C₁ → C₂`.**  The degree-`n` Tate
cohomology isomorphism induced by the compatible pair `(e, φ)`, oriented in the
same direction as `cokernelNormTransport e φ` (i.e. `C₁ ⟶ C₂`).  It is the
inverse of the compatible-pair Tate iso
`TateCohomology.tateCohomologyIsoOfCompatiblePair e φ.symm n` (whose native
orientation is `C₂ ⟶ C₁`). -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def tateCohomologyGroupIso (n : ℤ) :
    tateCohomology C₁ n ≅ tateCohomology C₂ n :=
  (tateCohomologyIsoOfCompatiblePair e φ.symm n).symm

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- The forward map of `tateCohomologyGroupIso` is the inverse of the compatible-pair Tate iso
(API lemma: consumers rewrite with it instead of unfolding the definition). -/
lemma tateCohomologyGroupIso_hom (n : ℤ) :
    (tateCohomologyGroupIso e φ n).hom = (tateCohomologyIsoOfCompatiblePair e φ.symm n).inv :=
  rfl

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:inf-res (Prop. 1.29)
/-- **Group-cohomology functoriality: `relabelH0` folded with the coefficient iso
is the inverse of `groupCohomologyIsoOfCompatiblePair`.**  For a group iso
`e : G₁ ≃* G₂` and compatible coefficient iso `φ : C₁ ≅ Rep.res e C₂`, the
composite of the degree-`0` group relabeling `relabelH0 e C₂ : H⁰(G₂,C₂) → H⁰(G₁, Res C₂)`
(functoriality along `e.toMonoidHom` with identity coefficient) with the
same-group coefficient map `H⁰(cochainsMap id φ.symm.hom) : H⁰(G₁, Res C₂) → H⁰(G₁, C₁)`
is exactly the *inverse* of the compatible-pair cohomology iso
`groupCohomologyIsoOfCompatiblePair e φ.symm 0`, whose forward map is
`groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ.symm) 0`.

This is a pure group-cohomology functoriality identity: composing the `e`-relabel
with the coefficient map, and composing with the forward map, folds (via
`groupCohomology.map_comp` / `cochainsMap_comp`) into `groupCohomology.map` along
`e.symm ∘ e = id` and `e ∘ e.symm = id` with coefficient composites reducing to
the identity, hence identities. -/
lemma relabelH0_comp_cochainsMap_eq_groupCohomologyIso_inv :
    relabelH0 e C₂ ≫ groupCohomology.map (MonoidHom.id G₁) φ.symm.hom 0
      = (groupCohomologyIsoOfCompatiblePair e φ.symm 0).inv := by
  -- Step h1: fold the `e`-relabel with the identity-group coefficient map into a
  -- single functoriality map `map e.toMonoidHom φ.symm.hom 0` (group-cohomology
  -- functoriality along `e.toMonoidHom.comp id = e.toMonoidHom`).
  have h1 : relabelH0 e C₂ ≫ groupCohomology.map (MonoidHom.id G₁) φ.symm.hom 0
      = groupCohomology.map e.toMonoidHom φ.symm.hom 0 := by
    rw [relabelH0, ← groupCohomology.map_comp]
    have hf : e.toMonoidHom.comp (MonoidHom.id G₁) = e.toMonoidHom := MonoidHom.comp_id _
    rw [groupCohomology.congr hf (fun f φ => groupCohomology.map f φ 0)]
    -- `e.toMonoidHom.comp id = e.toMonoidHom` and the coefficient composite
    -- `(resFunctor id).map (𝟙 _) ≫ φ.symm.hom` reduce definitionally to `φ.symm.hom`.
    congr 1
  rw [h1]
  -- Step hhom: `map e.toMonoidHom φ.symm.hom 0` is the inverse of `gIso`.
  refine (Iso.hom_comp_eq_id (groupCohomologyIsoOfCompatiblePair e φ.symm 0)).mp ?_
  rw [groupCohomologyIsoOfCompatiblePair_hom, ← groupCohomology.map_comp]
  have hf : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ := by
    ext g; simp
  rw [groupCohomology.congr hf (fun f φ => groupCohomology.map f φ 0), res_transport]
  -- The transported coefficient `eqToHom ≫ (res-map compat) ≫ φ.symm.hom` is the
  -- identity on `C₁`: `eqToHom` is identity on carriers, `compat = φ.hom`,
  -- `φ.symm.hom = φ.inv`, so the underlying composite is `φ.inv ∘ φ.hom = id`.
  -- Ascribe `𝟙 C₁` to the domain `Rep.res id C₁` so both `.hom`s share the same
  -- `IntertwiningMap` source rep and `toLinearMap_injective` applies cleanly.
  have hc : (eqToHom (show Rep.res (MonoidHom.id G₁) C₁
            = Rep.res (e.symm.toMonoidHom.comp e.toMonoidHom) C₁ by rw [hf]))
        ≫ ((Rep.resFunctor e.toMonoidHom).map (compatResSymmHom e φ.symm) ≫ φ.symm.hom)
      = (𝟙 C₁ : Rep.res (MonoidHom.id G₁) C₁ ⟶ C₁) := by
    let : Module ℤ (↑(Rep.res (MonoidHom.id G₁) C₁) : Type) :=
      (Rep.res (MonoidHom.id G₁) C₁).hV2
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    ext v
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Iso.symm_hom,
      Representation.IntertwiningMap.toLinearMap_apply]
    rw [hom_eqToHom_res_apply]
    exact Iso.hom_inv_id_apply φ v
  rw [hc, groupCohomology.map_id]

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Group-iso naturality of the tying surjection `tateH0ToTateZero`.**  The
degree-`0` surjection `H⁰(G, -) ↠ Ĥ⁰(G, -)` intertwines the degree-`0`
cohomology transport `groupCohomologyIsoOfCompatiblePair e φ.symm 0` with the
group-iso relabel `tateCohomologyGroupIso e φ 0` of `Ĥ⁰`.  This is the group-iso
analogue of the same-group `TateCohomology.tateH0ToTateZero_naturality`
(`MonoidHom.id`) and the coefficient-carrying refinement of
`TateCohomology.tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero`
(identity coefficient). -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:conj (Prop. 1.18)
lemma tateH0ToTateZero_naturality_groupIso :
    (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom ≫ tateH0ToTateZero C₂
      = tateH0ToTateZero C₁ ≫ (tateCohomologyGroupIso e φ 0).hom := by
  -- Rewrite the target's `Ĥ⁰` relabel as the inverse of the compatible-pair Tate iso.
  rw [tateCohomologyGroupIso, Iso.symm_hom, Iso.eq_comp_inv, Category.assoc]
  -- Decompose the compatible-pair Tate iso (degree 0) as the identity-coefficient relabel
  -- followed by the coefficient map: the coefficient-naturality square of
  -- `tateCohomologyIsoOfCompatiblePair` for the pair `(𝟙 C₂, φ.symm.hom)`.
  have hdec : (tateCohomologyIsoOfCompatiblePair e φ.symm 0).hom
      = (tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.res e.toMonoidHom C₂)) 0).hom
        ≫ (tateCohomologyFunctor 0).map φ.symm.hom := by
    have h := tateCohomologyIsoOfCompatiblePair_naturality e
      (Iso.refl (Rep.res e.toMonoidHom C₂)) φ.symm (𝟙 C₂) φ.symm.hom
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.refl_hom, Category.id_comp]) 0
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [hdec]
  -- Fold the identity-coefficient relabel via the existing degree-0 lemma.
  rw [reassoc_of% (tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e C₂)]
  -- Push `tateH0ToTateZero (Res C₂)` past the coefficient map via same-group naturality.
  have hnat : tateH0ToTateZero (Rep.res e.toMonoidHom C₂)
        ≫ (tateCohomologyFunctor 0).map φ.symm.hom
      = groupCohomology.map (MonoidHom.id G₁) φ.symm.hom 0
        ≫ tateH0ToTateZero C₁ :=
    (tateH0ToTateZero_naturality φ.symm.hom).symm
  rw [hnat]
  -- Fold `relabelH0 ≫ (cohom map)` into `gIso.inv` (group-cohomology functoriality),
  -- then cancel `gIso.hom ≫ gIso.inv`.
  simp only [reassoc_of% (relabelH0_comp_cochainsMap_eq_groupCohomologyIso_inv e φ),
    Iso.hom_inv_id_assoc]

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Group-iso naturality of `tateCohomologyIsoNormQuotient` (degree 0).**  The
degree-`0` Tate identification `Ĥ⁰(G, -) ≅ (-)ᴳ / N_G(-)` intertwines the
group-iso relabel `tateCohomologyGroupIso e φ 0` of `Ĥ⁰` with the norm-quotient
transport `cokernelNormTransport e φ`.  This is the norm-quotient-description
factor of the group-iso Nakayama-map naturality (`class-formations-9-1-4-2`).

Proof: cancel the epi `tateH0ToTateZero C₁`; then
`tateH0ToTateZero A ≫ (tateCohomologyIsoNormQuotient A).hom = cokernel.π`
collapses both `Ĥ⁰`-identifications to the cokernel projections, reducing the
square to `recProjection_naturality` (the `cokernel.map` naturality of the norm
quotient) together with the tying-map naturality
`tateH0ToTateZero_naturality_groupIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); def:finrec-rec
theorem tateCohomologyIsoNormQuotient_naturality_groupIso :
    (TateCohomology.tateCohomologyIsoNormQuotient C₁).hom ≫ cokernelNormTransport e φ
      = (tateCohomologyGroupIso e φ 0).hom
          ≫ (TateCohomology.tateCohomologyIsoNormQuotient C₂).hom := by
  have : Epi (tateH0ToTateZero C₁) := (tateTyingExactRight C₁).2
  refine (cancel_epi (tateH0ToTateZero C₁)).1 ?_
  have hπ₁ : tateH0ToTateZero C₁ ≫ (tateCohomologyIsoNormQuotient C₁).hom
      = cokernel.π (tateH0Norm C₁) := by
    rw [tateH0ToTateZero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hπ₂ : tateH0ToTateZero C₂ ≫ (tateCohomologyIsoNormQuotient C₂).hom
      = cokernel.π (tateH0Norm C₂) := by
    rw [tateH0ToTateZero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hπ₁, ← Category.assoc,
    ← tateH0ToTateZero_naturality_groupIso, Category.assoc, hπ₂]
  exact recProjection_naturality e φ

/-! ## Group-iso relabel-invariance of `tateZeroEvalIso`

(`class-formations-9-1-4-2-2`) -/

section TateZeroEval

variable (e : G₁ ≃* G₂) {C₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁}

/-- **Compatible-pair coefficient iso on the internal-hom coefficient.**  For a
group isomorphism `e : G₁ ≃* G₂` and a compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂`, the induced compatible-pair iso on the internal-hom
coefficient `Hom(ℤ, -) = Rep.ihom Zrep`:
    `(Rep.ihom Zrep).obj C₁ ≅ Rep.res e ((Rep.ihom Zrep).obj C₂)`.

Since `evalZC : Hom(ℤ, -) ≅ id` (`MonoidalClosed.unitIsoSelf`) is a natural iso
of coefficient functors, applying `Hom(ℤ, -)` to `φ` and transporting through
`Rep.res` is canonically identified — through `evalZC` on each side — with `φ`
itself conjugated by the two evaluation isos.  We phrase `ihomRes` through that
identification, so it is *the* internal-hom relabel expressed via the unit iso;
by construction the evaluation square (`hcomp` below) commutes definitionally. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): internal-hom relabel via evalZC
@[implicit_reducible] noncomputable def ihomRes (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    (Rep.ihom (Zrep (G := G₁))).obj C₁ ≅
      Rep.res e.toMonoidHom ((Rep.ihom (Zrep (G := G₂))).obj C₂) :=
  evalZC C₁ ≪≫ φ ≪≫ (Rep.resFunctor e.toMonoidHom).mapIso (evalZC C₂).symm

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Group-iso relabel-invariance of `tateZeroEvalIso`.**  The first factor of
`rho`, `tateZeroEvalIso C := (tateCohomologyFunctor 0).mapIso (evalZC C)`
(`Ĥ⁰(G, Hom(ℤ,C)) ≅ Ĥ⁰(G, C)`), commutes with the degree-0 Tate group-iso
relabel `tateCohomologyIsoOfCompatiblePair` along `e`: the coefficient functor
`Hom(ℤ, -)` applied to `evalZC`, relabelled by `ihomRes φ`, matches `evalZC`
relabelled by `φ`.  The square is the coefficient-module naturality
`TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality` at the natural
transformation `evalZC`.  Consumed by `class-formations-9-1-4-2-5`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); thm:finrec-nakayama-map (factor 1)
lemma tateZeroEvalIso_naturality_groupIso (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    (tateZeroEvalIso C₂).hom ≫ (tateCohomologyIsoOfCompatiblePair e φ.symm 0).hom
      = (tateCohomologyIsoOfCompatiblePair e (ihomRes e φ).symm 0).hom
          ≫ (tateZeroEvalIso C₁).hom := by
  -- The evaluation square: `res(evalZC C₂) ≫ φ.symm = (ihomRes φ).symm ≫ evalZC C₁`.
  have hcomp :
      (Rep.resFunctor e.toMonoidHom).map (evalZC C₂).hom ≫ φ.symm.hom
        = (ihomRes e φ).symm.hom ≫ (evalZC C₁).hom := by
    simp only [ihomRes, Iso.trans_symm, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
    (ihomRes e φ).symm φ.symm (evalZC C₂).hom (evalZC C₁).hom hcomp 0
  simpa only [tateZeroEvalIso, Functor.mapIso_hom] using hnat

end TateZeroEval

/-! ## Shared `Zrep`/dual coefficient relabels for `tnZeroDual`

Greenfield coefficient isos shared by the `tnZeroDual`/`tateZeroEvalIso`
group-iso naturality children (`class-formations-9-1-4-2-3-2`, `-2-3-3`,
`-2-3-4`).  No proofs of naturality here — only faithful definitions of the
coefficient isos and their packaged Tate relabels. -/

section ZrepDual

variable (e : G₁ ≃* G₂)

/-- **The trivial `ℤ`-representation is `e`-invariant.**  For a group iso
`e : G₁ ≃* G₂`, the trivial rep `Zrep = Rep.trivial ℤ G ℤ` satisfies
`Zrep (G := G₁) ≅ Rep.res e.toMonoidHom (Zrep (G := G₂))`: both sides act
trivially on `ℤ`, so the canonical iso is the identity on `ℤ`.

This is the coefficient compatible pair used to relabel the `Zrep`-coefficient
Tate cohomology `Ĥⁱ(G, ℤ)` along `e`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `ℤ` is a canonically `e`-invariant coefficient
@[implicit_reducible] noncomputable def zrepCompatIso :
    Zrep (G := G₁) ≅ Rep.res e.toMonoidHom (Zrep (G := G₂)) :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl ℤ ℤ) (fun g => by
    -- both `Zrep (G := G₁)` and the restricted `Zrep (G := G₂)` act trivially
    ext
    simp)

-- NOTE (merge resolution): `tateZDualGroupIso` for `Zrep`-coefficient Tate
-- cohomology is defined once above (via `TateCohomology.resTrivialIso`) in the
-- `tnTargetDual` relabel block; the previously duplicated `zrepCompatIso`-based
-- copy here was removed to avoid a re-declaration.  `zrepCompatIso` is kept as
-- the faithful `e`-invariance witness for the trivial `ℤ` coefficient.

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Post-composition of a `cupCoeff` by a tensor of coefficient maps** collapses
into the `cupCoeff` of the composites: `cupCoeff φ fA fB ≫ (gA ⊗ gB)
= cupCoeff φ (fA ≫ gA) (fB ≫ gB)`.  Both sides are `TensorProduct.map` of the
underlying linear maps, so this is immediate on pure tensors.  Used to fold the
`evalZC ⊗ 𝟙` factor of `evalPairing_zrep_eq` into the coefficient slot of the
`cupCoeff` square, avoiding any element-level access to the internal-hom carrier. -/
lemma cupCoeff_comp_tensorHom {A B : Rep ℤ G₂} {A' B' A'' B'' : Rep ℤ G₁}
    (fA : (Rep.resFunctor e.toMonoidHom).obj A ⟶ A')
    (fB : (Rep.resFunctor e.toMonoidHom).obj B ⟶ B')
    (gA : A' ⟶ A'') (gB : B' ⟶ B'') :
    groupCohomology.cupCoeff e.toMonoidHom A B A' B' fA fB ≫ MonoidalCategory.tensorHom gA gB
      = groupCohomology.cupCoeff e.toMonoidHom A B A'' B'' (fA ≫ gA) (fB ≫ gB) :=
  -- General (`k`-polymorphic) proof lives in `groupCohomology.ChangeOfGroup`, where the
  -- restricted-tensor carrier carries no `ℤ`-module diamond; specialise to `k = ℤ`.
  groupCohomology.cupCoeff_comp_tensorHom e.toMonoidHom A B A' B' A'' B'' fA fB gA gB

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Pre-composition of a `cupCoeff` by the restriction of a tensor of coefficient
maps**: `res(gA ⊗ gB) ≫ cupCoeff φ ψA ψB
= cupCoeff φ (res gA ≫ ψA) (res gB ≫ ψB)`.  Dual to `cupCoeff_comp_tensorHom`,
used to fold the restricted `evalZC ⊗ 𝟙` factor on the `res`-side of the square. -/
lemma res_map_tensorHom_comp_cupCoeff {A B A2 B2 : Rep ℤ G₂} {A' B' : Rep ℤ G₁}
    (gA : A ⟶ A2) (gB : B ⟶ B2)
    (ψA : (Rep.resFunctor e.toMonoidHom).obj A2 ⟶ A')
    (ψB : (Rep.resFunctor e.toMonoidHom).obj B2 ⟶ B') :
    (Rep.resFunctor e.toMonoidHom).map (MonoidalCategory.tensorHom gA gB)
        ≫ groupCohomology.cupCoeff e.toMonoidHom A2 B2 A' B' ψA ψB
      = groupCohomology.cupCoeff e.toMonoidHom A B A' B'
          ((Rep.resFunctor e.toMonoidHom).map gA ≫ ψA)
          ((Rep.resFunctor e.toMonoidHom).map gB ≫ ψB) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  dsimp only
  rw [Rep.hom_comp_toLinearMap, groupCohomology.cupCoeff_hom_toLinearMap,
    groupCohomology.cupCoeff_hom_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_tensor, Rep.hom_comp_toLinearMap,
    Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.resMap_hom_toLinearMap,
    TensorProduct.map_comp]

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Trivial-pairing (right-unitor) group-iso square** feeding
`evalPairing_compatiblePair_groupIso`.  The internal-hom-free residue of the
evaluation-pairing square after the `evalZC ⊗ 𝟙` factor has been folded away:
`cupCoeff φ φC φB ≫ trivPairing C₁ = res(trivPairing C₂) ≫ φC`.  On a pure
tensor `c ⊗ n` both sides are `n • φ.symm c`, since `trivPairing = (ρ_ ·).hom`
(underlying `TensorProduct.rid`, `x ⊗ n ↦ n • x`) and `φB` is the identity on
`ℤ`.  No internal-hom carriers occur, only `C₂`, `Zrep`, `C₁`. -/
-- blueprint.tex thm:finrec-nakayama-map (right-unitor residue of the evalPairing square)
lemma cupCoeff_trivPairing_groupIso (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    groupCohomology.cupCoeff e.toMonoidHom C₂ (Zrep (G := G₂)) C₁ (Zrep (G := G₁))
        φ.symm.hom (zrepCompatIso e).symm.hom
      ≫ trivPairing C₁
     = (Rep.resFunctor e.toMonoidHom).map (trivPairing C₂) ≫ φ.symm.hom := by
  -- Pin the `Rep`-carried `ℤ`-modules (`.hV2`) on the two tensor factors `↑C₂`
  -- and `↑Zrep` as local (highest-priority) instances, so `TensorProduct.ext'`
  -- below does not synthesize the `AddCommGroup.toIntModule` diamond copy that
  -- fails to be defeq to the module the tensor `res(C₂ ⊗ Zrep)` was built from.
  let : Module ℤ (↑C₂ : Type) := C₂.hV2
  let : Module ℤ (↑C₁ : Type) := C₁.hV2
  let : Module ℤ (↑(Zrep (G := G₂)) : Type) := (Zrep (G := G₂)).hV2
  let : Module ℤ
      (↑((Rep.resFunctor e.toMonoidHom).obj
          (MonoidalCategory.tensorObj C₂ (Zrep (G := G₂)))) : Type) :=
    ((Rep.resFunctor e.toMonoidHom).obj
      (MonoidalCategory.tensorObj C₂ (Zrep (G := G₂)))).hV2
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun c n => ?_)
  -- Both sides evaluate to `n • φ.inv c` on the pure tensor `c ⊗ n`: `cupCoeff`
  -- applies the two coefficient maps factorwise, `trivPairing = (ρ_ ·).hom` is the
  -- right unitor `Representation.TensorProduct.rid` (`x ⊗ m ↦ m • x`), and the `Zrep`
  -- coefficient map `(zrepCompatIso e).symm.hom` is the identity on `ℤ`.
  simp only [MulEquiv.toMonoidHom_eq_coe, Rep.tensor_V, Rep.tensor_ρ, zrepCompatIso,
    Representation.Equiv.mk, LinearEquiv.refl_toLinearMap, LinearEquiv.invFun_eq_symm,
    LinearEquiv.refl_symm, Iso.symm_hom, Rep.mkIso_inv, Representation.Equiv.symm,
    LinearEquiv.symm_mk, LinearMap.id_coe, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.mk_coe',
    trivPairing, Rep.hom_comp, Rep.hom_hom_rightUnitor,
    Representation.IntertwiningMap.comp_toLinearMap, Representation.TensorProduct.toLinearMap_rid,
    LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap, LinearEquiv.coe_coe,
    Rep.resMap_hom_toLinearMap]
  rw [← Representation.IntertwiningMap.coe_toLinearMap, groupCohomology.cupCoeff_hom_tmul]
  simp only [Representation.IntertwiningMap.coe_toLinearMap, ConcreteCategory.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.refl_apply, TensorProduct.rid_tmul]
  exact ((Rep.Hom.hom φ.symm.hom).toLinearMap.map_smul n c).symm

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **finrec-9-1-4-2-3-2-1 — group-iso compatibility of the evaluation pairing.**
The `cupCoeff` square feeding `groupCohomology.tateCup_compatiblePair` at `A = Zrep`:
the Tate–Nakayama evaluation pairing `evalPairing Zrep C : Hom(ℤ,C) ⊗ ℤ ⟶ C` is
compatible with the change-of-group relabel `e : G₁ ≃* G₂` and the shared
coefficient isos `φA := (ihomRes e φ).symm`, `φB := (zrepCompatIso e).symm`,
`φC := φ.symm`.  This is exactly the `hφ` hypothesis of
`groupCohomology.tateCup_compatiblePair` at `A = Zrep`, `i = 0`, consumed by
`class-formations-9-1-4-2-3-2-2`.

Mathematical content (fully determined; proof deferred, see task notes): on a
pure tensor `f ⊗ₜ a` both sides equal `φ.symm (f a)`, because `φB` is the identity
on `ℤ` and the internal-hom relabel `φA` acts as `φ.symm ∘ (-)` — the latter
checked at the generator `1` through the `ihomRes`/`evalZC` square
(`res(evalZC C₂) ≫ φ.symm = φA ≫ evalZC C₁`, immediate from the definition of
`ihomRes`) together with the eval-at-`1` formula for `evalZC`
(`evalZC = λ⁻¹ ≫ ihom.ev`, so `evalZC C g = g 1`, as in `evalPairing_zrep_eq`). -/
-- blueprint.tex thm:finrec-nakayama-map (evalPairing compatibility feeding tateCup_compatiblePair)
lemma evalPairing_compatiblePair_groupIso (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    groupCohomology.cupCoeff e.toMonoidHom ((Rep.ihom (Zrep (G := G₂))).obj C₂) (Zrep (G := G₂))
        ((Rep.ihom (Zrep (G := G₁))).obj C₁) (Zrep (G := G₁))
        (ihomRes e φ).symm.hom (zrepCompatIso e).symm.hom
      ≫ TateCohomology.evalPairing (Zrep (G := G₁)) C₁
     = (Rep.resFunctor e.toMonoidHom).map (TateCohomology.evalPairing (Zrep (G := G₂)) C₂)
      ≫ φ.symm.hom := by
  -- Evaluation square behind `ihomRes`: `res(evalZC C₂) ≫ φ.symm = φA ≫ evalZC C₁`.
  have hcomp : (Rep.resFunctor e.toMonoidHom).map (evalZC C₂).hom ≫ φ.symm.hom
      = (ihomRes e φ).symm.hom ≫ (evalZC C₁).hom := by
    simp only [ihomRes, Iso.trans_symm, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  -- Factor `evalPairing = (evalZC ⊗ 𝟙) ≫ trivPairing` on both sides.
  rw [evalPairing_zrep_eq C₁, evalPairing_zrep_eq C₂]
  -- LHS: fold the `evalZC C₁ ⊗ 𝟙` factor into the `cupCoeff` coefficient slot.
  rw [← Category.assoc, cupCoeff_comp_tensorHom, Category.comp_id]
  -- Rewrite that coefficient using the `ihomRes` square.
  rw [← hcomp]
  -- Present `φB` as `res(𝟙) ≫ φB` so the dual folding `res(evalZC ⊗ 𝟙) ≫ cupCoeff`
  -- matches, then fold the restricted `evalZC ⊗ 𝟙` factor out of the `cupCoeff`.
  rw [show (zrepCompatIso e).symm.hom
        = (Rep.resFunctor e.toMonoidHom).map (𝟙 (Zrep (G := G₂)))
            ≫ (zrepCompatIso e).symm.hom by
          rw [CategoryTheory.Functor.map_id, Category.id_comp],
    ← res_map_tensorHom_comp_cupCoeff]
  -- RHS: split the restricted composite; reassociate both sides so the shared
  -- `res(evalZC C₂ ⊗ 𝟙)` prefix cancels, leaving the trivial-pairing residue.
  rw [Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  exact cupCoeff_trivPairing_groupIso e φ

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **finrec-9-1-4-2-3-2-2 — group-iso relabel square of `nakayamaPairing` at
`i = 0`, `A = Zrep`.**  The Tate–Nakayama cup pairing `nakayamaPairing C Zrep 0`
(`= tateCup ((ihom Zrep).obj C) Zrep C (evalPairing Zrep C) 0 (2-0)`) relabels
across a group iso `e : G₁ ≃* G₂` by conjugation with the three degree-wise
`tateCohomologyIsoOfCompatiblePair` isos built from the shared coefficient isos
`φA := (ihomRes e φ).symm`, `φB := (zrepCompatIso e).symm`, `φC := φ.symm`.

This is the pairing-level content of the `nakayamaAdjoint` group-iso naturality
(`class-formations-9-1-4-2-3-2`).  Proof: unfold `nakayamaPairing` to
`groupCohomology.tateCup` and apply `groupCohomology.tateCup_compatiblePair` with the `cupCoeff`
compatibility `evalPairing_compatiblePair_groupIso` as its `hφ` hypothesis. -/
-- blueprint.tex thm:finrec-nakayama-map (nakayamaPairing group-iso relabel at i=0, A=Zrep)
lemma nakayamaPairing_zrep_compatiblePair_groupIso
    (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    nakayamaPairing C₁ (Zrep (G := G₁)) 0
      = MonoidalCategory.tensorHom
            (TateCohomology.tateCohomologyIsoOfCompatiblePair e (ihomRes e φ).symm 0).inv
            (TateCohomology.tateCohomologyIsoOfCompatiblePair e (zrepCompatIso e).symm (2 - 0)).inv
        ≫ nakayamaPairing C₂ (Zrep (G := G₂)) 0
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ.symm (0 + (2 - 0))).hom := by
  rw [nakayamaPairing, nakayamaPairing]
  exact groupCohomology.tateCup_compatiblePair e
    ((Rep.ihom (Zrep (G := G₂))).obj C₂) (Zrep (G := G₂)) C₂
    ((Rep.ihom (Zrep (G := G₁))).obj C₁) (Zrep (G := G₁)) C₁
    (ihomRes e φ).symm (zrepCompatIso e).symm φ.symm
    (TateCohomology.evalPairing (Zrep (G := G₂)) C₂)
    (TateCohomology.evalPairing (Zrep (G := G₁)) C₁)
    (evalPairing_compatiblePair_groupIso e φ) 0 (2 - 0)

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- The trivial-coefficient Tate relabel `tateZDualGroupIso e n` (built via the
canonical `resTrivialIso e = Iso.refl`) coincides with the compatible-pair Tate
relabel built from `(zrepCompatIso e).symm` (the `mkIso`-packaged identity on
`ℤ`).  Both compatible pairs are the identity `ℤ`-intertwiner
`res e (Zrep) ≅ Zrep`, hence equal, so their induced Tate isos agree. -/
lemma tateZDualGroupIso_hom_eq (n : ℤ) :
    (tateZDualGroupIso e n).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e (zrepCompatIso e).symm n).hom := by
  have hiso : TateCohomology.resTrivialIso (k := ℤ) e = (zrepCompatIso e).symm := by
    apply Iso.ext
    apply Rep.hom_ext
    rfl
  rw [tateZDualGroupIso, hiso]

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **finrec-9-1-4-2-3-2 — group-iso naturality of the Tate–Nakayama cup adjoint
`nakayamaAdjoint` at `i = 0`, `A = Zrep`.**  The curried adjoint
`nakayamaAdjoint C Zrep 0 : Ĥ⁰(G, Hom(ℤ,C)) ⟶ (ihom Ĥ²(G,ℤ)).obj Ĥ²(G,C)`
relabels across a group iso `e : G₁ ≃* G₂` (with compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂`): the domain relabel `tateCohomologyGroupIso e (ihomRes e φ) 0`
of `Ĥ⁰(G,Hom(ℤ,C))` composed with the `G₂` adjoint equals the `G₁` adjoint
composed with the internal-hom transport `pre (tateZDualGroupIso e 2)` of the
`Ĥ²(G,ℤ)` source and `(ihom _).map (tateCohomologyGroupIso e φ 2)` of the
`Ĥ²(G,C)` object.

Proof: unfold both `nakayamaAdjoint` to `MonoidalClosed.curry`; fold the
domain factor, the `pre` and the `(ihom _).map` into a single `curry` on each
side (`curry_pre_app_assoc`, `← curry_natural_right`, `← curry_natural_left`),
then `curry_injective` reduces to the pairing-level relabel square
`nakayamaPairing_zrep_compatiblePair_groupIso` conjugated by braiding naturality.
Feeds `class-formations-9-1-4-2-3-4`. -/
-- blueprint.tex tn:nakayama-tate (group-iso naturality of the cup adjoint at i=0, A=Zrep)
lemma nakayamaAdjoint_naturality_groupIso (φ : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    (tateCohomologyGroupIso e (ihomRes e φ) 0).hom ≫ nakayamaAdjoint C₂ (Zrep (G := G₂)) 0
      = nakayamaAdjoint C₁ (Zrep (G := G₁)) 0
        ≫ (MonoidalClosed.pre (tateZDualGroupIso e (2 - 0)).hom).app
            (tateCohomology C₁ (0 + (2 - 0)))
        ≫ (ihom (tateCohomology (Zrep (G := G₂)) (2 - 0))).map
            (tateCohomologyGroupIso e φ (0 + (2 - 0))).hom := by
  -- Express the trivial-coefficient relabel `f` through the compatible-pair iso
  -- `φB` used by the pairing square, and the two `tateCohomologyGroupIso`s through
  -- their `tateCohomologyIsoOfCompatiblePair` inverses (`φA`, `φC`).
  rw [tateZDualGroupIso_hom_eq, tateCohomologyGroupIso, tateCohomologyGroupIso,
    Iso.symm_hom, Iso.symm_hom]
  unfold nakayamaAdjoint
  -- Collapse each side to a single `curry`.
  rw [MonoidalClosed.curry_pre_app_assoc, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left]
  congr 1
  -- Pairing-level goal: expand the `G₁` pairing via the relabel square and cancel.
  rw [nakayamaPairing_zrep_compatiblePair_groupIso e φ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Reduce to the braiding-naturality prefix identity, then cancel the shared
  -- `nakayamaPairing C₂ Zrep 0` suffix.
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
    BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Iso.hom_inv_id]

end ZrepDual

/-! ## Torsion / `CharacterModule` naturality of the `tnZeroDual` codomain

Second half of the codomain-side bookkeeping of `tnZeroDual`
(`class-formations-9-1-4-2-3-3-3`): the purely canonical
`zmodQZTorsionEquiv`/`torsionArrowEquiv`/`qArrowCharEquiv` identifications commute
with `CharacterModule.dual (tateZDualGroupIso e 2)` under the group iso `e`.  No
`inv`; the only non-defeq ingredient is `#G₁ = #G₂`. -/

section ZrepDualTorsion

-- Linter kept off: `[DecidableEq G]` is part of the port-source statement; dropping it would
-- change the signature (PORT_STANDARD rule 5).
set_option linter.unusedDecidableInType false in
/-- Every class in `Ĥ²(G, ℤ)` is `#G`-torsion (`foundations:annihilation`),
phrased with the integer scalar `(#G : ℤ)` used by the torsion identifications. -/
-- blueprint.tex foundations:annihilation (Ĥ²(G,ℤ) is #G-torsion)
lemma card_smul_tateH2Zrep {G : Type} [Group G] [Finite G] [DecidableEq G]
    (x : (tateCohomology (Zrep (G := G)) 2 : Type)) :
    (Nat.card G : ℤ) • x = 0 := by
  rw [Nat.card_eq_fintype_card, natCast_zsmul]
  exact card_smul_tateCohomology (Zrep (G := G)) 2 x

/-- The `LinearMap`-level core of `codEquiv`: `(Ĥ²(G,ℤ) →ₗ (ℚ/ℤ)[#G]) ≃ₗ
CharacterModule (Ĥ²(G,ℤ))`, obtained from `torsionArrowEquiv` and
`qArrowCharEquiv`.  `codEquiv = ModuleCat.homLinearEquiv ≪≫ₗ codLinEquiv`
(definitionally); this is the part where the group-iso naturality actually
lives, `homLinearEquiv` being the canonical `ihom`-object/`LinearMap`
identification. -/
-- blueprint.tex thm:finrec-nakayama-map (LinearMap core of the codomain identification)
@[implicit_reducible]
noncomputable def codLinEquiv {G : Type} [Group G] [Finite G] [DecidableEq G] :
    (tateCohomology (Zrep (G := G)) 2 →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)))
      ≃ₗ[ℤ] CharacterModule (tateCohomology (Zrep (G := G)) 2) :=
  (torsionArrowEquiv (tateCohomology (Zrep (G := G)) 2 : Type)
      (fun x => card_smul_tateH2Zrep x)).trans
    (qArrowCharEquiv (tateCohomology (Zrep (G := G)) 2 : Type))

/-- Pointwise API for `codLinEquiv`: the character attached to `f` is `f`, read in `ℚ/ℤ`,
followed by `qModAddCircleEquiv`. -/
theorem codLinEquiv_apply {G : Type} [Group G] [Finite G] [DecidableEq G]
    (f : tateCohomology (Zrep (G := G)) 2 →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)))
    (x : tateCohomology (Zrep (G := G)) 2) :
    codLinEquiv (G := G) f x = qModAddCircleEquiv (f x : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
  rfl

/-- **The codomain identification of `tnZeroDual`.**  The canonical composite
`(ihom (Ĥ²(G,ℤ))).obj ((ℚ/ℤ)[#G]) ≃ₗ CharacterModule (Ĥ²(G,ℤ))` built from
`ModuleCat.homLinearEquiv`, `torsionArrowEquiv` and `qArrowCharEquiv`.  This is
exactly the `codEquiv` used inside `tnZeroDual` (`NakayamaMap.lean`), re-exposed
so we can state its group-iso naturality. -/
-- blueprint.tex thm:finrec-nakayama-map (codomain identification of tnZeroDual)
noncomputable def codEquiv {G : Type} [Group G] [Finite G] [DecidableEq G] :
    ((ihom (tateCohomology (Zrep (G := G)) 2)).obj
        (ModuleCat.of ℤ (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
          (Nat.card G : ℤ))) : Type)
      ≃ₗ[ℤ] CharacterModule (tateCohomology (Zrep (G := G)) 2) :=
  ModuleCat.homLinearEquiv.trans (codLinEquiv (G := G))

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- `#G₁ = #G₂` from the group iso `e` (`Nat.card_congr e.toEquiv`). -/
lemma card_eq_of_groupIso (e : G₁ ≃* G₂) : Nat.card G₁ = Nat.card G₂ :=
  Nat.card_congr e.toEquiv

/-- The `#G`-torsion subgroups of `ℚ/ℤ` for `G₁` and `G₂` coincide (`#G₁ = #G₂`),
so the canonical `LinearEquiv.ofEq` transports between them, preserving the
underlying `ℚ/ℤ`-value. -/
-- blueprint.tex thm:finrec-nakayama-map ((1/#G)ℤ/ℤ transports canonically, #G₁ = #G₂)
@[implicit_reducible] noncomputable def torsionRelabel (e : G₁ ≃* G₂) :
    (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G₁ : ℤ))
      ≃ₗ[ℤ] (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G₂ : ℤ)) :=
  LinearEquiv.ofEq _ _ (by rw [card_eq_of_groupIso e])

/-- **The `LinearMap`-level domain relabel** feeding the `tnZeroDual` codomain.
On the `LinearMap` core `Ĥ²(G,ℤ) →ₗ (ℚ/ℤ)[#G]`, relabel the source `Ĥ²(G,ℤ)`
via `tateZDualGroupIso e 2` (contravariant: precompose with its forward map
`Ĥ²(G₂,ℤ) → Ĥ²(G₁,ℤ)`) and the torsion coefficient via `torsionRelabel`
(`#G₁ = #G₂`).  Composing with `ModuleCat.homLinearEquiv` on each side gives the
internal-hom-object relabel consumed by `class-formations-9-1-4-2-3-4`. -/
-- blueprint.tex thm:finrec-nakayama-map (degree-2/torsion relabel on the LinearMap core)
@[implicit_reducible] noncomputable def linMapRelabel (e : G₁ ≃* G₂) :
    (tateCohomology (Zrep (G := G₁)) 2 →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G₁ : ℤ)))
      ≃ₗ[ℤ] (tateCohomology (Zrep (G := G₂)) 2 →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G₂ : ℤ))) :=
  LinearEquiv.arrowCongr (tateZDualGroupIso e 2).symm.toLinearEquiv (torsionRelabel e)

/-- **Torsion/`CharacterModule` naturality of the `tnZeroDual` codomain.**  The
canonical `LinearMap`-core codomain identifications `codLinEquiv` for `G₁` and
`G₂` are intertwined by `CharacterModule.dual (tateZDualGroupIso e 2).hom.hom` on
the `CharacterModule (Ĥ²(G,ℤ))` codomain and by `linMapRelabel e` on the source.
Everything is canonical (no `inv`); the proof is the val-preserving nature of
`LinearEquiv.ofEq` chased through the fixed `torsionArrowEquiv`/`qArrowCharEquiv`
definitions and the naturality of `CharacterModule.dual` (precomposition).
Since `codEquiv = ModuleCat.homLinearEquiv ≪≫ₗ codLinEquiv`, this is the
substantive half of the codomain square; `homLinearEquiv` composes trivially.
Feeds `class-formations-9-1-4-2-3-4`. -/
-- blueprint.tex thm:finrec-nakayama-map (codomain naturality of tnZeroDual under e)
lemma codLinEquiv_naturality_groupIso (e : G₁ ≃* G₂)
    (f : tateCohomology (Zrep (G := G₁)) 2 →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G₁ : ℤ))) :
    codLinEquiv (G := G₂) (linMapRelabel e f)
      = CharacterModule.dual (tateZDualGroupIso e 2).hom.hom (codLinEquiv (G := G₁) f) := by
  ext x
  rw [codLinEquiv_apply]
  -- `CharacterModule.dual g L = L.comp g` pointwise (Mathlib's `dual`, stated at `→+`).
  change _ = codLinEquiv (G := G₁) f ((tateZDualGroupIso e 2).hom.hom x)
  rw [codLinEquiv_apply]
  simp only [linMapRelabel, torsionRelabel, LinearEquiv.arrowCongr_apply, Iso.toLinearEquiv_symm,
    Iso.symm_symm_eq, Iso.toLinearEquiv_apply, LinearEquiv.coe_ofEq_apply]

end ZrepDualTorsion

end ClassFieldTheory
