/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ModifiedHomologyZero
import CFT.ProfiniteCohomology.TateCohomologyZeroNat
import CFT.Foundations.TateGroupIso

/-!
# Part 7: Degree `-1` naturality of the compatible-pair Tate change-of-group iso

This module supplies the degree-`(-1)` naturality bridge for the compatible-pair
Tate change-of-group isomorphism `Foundations.tateCohomologyIsoOfCompatiblePair`
against the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne : Ĥ₀(H, A) ≅ Θ⁻¹(H, A)` (the degree-`0`
modified homology `{}_{N_H}A / I_H A`).

Concretely, for a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`,
`B : Rep k H₂`, and a compatible coefficient iso `φ : Rep.res e B ≅ A`, the map
`(tateCohomologyIsoOfCompatiblePair e φ (-1)).hom`, conjugated by
`modifiedHomologyZeroIsoTateNegOne`, is the `Submodule.mapQ` on the norm-kernel
/ augmentation quotients induced by the norm-kernel restriction of the underlying
linear map of `φ.hom`.

## Nodes

* `compatibleNormKerMap e φ` — the linear map `{}_{N_{H₂}}B → {}_{N_{H₁}}A`
  obtained by restricting `φ.hom`'s underlying map to the norm kernels
  (`compatible_hom_norm`).
* `compatible_hom_coinvariantsKer_le` — `φ` carries `I_{H₂}B` into `I_{H₁}A`.
* `compatibleNormKerMap_augmentation_le` — the `Submodule.mapQ` well-definedness
  side condition: `φ` carries `I_{H₂}B ∩ {}_{N}B` into `I_{H₁}A ∩ {}_{N}A`.
* `tateCohomologyIsoOfCompatiblePair_negOne_conj` — the degree-`(-1)` naturality
  bridge (conjugated `mapQ` form), proof deferred.
  -- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
-/

attribute [local instance] Fintype.ofFinite

open CategoryTheory Rep Representation groupCohomology groupHomology
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

section GeneralGroup

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G]

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation quotient submodule `(I_G A).comap {}_{N_G}A` equals the
boundary submodule `range (moduleCatToCycles)` of `normShortComplex A`.  This is
the defining equality behind `modifiedHomologyZeroIsoNormShortComplexH`; naming it
lets us mediate between the module homology `{}_{N_G}A / I_G A` and the concrete
left-homology data. -/
-- blueprint.tex profinite-cohom:homology-rk (Θ⁻¹ slice)
lemma normShortComplex_range_toCycles (A : Rep k G) :
    LinearMap.range (normShortComplex A).moduleCatToCycles
      = Submodule.comap (LinearMap.ker (normShortComplex A).g.hom).subtype
          (Representation.Coinvariants.ker A.ρ) := by
  rw [LinearMap.range_codRestrict]
  congr 1
  exact range_d₁₀_eq_coinvariantsKer A

end GeneralGroup

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

omit [Finite H₁] [Finite H₂] in
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — augmentation-compatibility
/-- **`φ` carries `I_{H₂}B` into `I_{H₁}A`.**  The underlying linear map of
`φ.hom` sends the augmentation submodule `I_{H₂}B = ⟨σ·b - b⟩` into
`I_{H₁}A = ⟨τ·a - a⟩`: for `h = e g` one has
`φ (B.ρ h y - y) = A.ρ g (φ y) - φ y ∈ I_{H₁}A` by `φ`-equivariance through `e`. -/
lemma compatible_hom_coinvariantsKer_le (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    Representation.Coinvariants.ker B.ρ ≤
      Submodule.comap φ.hom.hom.toLinearMap (Representation.Coinvariants.ker A.ρ) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨h, y⟩, rfl⟩
  obtain ⟨g, rfl⟩ := e.surjective h
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hc := Rep.hom_comm_apply φ.hom g y
  rw [Rep.coe_res_obj_ρ'] at hc
  have heq : φ.hom.hom.toLinearMap ((B.ρ (e g)) y - y)
      = (A.ρ g) (φ.hom.hom.toLinearMap y) - φ.hom.hom.toLinearMap y := by
    rw [map_sub]
    exact congrArg (· - φ.hom.hom.toLinearMap y) hc
  rw [heq]
  exact Representation.Coinvariants.sub_mem_ker g (φ.hom.hom.toLinearMap y)

/-- **The norm-kernel map induced by a compatible pair `(e, φ)`.**  For a group
isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a compatible
coefficient iso `φ : Rep.res e B ≅ A`, the underlying linear map of `φ.hom` sends
the norm kernel `{}_{N_{H₂}}B` into `{}_{N_{H₁}}A` (norm-compatibility,
`compatible_hom_norm`), giving a `k`-linear map `{}_{N_{H₂}}B → {}_{N_{H₁}}A`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — norm-kernel restriction
noncomputable def compatibleNormKerMap (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    normKer B →ₗ[k] normKer A :=
  (φ.hom.hom.toLinearMap ∘ₗ (normKer B).subtype).codRestrict (normKer A)
    (fun x => by
      have hx : Representation.norm B.ρ (x : B.V) = 0 :=
        LinearMap.mem_ker.1
          (show (x : B.V) ∈ LinearMap.ker (Representation.norm B.ρ) from x.2)
      change φ.hom.hom ((normKer B).subtype x) ∈ LinearMap.ker (Representation.norm A.ρ)
      rw [LinearMap.mem_ker, ← compatible_hom_norm]
      simp only [Submodule.subtype_apply, hx, map_zero])

@[simp]
lemma compatibleNormKerMap_coe (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : normKer B) :
    (compatibleNormKerMap e φ x : A.V) = φ.hom.hom (x : B.V) := rfl

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` bridge.**  The
norm-kernel map `compatibleNormKerMap e φ` carries the augmentation part
`(I_{H₂}B).comap {}_{N}B` into `(I_{H₁}A).comap {}_{N}A`, so it descends to the
modified-homology quotients `{}_{N}B/I_{H₂}B → {}_{N}A/I_{H₁}A`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — mapQ well-definedness
lemma compatibleNormKerMap_augmentation_le (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype ≤
      Submodule.comap (compatibleNormKerMap e φ)
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    compatibleNormKerMap_coe]
  exact compatible_hom_coinvariantsKer_le e φ hx

set_option backward.isDefEq.respectTransparency false in
open groupHomology in
/-- **Degree-`(-1)` component of the compatible-pair Tate chain map.**  Through
`chainsIso₀`, the degree-`(-1)` component of `(tateComplexIsoOfCompatiblePair e φ).hom`
(the negative-degree slice is inhomogeneous chains) is the underlying map of
`φ.hom`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateComplexIsoOfCompatiblePair_hom_f_negOne (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (tateComplexIsoOfCompatiblePair e φ).hom.f (-1) ≫ (chainsIso₀ A).hom
      = (chainsIso₀ B).hom ≫ φ.hom.toModuleCatHom := by
  have h1 : (tateComplexIsoOfCompatiblePair e φ).hom
      = relabelTate e B ≫ tateComplex.map φ.hom := by
    simp only [tateComplexIsoOfCompatiblePair, Iso.trans_hom, relabelTateIso, asIso_hom,
      Functor.mapIso_hom, tateComplexFunctor_map]
  have hf : (tateComplexIsoOfCompatiblePair e φ).hom.f (-1)
      = (groupHomology.chainsMap e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom)).f 0 := by
    calc (tateComplexIsoOfCompatiblePair e φ).hom.f (-1)
        = (relabelChains e B).f 0
            ≫ (groupHomology.chainsMap (MonoidHom.id H₁) φ.hom).f 0 := by
          rw [h1]; rfl
      _ = (relabelChains e B ≫ groupHomology.chainsMap (MonoidHom.id H₁) φ.hom).f 0 :=
          (HomologicalComplex.comp_f _ _ _).symm
      _ = _ := by rw [relabelChains_comp]
  rw [hf]
  erw [groupHomology.chainsMap_f_0_comp_chainsIso₀]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`(-1)` naturality bridge (conjugated `mapQ` form).**  For a group
isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a compatible
coefficient iso `φ : Rep.res e B ≅ A`, the degree-`(-1)` compatible-pair Tate map
`(tateCohomologyIsoOfCompatiblePair e φ (-1)).hom`, conjugated through the
modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`, is the
`Submodule.mapQ` on the norm-kernel / augmentation quotients induced by the
norm-kernel map `compatibleNormKerMap e φ`.

The composition direction is `.hom ≫ … ≫ .inv`, the type-correct form: `M(B).hom`
sends `Ĥ₀(H₂,B) → Θ⁻¹(H₂,B)`, the middle map sends `Θ⁻¹(H₂,B) → Θ⁻¹(H₁,A)`, and
`M(A).inv` sends `Θ⁻¹(H₁,A) → Ĥ₀(H₁,A)`, so the composite is
`Ĥ₀(H₂,B) → Ĥ₀(H₁,A)`, matching the `Submodule.mapQ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_negOne_conj (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (modifiedHomologyZeroIsoTateNegOne B).hom ≫
        (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom ≫
        (modifiedHomologyZeroIsoTateNegOne A).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
        (compatibleNormKerMap e φ) (compatibleNormKerMap_augmentation_le e φ)) := by
  -- Reduce `M(B).hom ≫ X = mapQ` to `X = M(B).inv ≫ mapQ`.
  rw [← Iso.eq_inv_comp]
  -- The underlying tate chain map `F` and its degree-`(-1)` short complex.
  set F := (tateComplexIsoOfCompatiblePair e φ).hom with hF
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-2) (-1) 0).map F with hFsc
  -- The induced short-complex map on the `{}_N A / I_G A` presentation slice.
  set ψ : normShortComplex B ⟶ normShortComplex A :=
    (tateComplexScNegOneIso B).inv ≫ Fsc ≫ (tateComplexScNegOneIso A).hom with hψ
  -- `ψ.τ₂` is exactly `φ`'s underlying map.
  have hτ₂ : ψ.τ₂ = φ.hom.toModuleCatHom := by
    have hcomp : ψ.τ₂ = (chainsIso₀ B).inv ≫ F.f (-1) ≫ (chainsIso₀ A).hom := by
      rw [hψ, hFsc]; rfl
    have hFf : F.f (-1)
        = ((chainsIso₀ B).hom ≫ φ.hom.toModuleCatHom) ≫ (chainsIso₀ A).inv := by
      rw [hF]
      exact (Iso.eq_comp_inv _).2 (tateComplexIsoOfCompatiblePair_hom_f_negOne e φ)
    rw [hcomp, hFf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- `φ.hom` sends `ker (N B)` into `ker (N A)`.
  have hker : ∀ x ∈ LinearMap.ker (normShortComplex B).g.hom,
      φ.hom.hom x ∈ LinearMap.ker (normShortComplex A).g.hom := by
    intro x hx
    change Representation.norm B.ρ x = 0 at hx
    change Representation.norm A.ρ (φ.hom.hom x) = 0
    rw [← compatible_hom_norm, hx, map_zero]
  -- The induced map on cycles `ker (N B) → ker (N A)`.
  set φKlin : LinearMap.ker (normShortComplex B).g.hom →ₗ[k]
      LinearMap.ker (normShortComplex A).g.hom :=
    LinearMap.codRestrict _ (φ.hom.hom.toLinearMap.comp
      (LinearMap.ker (normShortComplex B).g.hom).subtype)
      (fun x => hker x.1 x.2) with hφKlin
  -- The induced map carries boundaries to boundaries.
  have hrange : LinearMap.range (normShortComplex B).moduleCatToCycles ≤
      Submodule.comap φKlin (LinearMap.range (normShortComplex A).moduleCatToCycles) := by
    intro c hc
    rw [normShortComplex_range_toCycles, Submodule.mem_comap, Submodule.subtype_apply] at hc
    rw [Submodule.mem_comap, normShortComplex_range_toCycles, Submodule.mem_comap,
      Submodule.subtype_apply]
    exact compatible_hom_coinvariantsKer_le e φ hc
  -- Commutation of `φKlin` with the kernel inclusions.
  have hcommi : ModuleCat.ofHom φKlin ≫ (normShortComplex A).moduleCatLeftHomologyData.i
      = (normShortComplex B).moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
    rw [hτ₂]; apply ModuleCat.hom_ext; ext x; rfl
  -- The left-homology map data for `ψ` on the concrete module presentations.
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplex B).moduleCatLeftHomologyData
      (normShortComplex A).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom φKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ φKlin hrange)
      commi := hcommi
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change φ.hom.hom ((normShortComplex B).f.hom y)
          = (normShortComplex A).f.hom (ψ.τ₁ y)
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  have hTate : (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
      = HomologicalComplex.homologyMap F (-1) := rfl
  -- Shared `ComplexShape` proof obligations for `homologyIsoSc'` (so `sq1` and
  -- `key` reference syntactically identical proof terms).
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  -- Naturality square of `homologyIsoSc'`.
  have sq1 : HomologicalComplex.homologyMap F (-1) ≫
        ((tateComplex A).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom
      = ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
        ShortComplex.homologyMap Fsc := by
    exact (HomologicalComplex.homologyFunctorIso' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0
      hprev hnext).hom.naturality F
  -- Naturality square of `homologyMapIso (tateComplexScNegOneIso _)`.
  have sq2 : ShortComplex.homologyMap Fsc ≫
        (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom
      = (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).hom ≫
        ShortComplex.homologyMap ψ := by
    simp only [ShortComplex.homologyMapIso_hom]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    rw [hψ]
    simp
  -- Naturality square of `moduleCatHomologyIso`.
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplex A).moduleCatHomologyIso.hom
      = (normShortComplex B).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  -- The `modifiedHomologyZeroIsoNormShortComplexH` quotient relabel square.
  have sq4 : γ.φH ≫ (modifiedHomologyZeroIsoNormShortComplexH A).inv
      = (modifiedHomologyZeroIsoNormShortComplexH B).inv ≫
        ModuleCat.ofHom (Submodule.mapQ
          ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
          ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
          (compatibleNormKerMap e φ) (compatibleNormKerMap_augmentation_le e φ)) := by
    rw [hγ]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  -- Assemble the four squares in the `homology (tateComplex _)` typing.  Here
  -- `M(X).inv = homologyIsoSc'.hom ≫ homologyMapIso.hom ≫ moduleCatHomologyIso.hom
  --            ≫ modifiedHomologyZeroIsoNormShortComplexH.inv`.
  have key : HomologicalComplex.homologyMap F (-1) ≫
        (((tateComplex A).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom ≫
            (normShortComplex A).moduleCatHomologyIso.hom ≫
              (modifiedHomologyZeroIsoNormShortComplexH A).inv)
      = ((((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).hom ≫
            (normShortComplex B).moduleCatHomologyIso.hom ≫
              (modifiedHomologyZeroIsoNormShortComplexH B).inv))
        ≫ ModuleCat.ofHom (Submodule.mapQ
            ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
            ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
            (compatibleNormKerMap e φ) (compatibleNormKerMap_augmentation_le e φ)) := by
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% sq1, reassoc_of% sq2,
      reassoc_of% sq3, sq4]
  -- Unfold the two presentation isos; the seam types are defeq to `key`'s.
  simp only [modifiedHomologyZeroIsoTateNegOne, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  exact key

end CFT.ProfiniteCohomology
