/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateCohomologyZero
import CFT.Foundations.TateGroupIso

/-!
# Part 7: Degree-0 naturality of the compatible-pair Tate change-of-group iso

The compatible-pair Tate change-of-group isomorphism
`Foundations.tateCohomologyIsoOfCompatiblePair e φ n` agrees in the ordinary
range `n ≥ 1` with `groupCohomology.map` (see
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`).  At `n = 0`
Mathlib provides no `groupCohomology.map`, so this module supplies the missing
degree-`0` naturality bridge in the `tateCohomologyZeroIso` presentation
`Ĥ⁰(H, C) ≅ C^H / N_H C`.

Concretely, for a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`,
`B : Rep k H₂`, and a compatible coefficient iso `φ : Rep.res e B ≅ A`, the map
`(tateCohomologyIsoOfCompatiblePair e φ 0).hom : Ĥ⁰(H₂,B) ⟶ Ĥ⁰(H₁,A)`,
conjugated by the presentation isos, is the `Submodule.mapQ` of the linear map
`B^{H₂} → A^{H₁}` induced by the underlying linear map of `φ.hom`.

## Nodes

* `compatibleInvariantsMap e φ` — the linear map `B^{H₂} → A^{H₁}` obtained by
  restricting `φ.hom`'s underlying map to invariants (well defined because
  `φ.hom` intertwines the actions through `e`).
* `compatibleInvariantsMap_norm_le` — `φ` carries `N_{H₂}B` into `N_{H₁}A`.
* `tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair` — the degree-0 naturality
  bridge in `tateZeroπ` form.
* `tateCohomologyIsoOfCompatiblePair_zero_conj` — the conjugated `Submodule.mapQ`
  form.
  -- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
-/

attribute [local instance] Fintype.ofFinite

open CategoryTheory Rep Representation groupCohomology groupHomology
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

/-- **The invariants map induced by a compatible pair `(e, φ)`.**  For a group
isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a compatible
coefficient iso `φ : Rep.res e B ≅ A`, the underlying linear map of `φ.hom`
sends `B^{H₂}` into `A^{H₁}` (it intertwines the two actions through `e`, so
maps `H₂`-invariants to `H₁`-invariants). -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
@[implicit_reducible]
noncomputable def compatibleInvariantsMap (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    B.ρ.invariants →ₗ[k] A.ρ.invariants :=
  (φ.hom.hom.toLinearMap ∘ₗ B.ρ.invariants.subtype).codRestrict A.ρ.invariants
    (fun ⟨c, hc⟩ g => by
      have h := Rep.hom_comm_apply φ.hom g c
      rw [show ((Rep.res e.toMonoidHom B).ρ g) c = c from hc (e g)] at h
      exact h.symm)

omit [Finite H₁] [Finite H₂] in
@[simp]
lemma compatibleInvariantsMap_coe (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : B.ρ.invariants) :
    (compatibleInvariantsMap e φ x : A.V) = φ.hom.hom (x : B.V) := rfl

/-- The underlying linear map of `φ.hom` intertwines the norm endomorphisms:
`φ (N_{H₂} y) = N_{H₁} (φ y)` (reindex the norm sum along the bijection `e` and
use that `φ` intertwines the two actions through `e`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma compatible_hom_norm (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (y : B.V) :
    φ.hom.hom (Representation.norm B.ρ y) = Representation.norm A.ρ (φ.hom.hom y) := by
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  rw [← Fintype.sum_bijective e e.bijective _ _ (fun h₁ => rfl)]
  refine Finset.sum_congr rfl (fun h₁ _ => ?_)
  have h := Rep.hom_comm_apply φ.hom h₁ y
  simpa [Rep.coe_res_obj_ρ'] using h

/-- **`φ` carries `N_{H₂}B` into `N_{H₁}A`.**  The compatible-pair invariants map
maps the norm submodule into the norm submodule; this well-definedness witness
lets it descend to the degree-`0` Tate quotients `B^{H₂}/N_{H₂}B → A^{H₁}/N_{H₁}A`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma compatibleInvariantsMap_norm_le (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    normSubmodule B ≤ Submodule.comap (compatibleInvariantsMap e φ) (normSubmodule A) := by
  rintro x ⟨y, rfl⟩
  refine ⟨φ.hom.hom y, ?_⟩
  apply Subtype.ext
  simp only [tateNormToInvariants, compatibleInvariantsMap_coe]
  exact (compatible_hom_norm e φ y).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Reverse inclusion: `φ` *reflects* the norm submodule.**  Since `(e, φ)` is a
compatible pair with `φ` an *isomorphism*, `compatibleInvariantsMap e φ` is a
norm-submodule-reflecting map: if `compatibleInvariantsMap e φ u` lands in
`N_{H₁}A`, then `u` was already in `N_{H₂}B`.  Reflection uses that the underlying
intertwining map `φ.hom.hom` is injective (with two-sided inverse `φ.inv.hom`) and
intertwines the norm endomorphisms (`compatible_hom_norm`).  Together with
`compatibleInvariantsMap_norm_le` this makes the comap equal `N_{H₂}B` exactly. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma compatibleInvariantsMap_comap_norm_le (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    Submodule.comap (compatibleInvariantsMap e φ) (normSubmodule A) ≤ normSubmodule B := by
  intro u hu
  rw [Submodule.mem_comap, normSubmodule, LinearMap.mem_range] at hu
  obtain ⟨w, hw⟩ := hu
  refine ⟨φ.inv.hom w, ?_⟩
  apply Subtype.ext
  have hval : (tateNormToInvariants A w : A.V) = φ.hom.hom (u : B.V) := by
    rw [hw, compatibleInvariantsMap_coe]
  have hinj : Function.Injective
      (fun x : (Rep.res e.toMonoidHom B).V => φ.hom.hom x) := fun a b hab => by
    have h2 := congrArg (fun t => φ.inv.hom t) hab
    simp only at h2
    rw [Rep.inv_hom_apply, Rep.inv_hom_apply] at h2
    exact h2
  apply hinj
  simp only [tateNormToInvariants, LinearMap.codRestrict_apply]
  rw [compatible_hom_norm e φ, Rep.hom_inv_apply]
  simpa only [tateNormToInvariants, LinearMap.codRestrict_apply] using hval

set_option backward.isDefEq.respectTransparency false in
open groupCohomology in
/-- **Degree-0 component of the compatible-pair Tate chain map.**  Through
`cochainsIso₀`, the degree-`0` component of `(tateComplexIsoOfCompatiblePair e φ).hom`
is the underlying map of `φ.hom`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateComplexIsoOfCompatiblePair_hom_f_zero (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (tateComplexIsoOfCompatiblePair e φ).hom.f 0 ≫ (cochainsIso₀ A).hom
      = (cochainsIso₀ B).hom ≫ φ.hom.toModuleCatHom := by
  have hf : (tateComplexIsoOfCompatiblePair e φ).hom.f 0
      = (groupCohomology.cochainsMap e.toMonoidHom φ.hom).f 0 := by
    have h1 : (tateComplexIsoOfCompatiblePair e φ).hom
        = relabelTate e B ≫ tateComplex.map φ.hom := by
      simp only [tateComplexIsoOfCompatiblePair, Iso.trans_hom, relabelTateIso, asIso_hom,
        Functor.mapIso_hom, tateComplexFunctor_map]
    calc (tateComplexIsoOfCompatiblePair e φ).hom.f 0
        = (relabelCochains e B).f 0
            ≫ (groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom).f 0 := by
          rw [h1]; rfl
      _ = (relabelCochains e B ≫ groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom).f 0 :=
          (HomologicalComplex.comp_f _ _ _).symm
      _ = (groupCohomology.cochainsMap e.toMonoidHom φ.hom).f 0 := by rw [relabelCochains_comp]
  rw [hf]
  exact groupCohomology.cochainsMap_f_0_comp_cochainsIso₀ e.toMonoidHom φ.hom

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 naturality bridge (conjugated `mapQ` form).**  For a group
isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a compatible
coefficient iso `φ : Rep.res e B ≅ A`, the degree-`0` compatible-pair Tate map
`(tateCohomologyIsoOfCompatiblePair e φ 0).hom`, conjugated through the
presentation isos `tateCohomologyZeroIso`, is the `Submodule.mapQ` induced by the
invariants map `compatibleInvariantsMap e φ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_zero_conj (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (tateCohomologyZeroIso B).inv ≫
        (tateCohomologyIsoOfCompatiblePair e φ 0).hom ≫
        (tateCohomologyZeroIso A).hom =
      ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule A)
        (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ)) := by
  rw [Iso.inv_comp_eq]
  -- Work with the underlying tate chain map `F` and its degree-`0` short complex.
  set F := (tateComplexIsoOfCompatiblePair e φ).hom with hF
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-1) 0 1).map F with hFsc
  -- The induced short-complex map on the `A^G/N_G A` presentation slice.
  set ψ : normShortComplexZero B ⟶ normShortComplexZero A :=
    (tateComplexScZeroIso B).inv ≫ Fsc ≫ (tateComplexScZeroIso A).hom with hψ
  -- `ψ.τ₂` is exactly `φ`'s underlying map.
  have hτ₂ : ψ.τ₂ = φ.hom.toModuleCatHom := by
    have hcomp : ψ.τ₂ = (cochainsIso₀ B).inv ≫ F.f 0 ≫ (cochainsIso₀ A).hom := by
      rw [hψ, hFsc]; rfl
    have hFf0 : F.f 0
        = ((cochainsIso₀ B).hom ≫ φ.hom.toModuleCatHom) ≫ (cochainsIso₀ A).inv := by
      rw [hF]
      exact (Iso.eq_comp_inv _).2 (tateComplexIsoOfCompatiblePair_hom_f_zero e φ)
    rw [hcomp, hFf0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- `φ.hom` sends `ker (d₀₁ B)` into `ker (d₀₁ A)`.
  have hker : ∀ x ∈ LinearMap.ker (normShortComplexZero B).g.hom,
      φ.hom.hom x ∈ LinearMap.ker (normShortComplexZero A).g.hom := by
    intro x hx
    have hxinv : x ∈ B.ρ.invariants := by rw [invariants_eq_ker_d₀₁ B]; exact hx
    have hmem : φ.hom.hom x ∈ A.ρ.invariants :=
      (compatibleInvariantsMap e φ ⟨x, hxinv⟩).2
    rw [invariants_eq_ker_d₀₁ A] at hmem; exact hmem
  -- The induced map on cycles `ker (d₀₁ B) → ker (d₀₁ A)`.
  set φKlin : LinearMap.ker (normShortComplexZero B).g.hom →ₗ[k]
      LinearMap.ker (normShortComplexZero A).g.hom :=
    LinearMap.codRestrict _ (φ.hom.hom.toLinearMap.comp
      (LinearMap.ker (normShortComplexZero B).g.hom).subtype)
      (fun x => hker x.1 x.2) with hφKlin
  -- The induced map carries boundaries to boundaries.
  have hrange : LinearMap.range (normShortComplexZero B).moduleCatToCycles ≤
      Submodule.comap φKlin (LinearMap.range (normShortComplexZero A).moduleCatToCycles) := by
    rintro c ⟨y, rfl⟩
    refine ⟨φ.hom.hom y, ?_⟩
    apply Subtype.ext
    simp only [hφKlin, ShortComplex.moduleCatToCycles, LinearMap.codRestrict_apply]
    exact (compatible_hom_norm e φ y).symm
  -- Commutation of `φKlin` with the kernel inclusions.
  have hcommi : ModuleCat.ofHom φKlin ≫ (normShortComplexZero A).moduleCatLeftHomologyData.i
      = (normShortComplexZero B).moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
    rw [hτ₂]; apply ModuleCat.hom_ext; ext x; rfl
  -- The left-homology map data for `ψ` on the concrete module presentations.
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplexZero B).moduleCatLeftHomologyData
      (normShortComplexZero A).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom φKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ φKlin hrange)
      commi := hcommi
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change φ.hom.hom ((normShortComplexZero B).f.hom y)
          = (normShortComplexZero A).f.hom (ψ.τ₁ y)
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  have hTate : (tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = HomologicalComplex.homologyMap F 0 := rfl
  -- The four naturality squares of the presentation iso factors.
  have sq1 : HomologicalComplex.homologyMap F 0 ≫
        ((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom
      = ((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap Fsc := by
    simp only [HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMap]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat k) (ComplexShape.up ℤ) (-1) 0 1
      (by simp) (by simp)).hom.naturality F
  have sq2 : ShortComplex.homologyMap Fsc ≫
        (ShortComplex.homologyMapIso (tateComplexScZeroIso A)).hom
      = (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).hom ≫
        ShortComplex.homologyMap ψ := by
    simp only [ShortComplex.homologyMapIso_hom]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    rw [hψ]
    simp
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplexZero A).moduleCatHomologyIso.hom
      = (normShortComplexZero B).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  have sq4 : γ.φH ≫ (Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
        (normSubmodule_map_ofEq A)).symm.toModuleIso.hom
      = (Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
        (normSubmodule_map_ofEq B)).symm.toModuleIso.hom
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule A)
          (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ)) := by
    rw [hγ]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.toModuleIso_hom, Submodule.Quotient.equiv_symm]
    rfl
  -- Assemble the four squares in the `homology (tateComplex _)` typing.
  have key : HomologicalComplex.homologyMap F 0 ≫
        (((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScZeroIso A)).hom ≫
            (normShortComplexZero A).moduleCatHomologyIso.hom ≫
              (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
                (normSubmodule_map_ofEq A)).symm.toModuleIso.hom)
      = (((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).hom ≫
            (normShortComplexZero B).moduleCatHomologyIso.hom ≫
              (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
                (normSubmodule_map_ofEq B)).symm.toModuleIso.hom)
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule A)
            (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ)) := by
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% sq1, reassoc_of% sq2,
      reassoc_of% sq3, sq4]
  rw [hTate]
  exact key

/-- **Degree-0 naturality bridge (`tateZeroπ` form).**  The canonical surjection
`tateZeroπ` intertwines the degree-`0` compatible-pair Tate map with the
invariants map `compatibleInvariantsMap e φ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    tateZeroπ B ≫ (tateCohomologyIsoOfCompatiblePair e φ 0).hom =
      ModuleCat.ofHom (compatibleInvariantsMap e φ) ≫ tateZeroπ A := by
  have hconj := tateCohomologyIsoOfCompatiblePair_zero_conj e φ
  -- Move `zeroIso A` to the right of the conjugation identity.
  have key : (tateCohomologyZeroIso B).inv ≫ (tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule A)
          (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ))
        ≫ (tateCohomologyZeroIso A).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]; exact hconj
  simp only [tateZeroπ]
  rw [Category.assoc, key, ← Category.assoc, ← Category.assoc]
  rfl

/-- **Element (`apply`) form of `tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair`.**
Instance-free element form used in chases where the categorical `rw` cannot fire. -/
-- blueprint.tex foundations:conj (Prop. 1.18) (element/apply form)
theorem tateCohomologyIsoOfCompatiblePair_hom_tateZeroπ_apply (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A)
    (w : B.ρ.invariants) :
    ((tateCohomologyIsoOfCompatiblePair e φ 0).hom).hom ((tateZeroπ B).hom w)
      = (tateZeroπ A).hom (compatibleInvariantsMap e φ w) := by
  have h := tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair e φ
  have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) w
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    using h'

/-!
## Degree-0 coefficient naturality of `tateZeroπ` (same group)

The analogue of `tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair` for an
*ordinary* coefficient morphism `f : A ⟶ B` in `Rep k G` (same group `G`): the
degree-`0` Tate functor map `(tateCohomologyFunctor 0).map f`, conjugated through
the presentation isos `tateCohomologyZeroIso`, is the `Submodule.mapQ` induced by
the invariants map `A^G → B^G` of `f`. This is the missing degree-`0` naturality
of `tateCohomologyZeroIso` in the coefficients.
-/

section SameGroupNaturality

variable {G : Type u} [Group G] [Finite G] {A B : Rep k G} (f : A ⟶ B)

/-- The invariants map `A^G → B^G` induced by a coefficient morphism `f : A ⟶ B`
of `G`-representations (same group): `(Rep.invariantsFunctor k G).map f`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality, degree 0)
@[implicit_reducible]
noncomputable def coeffInvariantsMap (f : A ⟶ B) :
    A.ρ.invariants →ₗ[k] B.ρ.invariants :=
  ((Rep.invariantsFunctor k G).map f).hom

omit [Finite G] in
@[simp]
lemma coeffInvariantsMap_coe (f : A ⟶ B) (x : A.ρ.invariants) :
    (coeffInvariantsMap f x : B.V) = f.hom (x : A.V) := rfl

/-- The underlying linear map of `f` intertwines the norm endomorphisms:
`f (N_G y) = N_G (f y)`. -/
lemma coeff_hom_norm (f : A ⟶ B) (y : A.V) :
    f.hom (Representation.norm A.ρ y) = Representation.norm B.ρ (f.hom y) := by
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  exact Rep.hom_comm_apply f g y

/-- `f` carries `N_G A` into `N_G B`; the well-definedness witness that lets
`coeffInvariantsMap f` descend to the degree-`0` Tate quotients. -/
lemma coeffInvariantsMap_norm_le (f : A ⟶ B) :
    normSubmodule A ≤ Submodule.comap (coeffInvariantsMap f) (normSubmodule B) := by
  rintro x ⟨y, rfl⟩
  refine ⟨f.hom y, ?_⟩
  apply Subtype.ext
  simp only [tateNormToInvariants, coeffInvariantsMap_coe]
  exact (coeff_hom_norm f y).symm

open groupCohomology in
/-- Degree-`0` component of the Tate functor map: through `cochainsIso₀`, the
degree-`0` component of `(tateComplexFunctor k G).map f` is `f`'s underlying map. -/
lemma tateComplexFunctor_map_f_zero (f : A ⟶ B) :
    ((_root_.tateComplexFunctor k G).map f).f 0 ≫ (cochainsIso₀ B).hom
      = (cochainsIso₀ A).hom ≫ f.toModuleCatHom := by
  have hf : ((_root_.tateComplexFunctor k G).map f).f 0
      = (groupCohomology.cochainsMap (MonoidHom.id G) f).f 0 := rfl
  rw [hf]
  exact groupCohomology.cochainsMap_f_0_comp_cochainsIso₀ (MonoidHom.id G) f

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 coefficient naturality bridge (conjugated `mapQ` form).**  For
`f : A ⟶ B` in `Rep k G`, the degree-`0` Tate functor map, conjugated through the
presentation isos `tateCohomologyZeroIso`, is the `Submodule.mapQ` induced by the
invariants map `coeffInvariantsMap f`. -/
theorem tateCohomologyFunctor_map_zero_conj (f : A ⟶ B) :
    (tateCohomologyZeroIso A).inv ≫
        (_root_.tateCohomologyFunctor 0).map f ≫
        (tateCohomologyZeroIso B).hom =
      ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule B)
        (coeffInvariantsMap f) (coeffInvariantsMap_norm_le f)) := by
  rw [Iso.inv_comp_eq]
  set F := (_root_.tateComplexFunctor k G).map f with hF
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-1) 0 1).map F with hFsc
  set ψ : normShortComplexZero A ⟶ normShortComplexZero B :=
    (tateComplexScZeroIso A).inv ≫ Fsc ≫ (tateComplexScZeroIso B).hom with hψ
  have hτ₂ : ψ.τ₂ = f.toModuleCatHom := by
    have hcomp : ψ.τ₂ = (cochainsIso₀ A).inv ≫ F.f 0 ≫ (cochainsIso₀ B).hom := by
      rw [hψ, hFsc]; rfl
    have hFf0 : F.f 0
        = ((cochainsIso₀ A).hom ≫ f.toModuleCatHom) ≫ (cochainsIso₀ B).inv := by
      rw [hF]
      exact (Iso.eq_comp_inv _).2 (tateComplexFunctor_map_f_zero f)
    rw [hcomp, hFf0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hker : ∀ x ∈ LinearMap.ker (normShortComplexZero A).g.hom,
      f.hom x ∈ LinearMap.ker (normShortComplexZero B).g.hom := by
    intro x hx
    have hxinv : x ∈ A.ρ.invariants := by rw [invariants_eq_ker_d₀₁ A]; exact hx
    have hmem : f.hom x ∈ B.ρ.invariants :=
      (coeffInvariantsMap f ⟨x, hxinv⟩).2
    rw [invariants_eq_ker_d₀₁ B] at hmem; exact hmem
  set fKlin : LinearMap.ker (normShortComplexZero A).g.hom →ₗ[k]
      LinearMap.ker (normShortComplexZero B).g.hom :=
    LinearMap.codRestrict _ (f.hom.toLinearMap.comp
      (LinearMap.ker (normShortComplexZero A).g.hom).subtype)
      (fun x => hker x.1 x.2) with hfKlin
  have hrange : LinearMap.range (normShortComplexZero A).moduleCatToCycles ≤
      Submodule.comap fKlin (LinearMap.range (normShortComplexZero B).moduleCatToCycles) := by
    rintro c ⟨y, rfl⟩
    refine ⟨f.hom y, ?_⟩
    apply Subtype.ext
    simp only [hfKlin, ShortComplex.moduleCatToCycles, LinearMap.codRestrict_apply]
    exact (coeff_hom_norm f y).symm
  have hcommi : ModuleCat.ofHom fKlin ≫ (normShortComplexZero B).moduleCatLeftHomologyData.i
      = (normShortComplexZero A).moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
    rw [hτ₂]; apply ModuleCat.hom_ext; ext x; rfl
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplexZero A).moduleCatLeftHomologyData
      (normShortComplexZero B).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ fKlin hrange)
      commi := hcommi
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change f.hom ((normShortComplexZero A).f.hom y)
          = (normShortComplexZero B).f.hom (ψ.τ₁ y)
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  have hTate : (_root_.tateCohomologyFunctor 0).map f
      = HomologicalComplex.homologyMap F 0 := rfl
  have sq1 : HomologicalComplex.homologyMap F 0 ≫
        ((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom
      = ((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap Fsc := by
    simp only [HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMap]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat k) (ComplexShape.up ℤ) (-1) 0 1
      (by simp) (by simp)).hom.naturality F
  have sq2 : ShortComplex.homologyMap Fsc ≫
        (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).hom
      = (ShortComplex.homologyMapIso (tateComplexScZeroIso A)).hom ≫
        ShortComplex.homologyMap ψ := by
    simp only [ShortComplex.homologyMapIso_hom]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    rw [hψ]
    simp
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplexZero B).moduleCatHomologyIso.hom
      = (normShortComplexZero A).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  have sq4 : γ.φH ≫ (Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
        (normSubmodule_map_ofEq B)).symm.toModuleIso.hom
      = (Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
        (normSubmodule_map_ofEq A)).symm.toModuleIso.hom
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule B)
          (coeffInvariantsMap f) (coeffInvariantsMap_norm_le f)) := by
    rw [hγ]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  have key : HomologicalComplex.homologyMap F 0 ≫
        (((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).hom ≫
            (normShortComplexZero B).moduleCatHomologyIso.hom ≫
              (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
                (normSubmodule_map_ofEq B)).symm.toModuleIso.hom)
      = (((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScZeroIso A)).hom ≫
            (normShortComplexZero A).moduleCatHomologyIso.hom ≫
              (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
                (normSubmodule_map_ofEq A)).symm.toModuleIso.hom)
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule B)
            (coeffInvariantsMap f) (coeffInvariantsMap_norm_le f)) := by
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% sq1, reassoc_of% sq2,
      reassoc_of% sq3, sq4]
  rw [hTate]
  exact key

/-- **Degree-0 coefficient naturality bridge (`tateZeroπ` form).**  The canonical
surjection `tateZeroπ` intertwines the degree-`0` Tate functor map with the
invariants map `coeffInvariantsMap f`. -/
theorem tateZeroπ_comp_tateCohomologyFunctor_map (f : A ⟶ B) :
    tateZeroπ A ≫ (_root_.tateCohomologyFunctor 0).map f =
      ModuleCat.ofHom (coeffInvariantsMap f) ≫ tateZeroπ B := by
  have hconj := tateCohomologyFunctor_map_zero_conj f
  have key : (tateCohomologyZeroIso A).inv ≫ (_root_.tateCohomologyFunctor 0).map f
      = ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule B)
          (coeffInvariantsMap f) (coeffInvariantsMap_norm_le f))
        ≫ (tateCohomologyZeroIso B).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]; exact hconj
  simp only [tateZeroπ]
  rw [Category.assoc, key, ← Category.assoc, ← Category.assoc]
  rfl

end SameGroupNaturality

end CFT.ProfiniteCohomology
