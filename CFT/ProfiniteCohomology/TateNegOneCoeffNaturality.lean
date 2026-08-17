/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateNegOneNaturality

attribute [local instance] Fintype.ofFinite

/-!
# Part 7: Degree `-1` coefficient naturality of `modifiedHomologyZeroIsoTateNegOne`

This module supplies the plain-coefficient degree-`(-1)` naturality bridge for the
modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne : Ĥ₀(G, A) ≅ Θ⁻¹(G, A)` against an ordinary
coefficient map `f : A ⟶ B` in `Rep k G` (with `G` a fixed finite group).  It is
the identity-group analogue of the compatible-pair change-of-group bridge
`tateCohomologyIsoOfCompatiblePair_negOne_conj` in `TateNegOneNaturality.lean`.

Concretely, for `A B : Rep k G` and `f : A ⟶ B`, the degree-`(-1)` Tate map
`(_root_.tateCohomologyFunctor (-1)).map f`, conjugated by
`modifiedHomologyZeroIsoTateNegOne`, is the `Submodule.mapQ` on the norm-kernel /
augmentation quotients induced by the norm-kernel restriction of `f`'s underlying
linear map.

## Nodes

* `coeffMapNormKer f` — the linear map `{}_{N_G}A → {}_{N_G}B` obtained by
  restricting `f.hom`'s underlying map to the norm kernels (`f` is
  `G`-equivariant, so it commutes with `Representation.norm`).
* `coeffMapNormKer_augmentation_le f` — `coeffMapNormKer f` carries `I_G A ∩ {}_N A`
  into `I_G B ∩ {}_N B`, so it descends via `Submodule.mapQ` to the
  modified-homology quotients.
* `tateNegOne_coeffMap_conj f` — the degree-`(-1)` naturality bridge (conjugated
  `mapQ` form).
  -- blueprint.tex foundations:tate-def (Def. 1.11) — functoriality of `Ĥ⁻¹`
-/

open CategoryTheory Rep Representation groupCohomology groupHomology
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G]

/-- **The underlying linear map of a coefficient map `f : A ⟶ B` intertwines the
norm endomorphisms.**  `f (N_G y) = N_G (f y)`: sum `f`'s `G`-equivariance
(`hom_comm_apply`) over `G`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma coeffMap_hom_norm {A B : Rep k G} (f : A ⟶ B) (y : A.V) :
    f.hom (Representation.norm A.ρ y) = Representation.norm B.ρ (f.hom y) := by
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl (fun g _ => Rep.hom_comm_apply f g y)

omit [Finite G] in
/-- **`f` carries `I_G A` into `I_G B`.**  The underlying linear map of `f` sends
the augmentation submodule `I_G A = ⟨σ·a - a⟩` into `I_G B`: for a generator
`A.ρ g y - y`, `f (A.ρ g y - y) = B.ρ g (f y) - f y ∈ I_G B` by `f`-equivariance. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma coeffMap_coinvariantsKer_le {A B : Rep k G} (f : A ⟶ B) :
    Representation.Coinvariants.ker A.ρ ≤
      Submodule.comap f.hom.toLinearMap (Representation.Coinvariants.ker B.ρ) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, y⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hc := Rep.hom_comm_apply f g y
  have heq : f.hom.toLinearMap ((A.ρ g) y - y)
      = (B.ρ g) (f.hom y) - f.hom y := by
    rw [map_sub]
    exact congrArg (· - f.hom y) hc
  rw [heq]
  exact Representation.Coinvariants.sub_mem_ker g (f.hom y)

/-- **The norm-kernel map induced by a coefficient map `f : A ⟶ B`.**  The
underlying linear map of `f` sends the norm kernel `{}_{N_G}A` into `{}_{N_G}B`
(norm-compatibility, `coeffMap_hom_norm`), giving a `k`-linear map
`{}_{N_G}A → {}_{N_G}B`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
noncomputable def coeffMapNormKer {A B : Rep k G} (f : A ⟶ B) :
    normKer A →ₗ[k] normKer B :=
  (f.hom.toLinearMap ∘ₗ (normKer A).subtype).codRestrict (normKer B)
    (fun x => by
      have hx : Representation.norm A.ρ (x : A.V) = 0 :=
        LinearMap.mem_ker.1
          (show (x : A.V) ∈ LinearMap.ker (Representation.norm A.ρ) from x.2)
      change f.hom ((normKer A).subtype x) ∈ LinearMap.ker (Representation.norm B.ρ)
      rw [LinearMap.mem_ker, ← coeffMap_hom_norm]
      simp only [Submodule.subtype_apply, hx, map_zero])

@[simp]
lemma coeffMapNormKer_coe {A B : Rep k G} (f : A ⟶ B) (x : normKer A) :
    (coeffMapNormKer f x : B.V) = f.hom (x : A.V) := rfl

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` bridge.**  The
norm-kernel map `coeffMapNormKer f` carries the augmentation part
`(I_G A).comap {}_N A` into `(I_G B).comap {}_N B`, so it descends to the
modified-homology quotients `{}_N A / I_G A → {}_N B / I_G B`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma coeffMapNormKer_augmentation_le {A B : Rep k G} (f : A ⟶ B) :
    (Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype ≤
      Submodule.comap (coeffMapNormKer f)
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    coeffMapNormKer_coe]
  exact coeffMap_coinvariantsKer_le f hx

open groupHomology in
/-- **Degree-`(-1)` component of the coefficient Tate chain map.**  Through
`chainsIso₀`, the degree-`(-1)` component of `tateComplex.map f` (the
negative-degree slice is inhomogeneous chains) is the underlying map of `f`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma tateComplex_map_f_negOne {A B : Rep k G} (f : A ⟶ B) :
    (tateComplex.map f).f (-1) ≫ (chainsIso₀ B).hom
      = (chainsIso₀ A).hom ≫ f.toModuleCatHom := by
  have hf : (tateComplex.map f).f (-1)
      = (groupHomology.chainsMap (MonoidHom.id G) f).f 0 := rfl
  rw [hf]
  erw [groupHomology.chainsMap_f_0_comp_chainsIso₀]

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`(-1)` coefficient-naturality bridge (conjugated `mapQ` form).**  For
`A B : Rep k G` and `f : A ⟶ B`, the degree-`(-1)` Tate map
`(_root_.tateCohomologyFunctor (-1)).map f`, conjugated through the modified-homology
presentation `modifiedHomologyZeroIsoTateNegOne`, is the `Submodule.mapQ` on the
norm-kernel / augmentation quotients induced by the norm-kernel map
`coeffMapNormKer f`.

The composition direction is `.hom ≫ … ≫ .inv`, the type-correct form: `M(A).hom`
sends `Ĥ₀(G,A) → Θ⁻¹(G,A)`, the middle map sends `Θ⁻¹(G,A) → Θ⁻¹(G,B)`, and
`M(B).inv` sends `Θ⁻¹(G,B) → Ĥ₀(G,B)`, so the composite is `Ĥ₀(G,A) → Ĥ₀(G,B)`,
matching the `Submodule.mapQ`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem tateNegOne_coeffMap_conj {A B : Rep k G} (f : A ⟶ B) :
    (modifiedHomologyZeroIsoTateNegOne A).hom ≫
        (_root_.tateCohomologyFunctor (-1)).map f ≫
        (modifiedHomologyZeroIsoTateNegOne B).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
        (coeffMapNormKer f) (coeffMapNormKer_augmentation_le f)) := by
  -- Reduce `M(A).hom ≫ X = mapQ` to `X = M(A).inv ≫ mapQ`.
  rw [← Iso.eq_inv_comp]
  -- The underlying tate chain map `F` and its degree-`(-1)` short complex.
  set F := tateComplex.map f with hF
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-2) (-1) 0).map F with hFsc
  -- The induced short-complex map on the `{}_N A / I_G A` presentation slice.
  set ψ : normShortComplex A ⟶ normShortComplex B :=
    (tateComplexScNegOneIso A).inv ≫ Fsc ≫ (tateComplexScNegOneIso B).hom with hψ
  -- `ψ.τ₂` is exactly `f`'s underlying map.
  have hτ₂ : ψ.τ₂ = f.toModuleCatHom := by
    have hcomp : ψ.τ₂ = (chainsIso₀ A).inv ≫ F.f (-1) ≫ (chainsIso₀ B).hom := by
      rw [hψ, hFsc]; rfl
    have hFf : F.f (-1)
        = ((chainsIso₀ A).hom ≫ f.toModuleCatHom) ≫ (chainsIso₀ B).inv := by
      rw [hF]
      exact (Iso.eq_comp_inv _).2 (tateComplex_map_f_negOne f)
    rw [hcomp, hFf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- `f.hom` sends `ker (N A)` into `ker (N B)`.
  have hker : ∀ x ∈ LinearMap.ker (normShortComplex A).g.hom,
      f.hom x ∈ LinearMap.ker (normShortComplex B).g.hom := by
    intro x hx
    change Representation.norm A.ρ x = 0 at hx
    change Representation.norm B.ρ (f.hom x) = 0
    rw [← coeffMap_hom_norm, hx, map_zero]
  -- The induced map on cycles `ker (N A) → ker (N B)`.
  set fKlin : LinearMap.ker (normShortComplex A).g.hom →ₗ[k]
      LinearMap.ker (normShortComplex B).g.hom :=
    LinearMap.codRestrict _ (f.hom.toLinearMap.comp
      (LinearMap.ker (normShortComplex A).g.hom).subtype)
      (fun x => hker x.1 x.2) with hfKlin
  -- The induced map carries boundaries to boundaries.
  have hrange : LinearMap.range (normShortComplex A).moduleCatToCycles ≤
      Submodule.comap fKlin (LinearMap.range (normShortComplex B).moduleCatToCycles) := by
    intro c hc
    rw [normShortComplex_range_toCycles, Submodule.mem_comap, Submodule.subtype_apply] at hc
    rw [Submodule.mem_comap, normShortComplex_range_toCycles, Submodule.mem_comap,
      Submodule.subtype_apply]
    exact coeffMap_coinvariantsKer_le f hc
  -- Commutation of `fKlin` with the kernel inclusions.
  have hcommi : ModuleCat.ofHom fKlin ≫ (normShortComplex B).moduleCatLeftHomologyData.i
      = (normShortComplex A).moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
    rw [hτ₂]; apply ModuleCat.hom_ext; ext x; rfl
  -- The left-homology map data for `ψ` on the concrete module presentations.
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplex A).moduleCatLeftHomologyData
      (normShortComplex B).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ fKlin hrange)
      commi := hcommi
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change f.hom ((normShortComplex A).f.hom y)
          = (normShortComplex B).f.hom (ψ.τ₁ y)
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  have hTate : (_root_.tateCohomologyFunctor (-1)).map f
      = HomologicalComplex.homologyMap F (-1) := rfl
  -- Shared `ComplexShape` proof obligations for `homologyIsoSc'`.
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  -- Naturality square of `homologyIsoSc'`.
  have sq1 : HomologicalComplex.homologyMap F (-1) ≫
        ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
        ShortComplex.homologyMap Fsc := by
    exact (HomologicalComplex.homologyFunctorIso' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0
      hprev hnext).hom.naturality F
  -- Naturality square of `homologyMapIso (tateComplexScNegOneIso _)`.
  have sq2 : ShortComplex.homologyMap Fsc ≫
        (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).hom
      = (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom ≫
        ShortComplex.homologyMap ψ := by
    simp only [ShortComplex.homologyMapIso_hom]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    rw [hψ]
    simp
  -- Naturality square of `moduleCatHomologyIso`.
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplex B).moduleCatHomologyIso.hom
      = (normShortComplex A).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  -- The `modifiedHomologyZeroIsoNormShortComplexH` quotient relabel square.
  have sq4 : γ.φH ≫ (modifiedHomologyZeroIsoNormShortComplexH B).inv
      = (modifiedHomologyZeroIsoNormShortComplexH A).inv ≫
        ModuleCat.ofHom (Submodule.mapQ
          ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
          ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
          (coeffMapNormKer f) (coeffMapNormKer_augmentation_le f)) := by
    rw [hγ]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  -- Assemble the four squares in the `homology (tateComplex _)` typing.
  have key : HomologicalComplex.homologyMap F (-1) ≫
        (((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).hom ≫
            (normShortComplex B).moduleCatHomologyIso.hom ≫
              (modifiedHomologyZeroIsoNormShortComplexH B).inv)
      = ((((tateComplex A).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
          (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom ≫
            (normShortComplex A).moduleCatHomologyIso.hom ≫
              (modifiedHomologyZeroIsoNormShortComplexH A).inv))
        ≫ ModuleCat.ofHom (Submodule.mapQ
            ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
            ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
            (coeffMapNormKer f) (coeffMapNormKer_augmentation_le f)) := by
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% sq1, reassoc_of% sq2,
      reassoc_of% sq3, sq4]
  -- Unfold the two presentation isos; the seam types are defeq to `key`'s.
  simp only [modifiedHomologyZeroIsoTateNegOne, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  exact key

end CFT.ProfiniteCohomology
