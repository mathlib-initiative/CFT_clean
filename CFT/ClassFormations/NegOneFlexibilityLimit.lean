/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RestrictedDeflationTransition
import CFT.ClassFormations.DegreeZeroFlexibilityLimit

/-!
# Part 9: A(U)-side degree-`(-1)` per-layer presentation and concrete inverse-limit model

Task `class-formations-5-3-3-1-2-1`.  This module is the degree-`(-1)`, `A(U)`-side
analogue of the concrete-model layer of the `i = 0` chain
(`DegreeZeroFlexibilityLimit.lean`).  It builds:

* `FlexibleFamily.layerTateNegOneSub F U` — the per-layer degree-`(-1)`
  presentation of the residual layer, the `ModuleCat.{u} k` iso
  `Θ⁻¹(G/U, A(U)) = (tateCohomologyFunctor (-1)).obj (F.residualRep U)
    ≅ ModuleCat.of k (normKer(A(U)) ⧸ augSub(A(U)))`, the inverse of the
  modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`
  (`ModifiedHomologyZero.lean`) at `F.residualRep U`
  (`= Rep.subrepresentation (Rep.quotientToInvariants A U) (F.sub U) …`, i.e. `S_U := F.sub U`).
* `FlexibleFamily.negOneSubTransition F h` — the induced transition on those
  quotient layers, the `Submodule.mapQ` of the restricted coefficient norm
  `restrictedCoeffNormKer` (`RestrictedDeflation.lean`), compatible via the
  per-layer iso with `F.transition h (-1)` (mirror `tateZeroSubTransition` /
  `restrictedDeflationTransition_negOne`), with `map_id` / `map_comp` laws.
* `FlexibleFamily.negOneQuotDiagram F` — the concrete quotient inverse system.
* `FlexibleFamily.flexTateNegOneLimit(Sub) F` — the concrete `AddInvLim` (and its
  `Submodule k` refinement) of the quotient layers along `negOneSubTransition`
  (mirror `flexTateZeroLimit(Sub)`).
* `FlexibleFamily.flexibilityLimitNegOneIsoModel F hi` — the `ModuleCat.{u} k` iso
  `F.flexibilityLimit (-1) hi ≅ ModuleCat.of k ↥(flexTateNegOneLimitSub)`, with the
  projection-↔-evaluation lemma `flexibilityLimitNegOneIsoModel_inv_π`
  (mirror `flexibilityLimitZeroIsoModel` / `_inv_π`).

## Reuse

Unlike the `i = 0` model (whose diagram objects are already concrete quotients),
here the flexibility diagram `flexibilityDiagram (-1) hi` has the abstract Tate
objects `Θ⁻¹(G/U, A(U))` as objects.  We therefore build the concrete model in two
steps, exactly as `tateProfiniteZeroInvLimIso` does with a per-layer
identification: transport `flexibilityDiagram (-1) hi` across the per-layer isos
`layerTateNegOneSub` to the concrete quotient diagram `negOneQuotDiagram`
(`HasLimit.isoOfNatIso`), then identify `limit negOneQuotDiagram` with the concrete
`AddInvLim` model by the standard module-valued-limit cone (copied from
`DegreeZeroFlexibilityLimit.lean`).
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ProfiniteCohomology
open Representation

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- The concrete degree-`(-1)` quotient model of the residual layer `Θ⁻¹(G/U, A(U))`:
`normKer(A(U)) ⧸ augSub(A(U))`, where `normKer(A(U)) = ker N_{G/U}` on `A(U)` and
`augSub(A(U)) = (I_{G/U} A(U)).comap normKer.subtype` is the augmentation part.
This is definitionally `CFT.ProfiniteCohomology.modifiedHomologyZero (F.residualRep U)`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side per-layer quotient model)
noncomputable abbrev layerTateNegOneQuot (U : OpenNormalSubgroup G) : Type u :=
  ↥(ProfiniteCohomology.normKer (F.residualRep U)) ⧸
    (Representation.Coinvariants.ker (F.residualRep U).ρ).comap
      (ProfiniteCohomology.normKer (F.residualRep U)).subtype

/-- **The A(U)-side degree-`(-1)` per-layer presentation** (deliverable 1):
the `ModuleCat.{u} k` iso
`Θ⁻¹(G/U, A(U)) = (tateCohomologyFunctor (-1)).obj (F.residualRep U)
  ≅ ModuleCat.of k (normKer(A(U)) ⧸ augSub(A(U)))`,
the inverse of the degree-`(-1)` modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne` at `F.residualRep U` (`S_U := F.sub U`). -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side per-layer presentation)
noncomputable def layerTateNegOneSub (U : OpenNormalSubgroup G) :
    (tateCohomologyFunctor (-1)).obj (F.residualRep U) ≅
      ModuleCat.of k (F.layerTateNegOneQuot U) :=
  (ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne (F.residualRep U)).symm

-- An iso relabel (the inverse of `modifiedHomologyZeroIsoTateNegOne` at the residual layer):
-- tagged so `transition_eq_conj` reads its components at `.implicit`.
attribute [implicit_reducible] layerTateNegOneSub

/-- **The A(U)-side degree-`(-1)` modified-deflation transition on the quotient
layers** (deliverable 2): the `Submodule.mapQ` of the restricted coefficient norm
`restrictedCoeffNormKer` (coefficient `N_{U/V}`) instantiated at `S_· := F.sub ·`,
descending to the modified-homology quotients via
`restrictedCoeffNormKer_augmentation_le`.  Mirror `tateZeroSubTransition`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side modified-deflation transition)
noncomputable def negOneSubTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ModuleCat.of k (F.layerTateNegOneQuot V) ⟶ ModuleCat.of k (F.layerTateNegOneQuot U) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _
    (restrictedCoeffNormKer h (F.sub V) (F.sub U)
      (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h))
    (restrictedCoeffNormKer_augmentation_le h (F.sub V) (F.sub U)
      (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h))

-- A transparent wrapper (`ModuleCat.ofHom` of the `Submodule.mapQ` of known maps): tagged so
-- `transition_eq_conj` identifies it with `restrictedDeflationTateNegOne` at `.implicit`.
attribute [implicit_reducible] negOneSubTransition

/-- **Compatibility of the per-layer iso with the abstract transition**: the
abstract modified-deflation transition `F.transition h (-1)` conjugates, through
the per-layer presentations, to the concrete quotient transition
`negOneSubTransition`.  This is `restrictedDeflationTransition_negOne` /
`restrictedDeflationTateNegOne` read through `layerTateNegOneSub`. -/
-- blueprint.tex cf:flexibility (per-layer iso ↔ abstract transition, i = -1)
theorem transition_eq_conj {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hi : (-1 : ℤ) ≤ -1) :
    F.transition h (-1) hi
      = (F.layerTateNegOneSub V).hom ≫ F.negOneSubTransition h
          ≫ (F.layerTateNegOneSub U).inv := by
  have hT : F.transition h (-1) hi
      = restrictedDeflationTateNegOne h (F.sub V) (F.sub U)
          (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) := by
    change restrictedDeflationTransition h (F.sub V) (F.sub U)
        (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) (-1) hi = _
    rw [restrictedDeflationTransition_negOne]
  rw [hT]
  rfl

/-- Inverse form of `transition_eq_conj`: the concrete quotient transition
conjugates back to the abstract transition. -/
-- blueprint.tex cf:flexibility (concrete transition ↔ abstract, i = -1)
theorem negOneSubTransition_eq_conj {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hi : (-1 : ℤ) ≤ -1) :
    F.negOneSubTransition h
      = (F.layerTateNegOneSub V).inv ≫ F.transition h (-1) hi
          ≫ (F.layerTateNegOneSub U).hom := by
  rw [transition_eq_conj F h hi]; simp

/-- **Identity/`map_id` law** for the concrete quotient transition. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side transition, identity)
theorem negOneSubTransition_self (U : OpenNormalSubgroup G) :
    F.negOneSubTransition (le_refl U) = 𝟙 _ := by
  rw [negOneSubTransition_eq_conj F (le_refl U) (by norm_num),
    F.transition_self (-1) (by norm_num)]
  simp

/-- **Composition/`map_comp` law** for the concrete quotient transition. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side transition, composition)
theorem negOneSubTransition_comp {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    F.negOneSubTransition h₁ ≫ F.negOneSubTransition h₂
      = F.negOneSubTransition (h₁.trans h₂) := by
  rw [negOneSubTransition_eq_conj F h₁ (by norm_num),
    negOneSubTransition_eq_conj F h₂ (by norm_num),
    negOneSubTransition_eq_conj F (h₁.trans h₂) (by norm_num),
    ← F.transition_comp h₁ h₂ (-1) (by norm_num)]
  simp

/-- **The A(U)-side degree-`(-1)` concrete quotient inverse system**: the functor
`U ↦ normKer(A(U)) ⧸ augSub(A(U))` on `OpenNormalSubgroup G`, with transition maps
`negOneSubTransition`.  Mirror `flexibilityDiagramZero`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side concrete inverse system)
noncomputable def negOneQuotDiagram : OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (F.layerTateNegOneQuot U)
  map {_V _U} f := F.negOneSubTransition (leOfHom f)
  map_id U := F.negOneSubTransition_self U
  map_comp _ _ := (F.negOneSubTransition_comp _ _).symm

-- `Functor.mk` of the known quotient layers and the known transitions `negOneSubTransition`.
attribute [implicit_reducible] negOneQuotDiagram

/-- **Per-layer natural iso** `flexibilityDiagram (-1) hi ≅ negOneQuotDiagram`,
with component at `U` the per-layer presentation `layerTateNegOneSub U` and
naturality `transition_eq_conj`. -/
-- blueprint.tex cf:flexibility (i = -1 per-layer natural iso of diagrams)
noncomputable def flexibilityDiagramNegOneIso (hi : (-1 : ℤ) ≤ -1) :
    F.flexibilityDiagram (-1) hi ≅ F.negOneQuotDiagram :=
  NatIso.ofComponents (fun U => F.layerTateNegOneSub U)
    (fun {V U} f => by
      change F.transition (leOfHom f) (-1) hi ≫ (F.layerTateNegOneSub U).hom
        = (F.layerTateNegOneSub V).hom ≫ F.negOneSubTransition (leOfHom f)
      rw [transition_eq_conj F (leOfHom f) hi]
      simp)

-- An iso relabel (`NatIso.ofComponents` of the per-layer presentations `layerTateNegOneSub`).
attribute [implicit_reducible] flexibilityDiagramNegOneIso

/-- **The concrete degree-`(-1)` flexibility inverse limit** `varprojlim_U
Θ⁻¹(G/U, A(U))`, realised as the `AddInvLim` of the quotient layers
`normKer(A(U)) ⧸ augSub(A(U))` along `negOneSubTransition`.  Mirror
`flexTateZeroLimit`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side concrete inverse limit)
noncomputable def flexTateNegOneLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateNegOneQuot (OrderDual.ofDual U)) :=
  AddInvLim (M := fun U : (OpenNormalSubgroup G)ᵒᵈ => F.layerTateNegOneQuot (OrderDual.ofDual U))
    (fun _i _j hh =>
      (F.negOneSubTransition (OrderDual.ofDual_le_ofDual.mpr hh)).hom.toAddMonoidHom)

/-- The `Submodule k` refinement of `flexTateNegOneLimit F` (the transitions are
`k`-linear).  Underlying set is defeq to `flexTateNegOneLimit F`.  Mirror
`flexTateZeroLimitSub`. -/
-- blueprint.tex cf:flexibility (i = -1 flexibility limit as a `k`-module)
noncomputable def flexTateNegOneLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateNegOneQuot (OrderDual.ofDual U)) where
  carrier := F.flexTateNegOneLimit
  zero_mem' := (F.flexTateNegOneLimit).zero_mem
  add_mem' hx hy := (F.flexTateNegOneLimit).add_mem hx hy
  smul_mem' c x hx := by
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

/-- Membership in `flexTateNegOneLimit` (the unfolding point of the `AddInvLim`), stated with
`.hom` rather than `toAddMonoidHom`. -/
theorem mem_flexTateNegOneLimit
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateNegOneQuot (OrderDual.ofDual U)} :
    x ∈ F.flexTateNegOneLimit ↔ ∀ ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (hh : i ≤ j),
      (F.negOneSubTransition (OrderDual.ofDual_le_ofDual.mpr hh)).hom (x j) = x i :=
  Iff.rfl

theorem mem_flexTateNegOneLimitSub {x} :
    x ∈ F.flexTateNegOneLimitSub ↔ x ∈ F.flexTateNegOneLimit := Iff.rfl

-- `OrderDual` seam: the carrier `∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOneQuot (ofDual U)`
-- matches the evaluated family only at default transparency (`OrderDual.ofDual` is `Equiv.refl`).
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation-at-`U` `k`-linear map on `↥(flexTateNegOneLimitSub F)`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the composite `LinearMap.proj U ∘ₗ subtype` of
-- named maps.
@[implicit_reducible]
noncomputable def flexTateNegOneLimitSubEval (U : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(F.flexTateNegOneLimitSub) →ₗ[k] F.layerTateNegOneQuot (OrderDual.ofDual U) :=
  (LinearMap.proj U).comp (F.flexTateNegOneLimitSub).subtype

-- `OrderDual` seam: the carrier `∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOneQuot (ofDual U)`
-- matches the evaluated family only at default transparency (`OrderDual.ofDual` is `Equiv.refl`).
set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem flexTateNegOneLimitSubEval_apply (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(F.flexTateNegOneLimitSub)) : F.flexTateNegOneLimitSubEval U x = x.1 U := rfl

-- `OrderDual` seam: the carrier `∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOneQuot (ofDual U)`
-- matches the evaluated family only at default transparency (`OrderDual.ofDual` is `Equiv.refl`).
set_option backward.isDefEq.respectTransparency.types false in
/-- The explicit cone over the concrete quotient inverse system `negOneQuotDiagram`
with cone point `ModuleCat.of k ↥(flexTateNegOneLimitSub)`; the leg at `V` is
evaluation at `V`.  Mirror `flexTateZeroLimitCone`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side concrete limit cone)
noncomputable def negOneQuotLimitCone : Cone F.negOneQuotDiagram where
  pt := ModuleCat.of k ↥(F.flexTateNegOneLimitSub)
  π :=
    { app := fun V => ModuleCat.ofHom (F.flexTateNegOneLimitSubEval (OrderDual.toDual V))
      naturality := fun V U f => by
        have h : V ≤ U := leOfHom f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hcoh := (mem_AddInvLim.mp x.2)
          (show OrderDual.toDual U ≤ OrderDual.toDual V from
            OrderDual.toDual_le_toDual.mpr h)
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        change x.1 (OrderDual.toDual U)
            = (F.negOneSubTransition h).hom (x.1 (OrderDual.toDual V))
        exact hcoh.symm }

-- `OrderDual` seam: the carrier `∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOneQuot (ofDual U)`
-- matches the evaluated family only at default transparency (`OrderDual.ofDual` is `Equiv.refl`).
set_option backward.isDefEq.respectTransparency.types false in
/-- The cone `negOneQuotLimitCone` is a limit cone.  Mirror
`flexTateZeroLimitConeIsLimit`. -/
noncomputable def negOneQuotLimitConeIsLimit : IsLimit F.negOneQuotLimitCone where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun U => (s.π.app (OrderDual.ofDual U)) x, by
        rw [mem_flexTateNegOneLimitSub]
        intro i j h
        rw [LinearMap.toAddMonoidHom_coe]
        have hle : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
          OrderDual.ofDual_le_ofDual.mpr h
        have hw := congrArg (fun m => m x) (s.w (homOfLE hle))
        simp only [CategoryTheory.comp_apply] at hw
        exact hw⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext U
        exact map_add (s.π.app (OrderDual.ofDual U)).hom x y
      map_smul' := fun r x => by
        apply Subtype.ext; funext U
        exact (s.π.app (OrderDual.ofDual U)).hom.map_smul r x }
  fac s V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    have hU := congrArg (fun mm => mm x) (hm (OrderDual.ofDual U))
    exact hU

/-- The categorical `limit negOneQuotDiagram` is the concrete `AddInvLim` model. -/
-- blueprint.tex cf:flexibility (i = -1 concrete-quotient limit model)
noncomputable def negOneQuotLimitIsoModel :
    limit F.negOneQuotDiagram ≅ ModuleCat.of k ↥(F.flexTateNegOneLimitSub) :=
  limit.isoLimitCone ⟨F.negOneQuotLimitCone, F.negOneQuotLimitConeIsLimit⟩

theorem negOneQuotLimitIsoModel_inv_π (U : OpenNormalSubgroup G) :
    F.negOneQuotLimitIsoModel.inv ≫ limit.π F.negOneQuotDiagram U
      = ModuleCat.ofHom (F.flexTateNegOneLimitSubEval (OrderDual.toDual U)) :=
  limit.isoLimitCone_inv_π ⟨F.negOneQuotLimitCone, F.negOneQuotLimitConeIsLimit⟩ U

/-- **The concrete inverse-limit model of the degree-`(-1)` flexibility limit**
(deliverable 4): the categorical limit `flexibilityLimit (-1) hi
= limit (flexibilityDiagram (-1) hi)` is the concrete `k`-module inverse limit
`flexTateNegOneLimitSub F = varprojlim_U Θ⁻¹(G/U, A(U))` of coherent families,
as a `ModuleCat.{u} k` isomorphism.  Mirror `flexibilityLimitZeroIsoModel`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side concrete model)
noncomputable def flexibilityLimitNegOneIsoModel (hi : (-1 : ℤ) ≤ -1) :
    F.flexibilityLimit (-1) hi ≅ ModuleCat.of k ↥(F.flexTateNegOneLimitSub) :=
  HasLimit.isoOfNatIso (F.flexibilityDiagramNegOneIso hi) ≪≫ F.negOneQuotLimitIsoModel

/-- Under `flexibilityLimitNegOneIsoModel`, the categorical projection
`flexibilityLimitπ (-1) hi U` corresponds to evaluation at `U` followed by the
inverse per-layer presentation `(layerTateNegOneSub U).inv`.  Mirror
`flexibilityLimitZeroIsoModel_inv_π`. -/
-- blueprint.tex cf:flexibility (i = -1 limit projection ↔ evaluation)
theorem flexibilityLimitNegOneIsoModel_inv_π (hi : (-1 : ℤ) ≤ -1)
    (U : OpenNormalSubgroup G) :
    (F.flexibilityLimitNegOneIsoModel hi).inv ≫ F.flexibilityLimitπ (-1) hi U
      = ModuleCat.ofHom (F.flexTateNegOneLimitSubEval (OrderDual.toDual U))
          ≫ (F.layerTateNegOneSub U).inv := by
  rw [flexibilityLimitNegOneIsoModel, Iso.trans_inv, Category.assoc]
  change F.negOneQuotLimitIsoModel.inv ≫ (HasLimit.isoOfNatIso _).inv
      ≫ limit.π (F.flexibilityDiagram (-1) hi) U = _
  rw [HasLimit.isoOfNatIso_inv_π, ← Category.assoc,
    negOneQuotLimitIsoModel_inv_π]
  rfl

end FlexibleFamily

end CFT.ClassFormations
