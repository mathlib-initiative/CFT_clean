/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility


/-!
# Part 9: concrete inverse-limit model of the degree-`0` flexibility limit

Task `class-formations-2-1-3-1-5-1-1-4-1-1`.  This module builds the concrete
`AddInvLim` model of `FlexibleFamily.flexibilityLimitZero` and identifies it with
the categorical `limit`, exactly as `tateZeroLimit`
(`CFT/ClassFormations/UniversalNormLimits.lean`) is the concrete inverse-limit
model of the degree-`0` profinite Tate limit and as
`tateProfiniteZeroInvLimIso` (`CFT/ClassFormations/TateProfiniteZeroIsoQuot.lean`)
packages that as a `ModuleCat.{u} k` isomorphism.

## Main definitions

* `FlexibleFamily.flexTateZeroLimit F` — the concrete inverse limit
  `varprojlim_U Θ⁰(G/U, A(U))` of the residual-sub degree-`0` layers
  `layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))` along the degree-`0`
  modified-deflation transitions `tateZeroSubTransition`, as an `AddSubgroup` of
  the product of the layers.  Mirrors `tateZeroLimit`.
* `FlexibleFamily.flexTateZeroLimitSub F` — its `Submodule k` refinement (the
  transitions are `k`-linear, so the coherent-family carrier is a `k`-submodule of
  the product, not merely an additive subgroup); underlying set is defeq to
  `flexTateZeroLimit`.  This carries the `k`-module structure needed to form the
  `ModuleCat.{u} k` object.
* `FlexibleFamily.flexibilityLimitZeroIsoModel F` — the `ModuleCat.{u} k`
  isomorphism `flexibilityLimitZero ≅ ModuleCat.of k ↥(flexTateZeroLimitSub)`
  identifying the categorical limit `limit F.flexibilityDiagramZero` with the
  concrete coherent-family model, with `flexibilityLimitZeroπ U` corresponding to
  evaluation at `U` (`flexibilityLimitZeroIsoModel_inv_π`).

## Reuse

The categorical `limit`/`Cone`/`IsLimit` API and `limit.isoLimitCone`
(Mathlib `CategoryTheory.Limits`), the general `AddInvLim`/`mem_AddInvLim`
(`UniversalNormLimits.lean`), and the flexible-family degree-`0` transition
infrastructure already in `DegreeZeroFlexibility.lean`
(`layerTateZeroSub`, `tateZeroSubTransition`, `flexibilityDiagramZero`,
`flexibilityLimitZero`, `flexibilityLimitZeroπ`).  Unlike
`tateProfiniteZeroInvLimIso`, no per-layer identification is needed here: the
diagram `flexibilityDiagramZero` already has the concrete layers
`ModuleCat.of k (layerTateZeroSub U)` as its objects and `tateZeroSubTransition`
as its maps, so the model iso is the standard fact that the categorical limit of
a module-valued diagram is the concrete inverse limit of coherent families.

**Deliverable-name note.**  The task states the model object as
`ModuleCat.of k (F.flexTateZeroLimit)`; since an `AddSubgroup` of a `k`-module is
not automatically a `k`-submodule, we form the `ModuleCat.{u} k` object from the
`Submodule k` refinement `flexTateZeroLimitSub` (whose carrier is defeq to
`flexTateZeroLimit`), exactly as `tateProfiniteZeroInvLimIso` uses the submodule
refinement `tateZeroLimitSub` of the additive-subgroup `tateZeroLimit`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- **The concrete degree-`0` flexibility inverse limit** `varprojlim_U Θ⁰(G/U,
A(U))`, realised as the `AddInvLim` of the residual-sub degree-`0` layers
`layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))` along the degree-`0`
modified-deflation transitions `tateZeroSubTransition` (indexed by
`OpenNormalSubgroup G` under reverse inclusion).  Mirrors `tateZeroLimit`. -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 flexibility limit)
-- blueprint.tex cf:universal-norms-lc (degree-0 column, concrete inverse limit)
noncomputable def flexTateZeroLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateZeroSub (OrderDual.ofDual U)) :=
  AddInvLim (M := fun U : (OpenNormalSubgroup G)ᵒᵈ => F.layerTateZeroSub (OrderDual.ofDual U))
    (fun _i _j hh =>
      (F.tateZeroSubTransition (OrderDual.ofDual_le_ofDual.mpr hh)).hom.toAddMonoidHom)

/-- The `Submodule k` refinement of `flexTateZeroLimit F`: the degree-`0`
flexibility inverse limit now carrying its native `k`-module structure (the
transition maps `tateZeroSubTransition` are `k`-linear, so the coherent-family
carrier is a `k`-submodule of the product, not merely an additive subgroup).
Underlying set is defeq to `flexTateZeroLimit F`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 flexibility limit as a `k`-module)
noncomputable def flexTateZeroLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateZeroSub (OrderDual.ofDual U)) where
  carrier := F.flexTateZeroLimit
  zero_mem' := (F.flexTateZeroLimit).zero_mem
  add_mem' hx hy := (F.flexTateZeroLimit).add_mem hx hy
  smul_mem' c x hx := by
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

/-- Membership in `flexTateZeroLimit` (the unfolding point of the definition): coherence of
the components under the transitions `tateZeroSubTransition`. -/
theorem mem_flexTateZeroLimit
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, F.layerTateZeroSub (OrderDual.ofDual U)} :
    x ∈ F.flexTateZeroLimit ↔ ∀ ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (hh : i ≤ j),
      (F.tateZeroSubTransition (OrderDual.ofDual_le_ofDual.mpr hh)).hom (x j) = x i :=
  Iff.rfl

theorem mem_flexTateZeroLimitSub {x} :
    x ∈ F.flexTateZeroLimitSub ↔ x ∈ F.flexTateZeroLimit := Iff.rfl

/-- Evaluation-at-`U` `k`-linear map on `↥(flexTateZeroLimitSub F)`. -/
noncomputable def flexTateZeroLimitSubEval (U : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(F.flexTateZeroLimitSub) →ₗ[k] F.layerTateZeroSub (OrderDual.ofDual U) :=
  (LinearMap.proj (φ := fun U : (OpenNormalSubgroup G)ᵒᵈ => F.layerTateZeroSub (OrderDual.ofDual U))
    U).comp (F.flexTateZeroLimitSub).subtype

@[simp]
theorem flexTateZeroLimitSubEval_apply (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(F.flexTateZeroLimitSub)) : F.flexTateZeroLimitSubEval U x = x.val U := rfl

/-- The explicit cone over the degree-`0` flexibility inverse system
`flexibilityDiagramZero` with cone point `ModuleCat.of k ↥(flexTateZeroLimitSub)`:
the leg at `V` is evaluation at `V` (no per-layer identification needed, since the
diagram objects already are the concrete layers). -/
-- blueprint.tex cf:tate-les-lc (degree-0 flexibility limit cone)
noncomputable def flexTateZeroLimitCone : Cone F.flexibilityDiagramZero where
  pt := ModuleCat.of k ↥(F.flexTateZeroLimitSub)
  π :=
    { app := fun V => ModuleCat.ofHom (F.flexTateZeroLimitSubEval (OrderDual.toDual V))
      naturality := fun V U f => by
        have h : V ≤ U := leOfHom f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hcoh := (mem_AddInvLim.mp x.property)
          (show OrderDual.toDual U ≤ OrderDual.toDual V from
            OrderDual.toDual_le_toDual.mpr h)
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        -- hcoh : (tateZeroSubTransition h).hom (x.1 (toDual V)) = x.1 (toDual U)
        change x.val (OrderDual.toDual U)
            = (F.tateZeroSubTransition h).hom (x.val (OrderDual.toDual V))
        exact hcoh.symm }

/-- The cone `flexTateZeroLimitCone` is a limit cone. -/
noncomputable def flexTateZeroLimitConeIsLimit : IsLimit F.flexTateZeroLimitCone where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun U => (s.π.app (OrderDual.ofDual U)) x, by
        refine (mem_flexTateZeroLimitSub _).mpr ?_
        intro i j h
        rw [LinearMap.toAddMonoidHom_coe]
        have hle : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
          OrderDual.ofDual_le_ofDual.mpr h
        have hw := congrArg (fun m => m x) (s.w (homOfLE hle))
        simp only [CategoryTheory.comp_apply] at hw
        -- hw : (flexibilityDiagramZero.map (homOfLE hle)) (s.π.app (ofDual j) x)
        --        = s.π.app (ofDual i) x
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

/-- **The concrete inverse-limit model of the degree-`0` flexibility limit.**  The
categorical limit `flexibilityLimitZero = limit F.flexibilityDiagramZero` is the
concrete `k`-module inverse limit `flexTateZeroLimitSub F = varprojlim_U
Θ⁰(G/U, A(U))` of coherent families, as a `ModuleCat.{u} k` isomorphism.
Mirrors `tateProfiniteZeroInvLimIso`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 flexibility limit, concrete model)
-- blueprint.tex cf:universal-norms-lc (degree-0 column, inverse-limit presentation)
noncomputable def flexibilityLimitZeroIsoModel :
    F.flexibilityLimitZero ≅ ModuleCat.of k ↥(F.flexTateZeroLimitSub) :=
  limit.isoLimitCone ⟨F.flexTateZeroLimitCone, F.flexTateZeroLimitConeIsLimit⟩

/-- Under `flexibilityLimitZeroIsoModel`, the categorical projection
`flexibilityLimitZeroπ U` corresponds to evaluation at `U`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 limit projection ↔ evaluation)
theorem flexibilityLimitZeroIsoModel_inv_π (U : OpenNormalSubgroup G) :
    F.flexibilityLimitZeroIsoModel.inv ≫ F.flexibilityLimitZeroπ U
      = ModuleCat.ofHom (F.flexTateZeroLimitSubEval (OrderDual.toDual U)) :=
  limit.isoLimitCone_inv_π ⟨F.flexTateZeroLimitCone, F.flexTateZeroLimitConeIsLimit⟩ U

end FlexibleFamily

end ClassFieldTheory
