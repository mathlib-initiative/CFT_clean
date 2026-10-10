/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateNegOneIso


/-!
# `cf:flexibility` (i = -1): inverse-limit presentation of `Θ⁻¹(G,A)`

Task `class-formations-5-3-3-1-1-2`.  This module is the degree-`(-1)` analogue of
the inverse-limit block of `TateProfiniteZeroIsoQuot.lean`
(`tateProfiniteZeroInvLimIso`).  It exhibits the concrete degree-`(-1)`
profinite Tate inverse limit `tateNegOneLimitSub A` (the `Submodule k` refinement
of `tateNegOneLimit A`) as a limit cone over the degree-`(-1)` deflation diagram
`tateProfiniteDiagram A (-1)`, using the per-layer isos
`profiniteLayerTateNegOneIso` and their naturality
`profiniteLayerTateNegOneIso_naturality`, and packages the result as

```
  tateProfiniteNegOneInvLimIso (A : Rep k G) :
      tateProfinite A (-1) ≅ ModuleCat.of k ↥(tateNegOneLimitSub A)
```

-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-! ## The `k`-submodule inverse limit `tateNegOneLimitSub` -/

/-- The `Submodule k` refinement of `tateNegOneLimit A`: the concrete degree-`(-1)`
profinite Tate inverse limit `varprojlim_U Θ⁻¹(G/U,A^U)`, now carrying its native
`k`-module structure (the transition maps `tateNegOneTransition` are `k`-linear,
so the coherent-family carrier is a `k`-submodule of the product, not merely an
additive subgroup).  Underlying set is defeq to `tateNegOneLimit A`. -/
-- blueprint.tex cf:flexibility (`Θ⁻¹(G,A)` as a `k`-module inverse limit)
noncomputable def tateNegOneLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOne A (OrderDual.ofDual U)) where
  carrier := tateNegOneLimit A
  zero_mem' := (tateNegOneLimit A).zero_mem
  add_mem' hx hy := (tateNegOneLimit A).add_mem hx hy
  smul_mem' c x hx := by
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_tateNegOneLimitSub {x} :
    x ∈ tateNegOneLimitSub A ↔ x ∈ tateNegOneLimit A := Iff.rfl

/-- Evaluation-at-`U` `k`-linear map on `↥(tateNegOneLimitSub A)`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the composite `LinearMap.proj U ∘ₗ subtype` of
-- named maps.
@[implicit_reducible]
noncomputable def tateNegOneLimitSubEval (U : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(tateNegOneLimitSub A) →ₗ[k] layerTateNegOne A (OrderDual.ofDual U) :=
  (LinearMap.proj U).comp (tateNegOneLimitSub A).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateNegOneLimitSubEval_apply (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(tateNegOneLimitSub A)) : tateNegOneLimitSubEval A U x = x.1 U := rfl

/-! ## The inverse-limit presentation cone -/

/-- The explicit cone over the degree-`(-1)` deflation inverse system
`tateProfiniteDiagram A (-1)` with cone point
`ModuleCat.of k ↥(tateNegOneLimitSub A)`: the leg at `V` is evaluation at `V`
followed by the inverse of the per-layer Tate identification
`profiniteLayerTateNegOneIso`.

`@[implicit_reducible]`: a transparent wrapper — a `Cone` literal whose point is
`ModuleCat.of k ↥(tateNegOneLimitSub A)` and whose legs are named maps (the naturality field is
a proof), so `(tateNegOneLimitCone A).pt` and `.π.app V` reduce at `.implicit` transparency. -/
@[implicit_reducible]
noncomputable def tateNegOneLimitCone :
    Cone (tateProfiniteDiagram A (-1) (by norm_num : (-1 : ℤ) ≤ 0)) where
  pt := ModuleCat.of k ↥(tateNegOneLimitSub A)
  π :=
    { app := fun V =>
        ModuleCat.ofHom (tateNegOneLimitSubEval A (OrderDual.toDual V))
          ≫ (profiniteLayerTateNegOneIso A V).inv
      naturality := fun V U f => by
        have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f) hx
        have h : V ≤ U := hVU
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        -- transition compatibility via the per-layer naturality lemma
        -- BUMP (A.1, translation 4): `simp only [comp_apply] at hnat` no longer fires across
        -- the `tateCohomology _ (-1)` presentation seam; state the pointwise form (it is `rfl`).
        have hnat : (profiniteLayerTateNegOneIso A U).hom
              ((tateProfiniteTransition A hVU (-1) (by norm_num : (-1 : ℤ) ≤ 0))
                ((profiniteLayerTateNegOneIso A V).inv (x.1 (OrderDual.toDual V))))
            = tateNegOneTransition (A := A) h (x.1 (OrderDual.toDual V)) :=
          congrArg (fun m => m (x.1 (OrderDual.toDual V)))
            (profiniteLayerTateNegOneIso_naturality A hVU h)
        -- coherence of the family: `tateNegOneTransition h (x_V) = x_U`
        have hcoh := (mem_AddInvLim.mp x.2)
          (show OrderDual.toDual U ≤ OrderDual.toDual V from
            OrderDual.toDual_le_toDual.mpr h)
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        -- `hcoh : tateNegOneTransition h (x_V) = x_U`
        change (profiniteLayerTateNegOneIso A U).inv (x.1 (OrderDual.toDual U))
            = (tateProfiniteTransition A hVU (-1) (by norm_num : (-1 : ℤ) ≤ 0))
              ((profiniteLayerTateNegOneIso A V).inv (x.1 (OrderDual.toDual V)))
        have h2 := congrArg (fun z => (profiniteLayerTateNegOneIso A U).inv z) hnat
        rw [(profiniteLayerTateNegOneIso A U).hom_inv_id_apply] at h2
        rw [← hcoh]
        exact h2.symm }

/-- Section thread from a cone `s`: transport each component through
`profiniteLayerTateNegOneIso`. -/
noncomputable def tateNegOneSectionFun
    (s : Cone (tateProfiniteDiagram A (-1) (by norm_num : (-1 : ℤ) ≤ 0))) (x : s.pt)
    (U : (OpenNormalSubgroup G)ᵒᵈ) : layerTateNegOne A (OrderDual.ofDual U) :=
  (profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).hom
    ((s.π.app (OrderDual.ofDual U)) x)

omit [TotallyDisconnectedSpace G] in
theorem tateNegOneSectionFun_mem
    (s : Cone (tateProfiniteDiagram A (-1) (by norm_num : (-1 : ℤ) ≤ 0))) (x : s.pt) :
    (fun U => tateNegOneSectionFun A s x U) ∈ tateNegOneLimitSub A := by
  rw [mem_tateNegOneLimitSub, tateNegOneLimit, mem_AddInvLim]
  intro i j h
  have hle : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
    OrderDual.ofDual_le_ofDual.mpr h
  have hsub : ((OrderDual.ofDual j : OpenNormalSubgroup G) : Subgroup G)
      ≤ (OrderDual.ofDual i : OpenNormalSubgroup G) := hle
  rw [LinearMap.toAddMonoidHom_coe]
  -- transition compatibility of the cone `s`
  have hw : (tateProfiniteTransition A hsub (-1) (by norm_num : (-1 : ℤ) ≤ 0))
        ((s.π.app (OrderDual.ofDual j)) x)
      = (s.π.app (OrderDual.ofDual i)) x :=
    congrArg (fun m => m x)
      (s.w (homOfLE (show (OrderDual.ofDual j : OpenNormalSubgroup G)
        ≤ OrderDual.ofDual i from hle)))
  -- BUMP (A.1, translation 4): as in `tateNegOneLimitCone`, state `hnat` pointwise (`rfl`-defeq
  -- to the `congrArg` of the naturality square) instead of `simp only [comp_apply] at hnat`.
  have hnat : (profiniteLayerTateNegOneIso A (OrderDual.ofDual i)).hom
        ((tateProfiniteTransition A hsub (-1) (by norm_num : (-1 : ℤ) ≤ 0))
          ((profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).inv
            ((profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).hom
              ((s.π.app (OrderDual.ofDual j)) x))))
      = tateNegOneTransition (A := A) hle
          ((profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).hom
            ((s.π.app (OrderDual.ofDual j)) x)) :=
    congrArg
      (fun m => m ((profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).hom
        ((s.π.app (OrderDual.ofDual j)) x)))
      (profiniteLayerTateNegOneIso_naturality A hsub hle)
  have hc : (profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).inv
        ((profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).hom
          ((s.π.app (OrderDual.ofDual j)) x))
      = (s.π.app (OrderDual.ofDual j)) x :=
    (profiniteLayerTateNegOneIso A (OrderDual.ofDual j)).hom_inv_id_apply _
  change tateNegOneTransition (A := A) hle
      (tateNegOneSectionFun A s x j) = tateNegOneSectionFun A s x i
  rw [tateNegOneSectionFun, tateNegOneSectionFun, ← hnat]
  exact (congrArg (fun z => (profiniteLayerTateNegOneIso A (OrderDual.ofDual i)).hom
    ((tateProfiniteTransition A hsub (-1) (by norm_num : (-1 : ℤ) ≤ 0)) z)) hc).trans
    (congrArg (fun z => (profiniteLayerTateNegOneIso A (OrderDual.ofDual i)).hom z) hw)

/-- The cone `tateNegOneLimitCone` is a limit cone. -/
noncomputable def tateNegOneLimitConeIsLimit : IsLimit (tateNegOneLimitCone A) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun U => tateNegOneSectionFun A s x U,
        tateNegOneSectionFun_mem A s x⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext U
        exact map_add
          ((profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).hom.hom.comp
            (s.π.app (OrderDual.ofDual U)).hom) x y
      map_smul' := fun r x => by
        apply Subtype.ext; funext U
        exact ((profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).hom.hom.comp
          (s.π.app (OrderDual.ofDual U)).hom).map_smul r x }
  fac s V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (profiniteLayerTateNegOneIso A V).inv
        (tateNegOneSectionFun A s x (OrderDual.toDual V))
        = (s.π.app V) x
    rw [tateNegOneSectionFun]
    exact (profiniteLayerTateNegOneIso A V).hom_inv_id_apply ((s.π.app V) x)
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    have h1 : (profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).inv ((m x).1 U)
        = (s.π.app (OrderDual.ofDual U)) x :=
      congrArg (fun mm => mm x) (hm (OrderDual.ofDual U))
    have h2 := congrArg (fun z => (profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).hom z) h1
    rw [(profiniteLayerTateNegOneIso A (OrderDual.ofDual U)).inv_hom_id_apply] at h2
    change (m x).1 U = tateNegOneSectionFun A s x U
    rw [tateNegOneSectionFun, ← h2]

/-- **The general-`k` inverse-limit presentation of `Θ⁻¹(G,A)`.**  The
degree-`(-1)` profinite Tate group `tateProfinite A (-1)` is the concrete
`k`-module inverse limit `tateNegOneLimitSub A = varprojlim_U Θ⁻¹(G/U,A^U)`. -/
-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-- blueprint.tex profinite-cohom:tate-profinite
noncomputable def tateProfiniteNegOneInvLimIso :
    tateProfinite A (-1) ≅ ModuleCat.of k ↥(tateNegOneLimitSub A) :=
  (eqToIso (tateProfinite_of_nonpos A (-1) (by norm_num : (-1 : ℤ) ≤ 0))).trans
    (limit.isoLimitCone ⟨tateNegOneLimitCone A, tateNegOneLimitConeIsLimit A⟩)

end ClassFieldTheory
