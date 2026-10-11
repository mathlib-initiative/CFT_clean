/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateZeroIso


/-!
# `cf:universal-norms-lc` (i): `Θ⁰(G,A) ≅ A^G / N_G A` as a `ModuleCat.{u} k` iso

Task `class-formations-2-1-3-1-5-1-1-4-2`.  For a **level-compact** `A`, this
module packages the degree-`0` profinite Tate identification as a genuine
`ModuleCat.{u} k` isomorphism

```
  tateProfiniteZeroIsoQuot (hA : IsLevelCompact A) :
      tateProfinite A 0 ≅
        ModuleCat.of k
          ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype)
```

identifying `Θ⁰(G,A) = tateProfinite A 0` with the universal-norm quotient
`A^G / N_G A`.

## Construction

Two `k`-linear halves are assembled:

1. `tateProfiniteZeroInvLimIso` — the general-`k` **inverse-limit presentation**
   `tateProfinite A 0 ≅ ModuleCat.of k ↥(tateZeroLimitSub A)`, obtained by
   exhibiting the concrete `k`-submodule inverse limit `tateZeroLimitSub A` (the
   `Submodule k` refinement of `tateZeroLimit A`) as a limit cone over the
   degree-`0` deflation diagram `tateProfiniteDiagram A 0`, using the per-layer
   isos `profiniteLayerTateZeroIso` and their naturality
   `profiniteLayerTateZeroIso_naturality`.  This is the general-`k` analogue of
   the `ℤ`-only `tateProfinite_zero_addEquiv_invLim` /`invLimIsLimit`
   (`TateProfiniteZeroInvLim.lean`).

2. `tateZeroLinearQuotEquiv` — the `k`-linear upgrade of
   `tateZero_iso_quot`, i.e. the `LinearEquiv`
   `↥(tateZeroLimitSub A) ≃ₗ[k] (invariants A.ρ ⧸ (universalNorms A).comap …)`,
   built from the `k`-linear diagonal `tateZeroDiagLinear`
   (`LinearMap.quotKerEquivOfSurjective`), whose kernel is `tateZeroDiag_ker` and
   whose surjectivity reuses `tateZeroDiag_surjective`.

-- blueprint.tex cf:universal-norms-lc
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-! ## The `k`-submodule inverse limit `tateZeroLimitSub` -/

/-- The `Submodule k` refinement of `tateZeroLimit A`: the concrete degree-`0`
profinite Tate inverse limit `varprojlim_U Θ⁰(G/U,A^U)`, now carrying its native
`k`-module structure (the transition maps `tateZeroTransition` are `k`-linear, so
the coherent-family carrier is a `k`-submodule of the product, not merely an
additive subgroup).  Underlying set is defeq to `tateZeroLimit A`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A)` as a `k`-module inverse limit)
noncomputable def tateZeroLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateZero A (OrderDual.ofDual U)) where
  carrier := tateZeroLimit A
  zero_mem' := (tateZeroLimit A).zero_mem
  add_mem' hx hy := (tateZeroLimit A).add_mem hx hy
  smul_mem' c x hx := by
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_tateZeroLimitSub {x} :
    x ∈ tateZeroLimitSub A ↔ x ∈ tateZeroLimit A := Iff.rfl

/-- Evaluation-at-`U` `k`-linear map on `↥(tateZeroLimitSub A)`. -/
noncomputable def tateZeroLimitSubEval (U : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(tateZeroLimitSub A) →ₗ[k] layerTateZero A (OrderDual.ofDual U) :=
  -- BUMP (A.1, translation 1): pin `φ`; unification through `OrderDual.ofDual U` no longer
  -- finds the `AddCommMonoid` instance on the product at `.implicit` transparency.
  (LinearMap.proj
    (φ := fun U : (OpenNormalSubgroup G)ᵒᵈ => layerTateZero A (OrderDual.ofDual U)) U).comp
    (tateZeroLimitSub A).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateZeroLimitSubEval_apply (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(tateZeroLimitSub A)) : tateZeroLimitSubEval A U x = x.1 U := rfl

/-! ## The inverse-limit presentation cone -/

/-- The explicit cone over the degree-`0` deflation inverse system
`tateProfiniteDiagram A 0` with cone point `ModuleCat.of k ↥(tateZeroLimitSub A)`:
the leg at `V` is evaluation at `V` followed by the inverse of the per-layer Tate
identification `profiniteLayerTateZeroIso`. -/
-- Declared `implicit_reducible`: a transparent wrapper, a `Cone` literal whose `pt`/`π` are
-- known terms (PORT_STANDARD.md §3 rule 3; same precedent as `tateProfiniteDiagram`).
@[implicit_reducible]
noncomputable def tateZeroLimitCone :
    Cone (tateProfiniteDiagram A 0 (le_refl (0 : ℤ))) where
  pt := ModuleCat.of k ↥(tateZeroLimitSub A)
  π :=
    { app := fun V =>
        ModuleCat.ofHom (tateZeroLimitSubEval A (OrderDual.toDual V))
          ≫ (profiniteLayerTateZeroIso A V).inv
      naturality := fun V U f => by
        have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f) hx
        have h : V ≤ U := hVU
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        -- transition compatibility via the per-layer naturality lemma
        -- BUMP (A.1, translation 4): `simp only [comp_apply] at hnat` no longer fires across
        -- the `tateCohomology _ 0` presentation seam; state the pointwise form (it is `rfl`).
        have hnat : (profiniteLayerTateZeroIso A U).hom
              ((tateProfiniteTransition A hVU 0 (le_refl 0))
                ((profiniteLayerTateZeroIso A V).inv (x.1 (OrderDual.toDual V))))
            = tateZeroTransition (A := A) h (x.1 (OrderDual.toDual V)) :=
          congrArg (fun m => m (x.1 (OrderDual.toDual V)))
            (profiniteLayerTateZeroIso_naturality A hVU h)
        -- coherence of the family: `tateZeroTransition h (x_V) = x_U`
        have hcoh := (mem_AddInvLim.mp x.2)
          (show OrderDual.toDual U ≤ OrderDual.toDual V from
            OrderDual.toDual_le_toDual.mpr h)
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        -- `hcoh : tateZeroTransition h (x_V) = x_U`
        change (profiniteLayerTateZeroIso A U).inv (x.1 (OrderDual.toDual U))
            = (tateProfiniteTransition A hVU 0 (le_refl 0))
              ((profiniteLayerTateZeroIso A V).inv (x.1 (OrderDual.toDual V)))
        have h2 := congrArg (fun z => (profiniteLayerTateZeroIso A U).inv z) hnat
        rw [(profiniteLayerTateZeroIso A U).hom_inv_id_apply] at h2
        rw [← hcoh]
        exact h2.symm }

omit [TotallyDisconnectedSpace G] in
/-- The leg of `tateZeroLimitCone` at `V`: evaluation at `V`, then the inverse of the
per-layer identification `profiniteLayerTateZeroIso`. -/
theorem tateZeroLimitCone_π_app (V : OpenNormalSubgroup G) :
    (tateZeroLimitCone A).π.app V =
      ModuleCat.ofHom (tateZeroLimitSubEval A (OrderDual.toDual V))
        ≫ (profiniteLayerTateZeroIso A V).inv :=
  rfl

/-- Section thread from a cone `s`: transport each component through
`profiniteLayerTateZeroIso`. -/
noncomputable def tateZeroSectionFun
    (s : Cone (tateProfiniteDiagram A 0 (le_refl (0 : ℤ)))) (x : s.pt)
    (U : (OpenNormalSubgroup G)ᵒᵈ) : layerTateZero A (OrderDual.ofDual U) :=
  (profiniteLayerTateZeroIso A (OrderDual.ofDual U)).hom
    ((s.π.app (OrderDual.ofDual U)) x)

omit [TotallyDisconnectedSpace G] in
theorem tateZeroSectionFun_mem
    (s : Cone (tateProfiniteDiagram A 0 (le_refl (0 : ℤ)))) (x : s.pt) :
    (fun U => tateZeroSectionFun A s x U) ∈ tateZeroLimitSub A := by
  rw [mem_tateZeroLimitSub, tateZeroLimit, mem_AddInvLim]
  intro i j h
  have hle : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
    OrderDual.ofDual_le_ofDual.mpr h
  have hsub : ((OrderDual.ofDual j : OpenNormalSubgroup G) : Subgroup G)
      ≤ (OrderDual.ofDual i : OpenNormalSubgroup G) := hle
  rw [LinearMap.toAddMonoidHom_coe]
  -- transition compatibility of the cone `s`
  have hw : (tateProfiniteTransition A hsub 0 (le_refl 0))
        ((s.π.app (OrderDual.ofDual j)) x)
      = (s.π.app (OrderDual.ofDual i)) x :=
    congrArg (fun m => m x)
      (s.w (homOfLE (show (OrderDual.ofDual j : OpenNormalSubgroup G)
        ≤ OrderDual.ofDual i from hle)))
  -- BUMP (A.1, translation 4): as in `tateZeroLimitCone`, state `hnat` pointwise (`rfl`-defeq
  -- to the `congrArg` of the naturality square) instead of `simp only [comp_apply] at hnat`.
  have hnat : (profiniteLayerTateZeroIso A (OrderDual.ofDual i)).hom
        ((tateProfiniteTransition A hsub 0 (le_refl 0))
          ((profiniteLayerTateZeroIso A (OrderDual.ofDual j)).inv
            ((profiniteLayerTateZeroIso A (OrderDual.ofDual j)).hom
              ((s.π.app (OrderDual.ofDual j)) x))))
      = tateZeroTransition (A := A) hle
          ((profiniteLayerTateZeroIso A (OrderDual.ofDual j)).hom
            ((s.π.app (OrderDual.ofDual j)) x)) :=
    congrArg
      (fun m => m ((profiniteLayerTateZeroIso A (OrderDual.ofDual j)).hom
        ((s.π.app (OrderDual.ofDual j)) x)))
      (profiniteLayerTateZeroIso_naturality A hsub hle)
  have hc : (profiniteLayerTateZeroIso A (OrderDual.ofDual j)).inv
        ((profiniteLayerTateZeroIso A (OrderDual.ofDual j)).hom
          ((s.π.app (OrderDual.ofDual j)) x))
      = (s.π.app (OrderDual.ofDual j)) x :=
    (profiniteLayerTateZeroIso A (OrderDual.ofDual j)).hom_inv_id_apply _
  change tateZeroTransition (A := A) hle
      (tateZeroSectionFun A s x j) = tateZeroSectionFun A s x i
  rw [tateZeroSectionFun, tateZeroSectionFun, ← hnat]
  exact (congrArg (fun z => (profiniteLayerTateZeroIso A (OrderDual.ofDual i)).hom
    ((tateProfiniteTransition A hsub 0 (le_refl 0)) z)) hc).trans
    (congrArg (fun z => (profiniteLayerTateZeroIso A (OrderDual.ofDual i)).hom z) hw)

/-- The cone `tateZeroLimitCone` is a limit cone. -/
noncomputable def tateZeroLimitConeIsLimit : IsLimit (tateZeroLimitCone A) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun U => tateZeroSectionFun A s x U,
        tateZeroSectionFun_mem A s x⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext U
        exact map_add
          ((profiniteLayerTateZeroIso A (OrderDual.ofDual U)).hom.hom.comp
            (s.π.app (OrderDual.ofDual U)).hom) x y
      map_smul' := fun r x => by
        apply Subtype.ext; funext U
        exact ((profiniteLayerTateZeroIso A (OrderDual.ofDual U)).hom.hom.comp
          (s.π.app (OrderDual.ofDual U)).hom).map_smul r x }
  fac s V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (profiniteLayerTateZeroIso A V).inv (tateZeroSectionFun A s x (OrderDual.toDual V))
        = (s.π.app V) x
    rw [tateZeroSectionFun]
    exact (profiniteLayerTateZeroIso A V).hom_inv_id_apply ((s.π.app V) x)
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    have h1 : (profiniteLayerTateZeroIso A (OrderDual.ofDual U)).inv ((m x).1 U)
        = (s.π.app (OrderDual.ofDual U)) x :=
      congrArg (fun mm => mm x) (hm (OrderDual.ofDual U))
    have h2 := congrArg (fun z => (profiniteLayerTateZeroIso A (OrderDual.ofDual U)).hom z) h1
    rw [(profiniteLayerTateZeroIso A (OrderDual.ofDual U)).inv_hom_id_apply] at h2
    change (m x).1 U = tateZeroSectionFun A s x U
    rw [tateZeroSectionFun, ← h2]

/-- **The general-`k` inverse-limit presentation of `Θ⁰(G,A)`.**  The degree-`0`
profinite Tate group `tateProfinite A 0` is the concrete `k`-module inverse limit
`tateZeroLimitSub A = varprojlim_U (A^G/N_{G/U}A^U)`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex profinite-cohom:tate-profinite
-- Declared `implicit_reducible`: a transparent wrapper, the iso composite
-- `eqToIso _ ≪≫ limit.isoLimitCone _` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def tateProfiniteZeroInvLimIso :
    tateProfinite A 0 ≅ ModuleCat.of k ↥(tateZeroLimitSub A) :=
  (eqToIso (tateProfinite_of_nonpos A 0 (le_refl (0 : ℤ)))).trans
    (limit.isoLimitCone ⟨tateZeroLimitCone A, tateZeroLimitConeIsLimit A⟩)

/-! ## The `k`-linear universal-norm quotient identification -/

/-- The `k`-linear degree-`0` diagonal `A^G → varprojlim_U (A^G/N_{G/U}A^U)`,
sending an invariant `c` to the constant coherent family of its classes.  The
`k`-linear refinement of `tateZeroDiag`. -/
-- blueprint.tex cf:universal-norms-lc (`A^G → Θ⁰(G,A)`)
noncomputable def tateZeroDiagLinear :
    invariants A.ρ →ₗ[k] ↥(tateZeroLimitSub A) where
  toFun c := ⟨fun _U => Submodule.Quotient.mk c, by
    rw [mem_tateZeroLimitSub]
    intro i j h
    change (tateZeroTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
        (Submodule.Quotient.mk c) = Submodule.Quotient.mk c
    rw [LinearMap.toAddMonoidHom_coe, tateZeroTransition, Submodule.mapQ_apply,
      LinearMap.id_apply]⟩
  map_add' a b := by apply Subtype.ext; funext U; simp [Submodule.Quotient.mk_add]
  map_smul' r a := by apply Subtype.ext; funext U; simp [Submodule.Quotient.mk_smul]

omit [TotallyDisconnectedSpace G] in
/-- The components of `tateZeroDiagLinear A c` are the classes of `c`: the unfolding point
of `tateZeroDiagLinear`, as `tateZeroDiag_val_apply` is for `tateZeroDiag`. -/
theorem tateZeroDiagLinear_val_apply (c : invariants A.ρ) (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (tateZeroDiagLinear A c).val U = Submodule.Quotient.mk c :=
  rfl

omit [TotallyDisconnectedSpace G] in
theorem tateZeroDiagLinear_ker :
    LinearMap.ker (tateZeroDiagLinear A)
      = (universalNorms A).comap (invariants A.ρ).subtype := by
  ext c
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_universalNorms]
  constructor
  · intro h V
    have hval := congrFun (congrArg Subtype.val h) (OrderDual.toDual V)
    rw [tateZeroDiagLinear_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hval
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hmem
    exact hmem
  · intro h
    apply Subtype.ext; funext U
    rw [tateZeroDiagLinear_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    exact h (OrderDual.ofDual U)

omit [TotallyDisconnectedSpace G] in
theorem tateZeroDiagLinear_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroDiagLinear A) := by
  intro y
  obtain ⟨c, hc⟩ := tateZeroDiag_surjective hlc
    (⟨y.1, (mem_tateZeroLimitSub A).mp y.2⟩ : tateZeroLimit A)
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext U
  rw [tateZeroDiagLinear_val_apply, ← tateZeroDiag_val_apply A c U, hc]

/-- **`cf:universal-norms-lc` (i), `k`-linear form.**  For level-compact `A`, the
concrete degree-`0` Tate inverse limit is `A^G / N_G A`, `k`-linearly. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
noncomputable def tateZeroLinearQuotEquiv (hlc : IsLevelCompact A) :
    ↥(tateZeroLimitSub A) ≃ₗ[k]
      ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective (tateZeroDiagLinear A)
      (tateZeroDiagLinear_surjective A hlc)).symm.trans
    (Submodule.quotEquivOfEq _ _ (tateZeroDiagLinear_ker A)))

/-! ## The packaged `ModuleCat` isomorphism -/

/-- **`cf:universal-norms-lc` (i).**  For level-compact `A`, the degree-`0`
profinite Tate group `Θ⁰(G,A) = tateProfinite A 0` is `A^G / N_G A`, as a
`ModuleCat.{u} k` isomorphism. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
noncomputable def tateProfiniteZeroIsoQuot (hA : IsLevelCompact A) :
    tateProfinite A 0 ≅
      ModuleCat.of k
        ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype) :=
  (tateProfiniteZeroInvLimIso A).trans (tateZeroLinearQuotEquiv A hA).toModuleIso

omit [TotallyDisconnectedSpace G] in
/-- Evaluation API for `tateProfiniteZeroIsoQuot`: its forward map is the inverse-limit
presentation followed by `tateZeroLinearQuotEquiv`. Consumers rewrite with this instead of
unfolding the iso composite. -/
theorem tateProfiniteZeroIsoQuot_hom_apply (hA : IsLevelCompact A) (x : tateProfinite A 0) :
    (tateProfiniteZeroIsoQuot A hA).hom x
      = tateZeroLinearQuotEquiv A hA ((tateProfiniteZeroInvLimIso A).hom x) :=
  rfl

end ClassFieldTheory
