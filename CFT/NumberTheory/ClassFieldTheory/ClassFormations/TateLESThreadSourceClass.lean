/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNRelNegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNRelNegOneFibreNonempty

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNWholeGroupKernelSES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeExactATargetLimit


/-!
# Part 9: the source-class map + snake connecting-map bridge for the thread

Task `dual-abstract-htate-flexibility-reroute-…-1-1-4`.

The parent `relNegOneFibre_normImage_universalNorms`
(`UNRelNegOneFibreCofinal.lean`) needs to conclude `[c₀] = 0` in the snake target
limit `unSnakeTargetLimit`, where `[c₀]` is the class of the invariant `c₀` with
`i(c₀) = N_{G/W}(xW)`.  Long-exact-sequence exactness alone only yields
`[c₀] ∈ ker(ι) = im(δ)`; to force `[c₀] = 0` one must exhibit the SPECIFIC
preimage as the class of the coherent norm-kernel thread `c` and show that class
dies under `δ`.

This module supplies the **connecting-map bridge**:

* `negOneLimitSourceClass` : the `k`-linear map sending a coherent norm-kernel
  thread `c : negOneLimit A''` to its class in the snake source limit
  `unSnakeSourceLimit A''`.  A coherent thread is componentwise a *universal
  norm* (each `c_U = N_{U/V}(c_V)` for all deeper `V`), so it lands in the honest
  snake source `X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)`.

The sibling `-5` proves the thread source class dies under `δ`; the bridge
identity `[c₀] = unSnakeδLimit(negOneLimitSourceClass c)` (the genuine snake
diagram chase) is deferred to the follow-up proof child.

Faithful to `cf:tate-les-lc-surj` / `dual:abstract-hypotheses` (blueprint.tex
~7430–7470).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The coherent norm-kernel thread as a `k`-submodule -/

/-- **The degree-`(-1)` norm-kernel limit as a `k`-submodule.**  Same carrier as
the `AddSubgroup` `negOneLimit A''` (`UniversalNormLimits.lean`), but recorded as a
`Submodule k` so it has the `Module k` structure needed to build a `k`-linear map
into the `ModuleCat`-limit `unSnakeSourceLimit A''`.  A family is coherent
(`layerNormTransition h (x j) = x i` for dual `i ≤ j`) with every component in the
norm kernel. -/
-- blueprint.tex cf:universal-norms (`𝔫_G C = varprojlim_U {}_{N_{G/U}}C^U`, as a `k`-submodule)
noncomputable def negOneLimitSubmod (A'' : Rep k G) :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A'' (OrderDual.ofDual U).toSubgroup) where
  carrier := {x | (∀ ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (h : i ≤ j),
      layerNormTransition (A := A'') (OrderDual.ofDual_le_ofDual.mpr h) (x j) = x i)
    ∧ ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A'' (OrderDual.ofDual U)}
  zero_mem' := ⟨fun i j h => by simp, fun _ => (normKer A'' _).zero_mem⟩
  add_mem' hx hy := ⟨fun i j h => by
      simp only [Pi.add_apply, map_add, hx.1 h, hy.1 h], fun U =>
        (normKer A'' _).add_mem (hx.2 U) (hy.2 U)⟩
  smul_mem' c x hx := ⟨fun i j h => by
      simp only [Pi.smul_apply, map_smul, hx.1 h], fun U =>
        (normKer A'' _).smul_mem c (hx.2 U)⟩

theorem mem_negOneLimitSubmod {A'' : Rep k G}
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A'' (OrderDual.ofDual U).toSubgroup} :
    x ∈ negOneLimitSubmod A'' ↔
      (∀ ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (h : i ≤ j),
        layerNormTransition (A := A'') (OrderDual.ofDual_le_ofDual.mpr h) (x j) = x i)
      ∧ ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A'' (OrderDual.ofDual U) :=
  Iff.rfl

/-- The `AddSubgroup` norm-kernel limit `negOneLimit A''` sits inside the
`k`-submodule `negOneLimitSubmod A''`: they share a carrier (the coherence
condition of `layerNormLimit` is the same equation modulo the
`LinearMap.toAddMonoidHom` coercion). -/
-- blueprint.tex cf:universal-norms (the two presentations of `𝔫_G C` coincide)
theorem negOneLimit_mem_submod {A'' : Rep k G}
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A'' (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ negOneLimit A'') : x ∈ negOneLimitSubmod A'' :=
  mem_negOneLimitSubmod.mpr
    ⟨fun _i _j h => (mem_layerNormLimit A'').mp ((mem_negOneLimit A'').mp hx).1 h,
      ((mem_negOneLimit A'').mp hx).2⟩

/-! ## The per-level component into the honest snake source -/

/-- **Component of a coherent thread as a per-layer universal norm.**  Sends
`x ∈ negOneLimitSubmod A''` to its `U`-component `x_U`, which lies in
`\UN_U(A'')` precisely because coherence makes it a norm `N_{U/V}(x_V)` from every
deeper `V ≤ U` (`mem_layerUniversalNorms`). -/
-- blueprint.tex cf:tate-les-lc(i) (coherent thread ⟹ componentwise universal norm)
noncomputable def negOneLimitSourceComp (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    negOneLimitSubmod A'' →ₗ[k] layerUniversalNorms A'' U where
  toFun x := ⟨x.val (OrderDual.toDual U), mem_layerUniversalNorms.2 fun ⟨V, hVU⟩ =>
    ⟨x.val (OrderDual.toDual V), (mem_negOneLimitSubmod.mp x.property).1 (i := OrderDual.toDual U)
      (j := OrderDual.toDual V) (OrderDual.toDual_le_toDual.mpr hVU)⟩⟩
  map_add' a b := by apply Subtype.ext; rfl
  map_smul' r a := by apply Subtype.ext; rfl

@[simp]
theorem negOneLimitSourceComp_coe (A'' : Rep k G) (U : OpenNormalSubgroup G)
    (x : negOneLimitSubmod A'') :
    ((negOneLimitSourceComp A'' U x : layerUniversalNorms A'' U) :
        Rep.quotientToInvariants A'' U.toSubgroup) = x.val (OrderDual.toDual U) := rfl

/-- The component composed with the layer norm `N_{G/U}` is zero, because every
component of the thread lies in the norm kernel. -/
-- blueprint.tex cf:tate-les-lc(i) (thread component ∈ `X(A'',U) = ker N_{G/U}`)
theorem negOneLimitSourceComp_unLayerNorm (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    (unLayerNorm A'' U).comp (negOneLimitSourceComp A'' U) = 0 := by
  refine LinearMap.ext fun x => ?_
  have hker : (layerNorm A'' U) (x.val (OrderDual.toDual U)) = 0 :=
    (mem_negOneLimitSubmod.mp x.property).2 (OrderDual.toDual U)
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    unLayerNorm_coe, negOneLimitSourceComp_coe, hker, ZeroMemClass.coe_zero]

/-! ## The cone into the snake source system and the source-class map -/

/-- The leg at `U` of the source-class cone: the coherent thread's `U`-component
lifted into the honest snake source `X(A'',U) = ker(N_{G/U})`. -/
-- blueprint.tex cf:tate-les-lc(i) (leg into `X(A'',U)`)
-- Tagged: a `kernel.lift` of the named map `negOneLimitSourceComp` into the tagged carrier
-- `unSnakeSource` (transparent wrapper, as `unSnakeSourceTransition` is for `kernel.map`).
@[implicit_reducible]
noncomputable def negOneLimitSourceLeg (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    ModuleCat.of k (negOneLimitSubmod A'') ⟶ unSnakeSource A'' U :=
  kernel.lift (ModuleCat.ofHom (unLayerNorm A'' U))
    (ModuleCat.ofHom (negOneLimitSourceComp A'' U))
    (by
      rw [← ModuleCat.ofHom_comp, negOneLimitSourceComp_unLayerNorm]
      rfl)

/-- Cone naturality: the source legs are compatible with the snake source
transitions `X(A'',V) ⟶ X(A'',U)`.  Reduces (cancelling the mono `kernel.ι`) to
the coherence identity `N_{U/V}(x_V) = x_U`. -/
-- blueprint.tex cf:tate-les-lc(i) (naturality of the source-class legs)
theorem negOneLimitSourceLeg_naturality (A'' : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    negOneLimitSourceLeg A'' U
      = negOneLimitSourceLeg A'' V ≫ unSnakeSourceTransition A'' h := by
  refine (cancel_mono (kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U)))).1 ?_
  simp only [negOneLimitSourceLeg, unSnakeSource, unSnakeSourceTransition, kernel.map,
    Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
  rw [← ModuleCat.ofHom_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  apply Subtype.ext
  rw [LinearMap.comp_apply, unLayerTransition_coe, negOneLimitSourceComp_coe,
    negOneLimitSourceComp_coe]
  exact ((mem_negOneLimitSubmod.mp x.property).1 (i := OrderDual.toDual U) (j := OrderDual.toDual V)
    (OrderDual.toDual_le_toDual.mpr h)).symm

/-- The source-class cone with point `negOneLimitSubmod A''`. -/
-- blueprint.tex cf:tate-les-lc(i) (source-class cone over the snake source system)
-- Tagged: a `Cone.mk` of the named legs `negOneLimitSourceLeg` (transparent wrapper), so the
-- cone point is visibly `ModuleCat.of k (negOneLimitSubmod A'')` at `.implicit`.
@[implicit_reducible]
noncomputable def negOneLimitSourceCone (A'' : Rep k G) :
    Cone (unSnakeSourceDiagram A'') where
  pt := ModuleCat.of k (negOneLimitSubmod A'')
  π :=
    { app := fun U => negOneLimitSourceLeg A'' U
      naturality := fun V U φ => by
        simp only [Functor.const_obj_map, unSnakeSourceDiagram]
        exact (Category.id_comp _).trans
          (negOneLimitSourceLeg_naturality A'' (leOfHom φ)) }

@[simp]
theorem negOneLimitSourceCone_π_app (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    (negOneLimitSourceCone A'').π.app U = negOneLimitSourceLeg A'' U := rfl

/-- **The source-class map (submodule presentation)** `negOneLimitSubmod A'' →
unSnakeSourceLimit A''`, the `limit.lift` of the source-class cone. -/
-- blueprint.tex cf:tate-les-lc(i) (thread ↦ snake source class, `k`-linear)
noncomputable def negOneLimitSourceClassLinear (A'' : Rep k G) :
    ModuleCat.of k (negOneLimitSubmod A'') ⟶ unSnakeSourceLimit A'' :=
  limit.lift (unSnakeSourceDiagram A'') (negOneLimitSourceCone A'')

/-- **The source-class map for the norm-kernel thread.**  Sends a coherent
norm-kernel thread `c : negOneLimit A''` to its class in the snake source limit
`unSnakeSourceLimit A''`.  This is the map the parent's snake bridge and sibling
`-5` (thread class dies under `δ`) consume. -/
-- blueprint.tex cf:tate-les-lc-surj (thread ↦ snake source class, ~7430–7470)
noncomputable def negOneLimitSourceClass (A'' : Rep k G) (c : negOneLimit A'') :
    unSnakeSourceLimit A'' :=
  (negOneLimitSourceClassLinear A'').hom ⟨c.val, negOneLimit_mem_submod c.property⟩

/-- Compatibility with the limit projections: the `U`-component of the source
class is the thread's `U`-component lifted into `X(A'',U)`. -/
-- blueprint.tex cf:tate-les-lc(i) (projection of the source class)
theorem negOneLimitSourceClass_π (A'' : Rep k G) (c : negOneLimit A'')
    (U : OpenNormalSubgroup G) :
    (limit.π (unSnakeSourceDiagram A'') U).hom (negOneLimitSourceClass A'' c)
      = (negOneLimitSourceLeg A'' U).hom ⟨c.val, negOneLimit_mem_submod c.property⟩ := by
  have h := limit.lift_π (negOneLimitSourceCone A'') U
  rw [negOneLimitSourceCone_π_app] at h
  rw [negOneLimitSourceClass, negOneLimitSourceClassLinear, ← h, ModuleCat.hom_comp,
    LinearMap.comp_apply]

end ClassFieldTheory
