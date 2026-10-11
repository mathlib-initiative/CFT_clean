/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormFlexibleFamily

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeDeflationKerMap


/-!
# Part 9: cofiltered inverse systems of the terminal deg-0 snake source/target

This module packages the per-level snake source/target objects of the
level-compact Tate long exact sequence (proof of `\label{cf:tate-les-lc}`(i),
terminal segment, blueprint.tex ~7455–7470) into `OpenNormalSubgroup G`-indexed
functors into `ModuleCat k`, and takes their cofiltered limits.  The per-level
data (objects `unSnakeSource A'' U = X(A'',U)` and
`unSnakeTarget … U = (A')^G/N_{G/U}A'(U)`, and the norm-transition maps
`unSnakeSourceTransition` / `unSnakeTargetTransition`) is on `main` in
`CFT/ClassFormations/TateLESBoundaryZeroSnakeLayer.lean`.

## Indexing convention (deviation from the task's literal `ᵒᵈ`)

The child-task text names the index category as `(OpenNormalSubgroup G)ᵒᵈ`.  We
instead index over the **non-opposite** poset `OpenNormalSubgroup G`, exactly
mirroring the load-bearing `ContinuousCohomology.tateProfiniteDiagram`
(`Tate.lean`), which is likewise a functor `OpenNormalSubgroup G ⥤ ModuleCat k`
whose cofiltered `limit` is `tateProfinite A i` for `i ≤ 0`.  This is forced by
the transition signatures already on `main`:

    unSnakeSourceTransition A'' (h : V ≤ U) : X(A'',V) ⟶ X(A'',U)

runs finer → coarser (`V ≤ U ⟹ V → U`), i.e. it is functorial for the
**non-opposite** order, giving `map {V U} (φ : V ⟶ U) := … (leOfHom φ)` verbatim
as in `tateProfiniteDiagram`.  Taking the limit over `OpenNormalSubgroup G`
(down-directed via `U ⊓ V`, hence cofiltered) is `varprojlim_U`.  Choosing the
non-opposite index also keeps the sibling target-reconciliation child
(`…-4-3-1-2-4`) aligned with `tateProfinite A' 0 = limit (tateProfiniteDiagram
A' 0 _)`, which is over the same non-opposite poset.

## Main definitions

* `unSnakeSourceDiagram A''` — the inverse system `U ↦ X(A'',U)` with the
  `kernel.map` norm transitions.
* `unSnakeTargetDiagram A' A A'' i j hij hexact hmono` — the inverse system
  `U ↦ (A')^G/N_{G/U}A'(U)` with the `cokernel.map` norm transitions.
* `unSnakeSourceLimit A''` / `unSnakeTargetLimit …` — their cofiltered limits
  `varprojlim_U X(A'',U)` and `varprojlim_U ((A')^G/N_{G/U}A'(U))`.
* `unSnakeδNatTrans …` — the natural transformation of these two inverse systems
  (on the cofinal `\UN`-surjectivity subcategory) whose component at `U` is the
  terminal snake connecting map `unSnakeδ_U … U …`, with naturality supplied by
  `unSnakeδ_naturality`.
* `unSnakeδLimit …` — `varprojlim_U δ_U : unSnakeSourceLimit A'' ⟶ unSnakeTargetLimit …`,
  the `limMap` of `unSnakeδNatTrans` conjugated by the cofinality isomorphisms.

This child needs no naturality of `δ_U`; it is independent of the open
naturality tasks and can run in parallel with the source/target identification
children.

## Reuse

We reuse the per-level objects/transitions from
`TateLESBoundaryZeroSnakeLayer.lean` and the functoriality of the underlying
norm transitions (`layerNormTransition_self` / `layerNormTransition_comp`,
`UniversalNormLimits.lean` / `RestrictedDeflationTransition.lean`).  The functor
shape mirrors `ContinuousCohomology.tateProfiniteDiagram`.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, for Mathlib's degree-`(-1)` Tate functor on `[Finite H]` groups
(replaces port-source's file-level `attribute [local instance] Fintype.ofFinite`). -/
noncomputable local instance instFintypeOfFiniteTateLESBoundaryZeroSnake (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Functoriality of the underlying `\UN`-layer / residual norm transitions -/

/-- `N_{U/U} = 𝟙` on the `\UN`-layer `\UN_U(A)` (`unLayerTransition` at `le_refl`).
This is `layerNormTransition_self` transported through `unLayerTransition_coe`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/U} = 𝟙` on `\UN`)
theorem unLayerTransition_self (A : Rep k G) (U : OpenNormalSubgroup G) :
    unLayerTransition A (le_refl U) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  apply Subtype.ext
  rw [unLayerTransition_coe]
  exact layerNormTransition_self _

/-- `N_{U/V}` composes as `N_{U/W} ∘ N_{V/U} = N_{V/W}` on the `\UN` layers, i.e.
`unLayerTransition` is functorial (`layerNormTransition_comp` through
`unLayerTransition_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/W}∘N_{V/U}=N_{V/W}` on `\UN`)
theorem unLayerTransition_comp (A : Rep k G) {V U W : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUW : U ≤ W) :
    unLayerTransition A hUW ∘ₗ unLayerTransition A hVU
      = unLayerTransition A (hVU.trans hUW) := by
  refine LinearMap.ext fun x => ?_
  apply Subtype.ext
  rw [LinearMap.comp_apply, unLayerTransition_coe, unLayerTransition_coe,
    unLayerTransition_coe]
  exact layerNormTransition_comp hVU hUW _

/-! ## The cofiltered inverse system of the snake source `X(A'',·)` -/

/-- **Source level-transition is identity at `le_refl`.** `X(A'',U) ⟶ X(A'',U)`
along the identity norm transition is `𝟙`: after unfolding the opaque carrier
`unSnakeSource` and the `kernel.map` transition to the honest `kernel` objects,
the `\UN`-layer leg is the identity (`unLayerTransition_self`) and `kernel.map_id`
closes it. -/
-- blueprint.tex cf:tate-les-lc(i) (source system `map_id`)
theorem unSnakeSourceTransition_self (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    unSnakeSourceTransition A'' (le_refl U) = 𝟙 (unSnakeSource A'' U) := by
  have hid : ModuleCat.ofHom (unLayerTransition A'' (le_refl U)) = 𝟙 _ := by
    rw [unLayerTransition_self]; rfl
  simp only [unSnakeSource, unSnakeSourceTransition, hid, kernel.map_id]

/-- **Source level-transition composes.** For `V ≤ U ≤ W`, the source transition
`X(A'',V) ⟶ X(A'',W)` factors as `X(A'',V) ⟶ X(A'',U) ⟶ X(A'',W)`.  Unfolding the
`kernel.map` transitions to honest `kernel` objects, cancelling the mono
`kernel.ι`, and reducing along `kernel.lift_ι` turns the goal into the `\UN`-layer
norm functoriality `unLayerTransition_comp`. -/
-- blueprint.tex cf:tate-les-lc(i) (source system `map_comp`)
theorem unSnakeSourceTransition_comp (A'' : Rep k G) {V U W : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUW : U ≤ W) :
    unSnakeSourceTransition A'' (hVU.trans hUW)
      = unSnakeSourceTransition A'' hVU ≫ unSnakeSourceTransition A'' hUW := by
  have hp : ModuleCat.ofHom (unLayerTransition A'' hVU)
        ≫ ModuleCat.ofHom (unLayerTransition A'' hUW)
      = ModuleCat.ofHom (unLayerTransition A'' (hVU.trans hUW)) := by
    rw [← ModuleCat.ofHom_comp, unLayerTransition_comp]
  simp only [unSnakeSource, unSnakeSourceTransition]
  refine (cancel_mono (kernel.ι (ModuleCat.ofHom (unLayerNorm A'' W)))).1 ?_
  simp only [kernel.map]
  rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc, hp]

/-- **The cofiltered inverse system of the terminal snake source** `X(A'',·)`:
the functor on `OpenNormalSubgroup G` (ordered by inclusion, transitions running
finer → coarser, exactly as `tateProfiniteDiagram`) sending `U` to
`X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)` (`unSnakeSource A'' U`), with the
`kernel.map` norm transitions `unSnakeSourceTransition`.  Functoriality is
transitivity of the `\UN`-layer norm transition (`unLayerTransition_self` /
`unLayerTransition_comp`). -/
-- blueprint.tex cf:tate-les-lc(i) (inverse system of the snake source `X(A'',·)`)
@[implicit_reducible]
noncomputable def unSnakeSourceDiagram (A'' : Rep k G) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := unSnakeSource A'' U
  map {_V _U} φ := unSnakeSourceTransition A'' (leOfHom φ)
  map_id U := unSnakeSourceTransition_self A'' U
  map_comp φ ψ := unSnakeSourceTransition_comp A'' (leOfHom φ) (leOfHom ψ)

/-! ## The cofiltered inverse system of the snake target `(A')^G/N_{G/·}A'(·)` -/

/-- **Target level-transition is identity at `le_refl`.** After unfolding the
opaque carrier `unSnakeTarget` and the `cokernel.map` transition to the honest
`cokernel` object, the target-side leg is the identity on the level-independent
invariants `(A')^G`, so `cokernel.map_id` closes it (independently of the
source-side leg). -/
-- blueprint.tex cf:tate-les-lc(i) (target system `map_id`)
theorem unSnakeTargetTransition_self (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    unSnakeTargetTransition A' A A'' i j hij hexact hmono (le_refl U)
      = 𝟙 (unSnakeTarget A' A A'' i j hij hexact hmono U) := by
  simp only [unSnakeTarget, unSnakeTargetTransition, cokernel.map_id]

/-- **Target level-transition composes.** For `V ≤ U ≤ W`, the target transition
`(A')^G/N_{G/V}A'(V) ⟶ (A')^G/N_{G/W}A'(W)` factors through the `U`-stage.
Unfolding the `cokernel.map` transitions to honest `cokernel` objects and
cancelling the epi `cokernel.π`, the target-side leg is `𝟙` on `(A')^G` at every
stage (`cokernel.π_desc`), so both routes agree. -/
-- blueprint.tex cf:tate-les-lc(i) (target system `map_comp`)
theorem unSnakeTargetTransition_comp (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W) :
    unSnakeTargetTransition A' A A'' i j hij hexact hmono (hVU.trans hUW)
      = unSnakeTargetTransition A' A A'' i j hij hexact hmono hVU
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono hUW := by
  simp only [unSnakeTarget, unSnakeTargetTransition]
  refine (cancel_epi (cokernel.π (ModuleCat.ofHom
    (unResidualNorm A' A A'' i j hij hexact hmono V)))).1 ?_
  simp only [cokernel.map]
  simp [cokernel.π_desc, cokernel.π_desc_assoc]

/-- **The cofiltered inverse system of the terminal snake target**
`(A')^G/N_{G/·}A'(·)`: the functor on `OpenNormalSubgroup G` sending `U` to
`(A')^G/N_{G/U}A'(U) = coker(N_{G/U} : A'(U) → (A')^G)`
(`unSnakeTarget … U`), with the `cokernel.map` norm transitions
`unSnakeTargetTransition`.  Functoriality holds because the target leg of each
`cokernel.map` is the identity on the level-independent invariants `(A')^G`. -/
-- blueprint.tex cf:tate-les-lc(i) (inverse system of the snake target `(A')^G/N_{G/·}A'(·)`)
@[implicit_reducible]
noncomputable def unSnakeTargetDiagram (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := unSnakeTarget A' A A'' i j hij hexact hmono U
  map {_V _U} φ := unSnakeTargetTransition A' A A'' i j hij hexact hmono (leOfHom φ)
  map_id U := unSnakeTargetTransition_self A' A A'' i j hij hexact hmono U
  map_comp φ ψ :=
    unSnakeTargetTransition_comp A' A A'' i j hij hexact hmono (leOfHom φ) (leOfHom ψ)

/-! ## The cofiltered limits `varprojlim_U` -/

/-- **`varprojlim_U X(A'',U)`**: the cofiltered limit of the terminal snake
source inverse system.  This is the source object of the assembled profinite
snake connecting map (before the `-1`-flexibility source identification of the
sibling child). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U X(A'',U)`)
@[implicit_reducible]
noncomputable def unSnakeSourceLimit (A'' : Rep k G) : ModuleCat.{u} k :=
  limit (unSnakeSourceDiagram A'')

/-- **`varprojlim_U ((A')^G/N_{G/U}A'(U))`**: the cofiltered limit of the terminal
snake target inverse system.  The sibling target-reconciliation child identifies
this with `tateProfinite A' 0` via the sorry-free `tateProfiniteZeroIsoQuot`
(`cf:universal-norms-lc`(i)). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U ((A')^G/N_{G/U}A'(U))`)
@[implicit_reducible]
noncomputable def unSnakeTargetLimit (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) : ModuleCat.{u} k :=
  limit (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)

/-! ## Concrete `k`-submodule inverse-limit presentation of the snake target

Mirroring the sorry-free machinery of `TateProfiniteZeroIsoQuot.lean`
(`tateZeroLimitSub` / `tateZeroLimitCone` / `tateZeroLimitConeIsLimit` /
`tateProfiniteZeroInvLimIso`), we present `unSnakeTargetLimit …` as the concrete
`k`-submodule inverse limit of `unSnakeTargetDiagram …`.  This is a purely formal
concrete-limit presentation: no `IsLevelCompact` hypothesis is needed.

Unlike `tateZeroLimitSub` (over the opposite poset `(OpenNormalSubgroup G)ᵒᵈ`,
because its transitions run coarser → finer), the snake target is indexed over
the **non-opposite** poset `OpenNormalSubgroup G`, matching `unSnakeTargetDiagram`
(transitions `unSnakeTargetTransition … (h : V ≤ U)` run `V → U`).  The
coherent-family condition is therefore `transition h (x V) = x U` for `V ≤ U`,
and the construction needs no per-layer conjugating iso: the diagram objects
`unSnakeTarget … U` are literally the components of the ambient product. -/

/-- The coherent-family `k`-submodule of the snake-target diagram: tuples `(x_U)`
with `unSnakeTargetTransition … h (x_V) = x_U` for every `V ≤ U`.  This is the
concrete carrier of `varprojlim_U ((A')^G/N_{G/U}A'(U))` (over the non-opposite
poset `OpenNormalSubgroup G`), the `Submodule k` refinement realising
`unSnakeTargetLimit …`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U ((A')^G/N_{G/U}A'(U))` as a `k`-submodule)
noncomputable def unSnakeTargetLimitSub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    Submodule k (∀ U : OpenNormalSubgroup G, unSnakeTarget A' A A'' i j hij hexact hmono U) where
  carrier := { x | ∀ (V U : OpenNormalSubgroup G) (h : V ≤ U),
    (unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom (x V) = x U }
  zero_mem' := by intro V U h; simp
  add_mem' hx hy := by intro V U h; simp only [Pi.add_apply, map_add, hx V U h, hy V U h]
  smul_mem' c x hx := by intro V U h; simp only [Pi.smul_apply, map_smul, hx V U h]

theorem mem_unSnakeTargetLimitSub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {x} :
    x ∈ unSnakeTargetLimitSub A' A A'' i j hij hexact hmono
      ↔ ∀ (V U : OpenNormalSubgroup G) (h : V ≤ U),
          (unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom (x V) = x U :=
  Iff.rfl

/-- Evaluation-at-`U` `k`-linear map on `↥(unSnakeTargetLimitSub …)`. -/
-- `@[implicit_reducible]`: a transparent wrapper (the composite `proj U ∘ₗ subtype` of two
-- known Mathlib maps).
@[implicit_reducible]
noncomputable def unSnakeTargetLimitSubEval (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono)
      →ₗ[k] unSnakeTarget A' A A'' i j hij hexact hmono U :=
  (LinearMap.proj U).comp (unSnakeTargetLimitSub A' A A'' i j hij hexact hmono).subtype

@[simp]
theorem unSnakeTargetLimitSubEval_apply (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono)) :
    unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U x = x.1 U := rfl

/-- The explicit cone over `unSnakeTargetDiagram …` with cone point
`ModuleCat.of k ↥(unSnakeTargetLimitSub …)`: the leg at `U` is evaluation at `U`.
Naturality is exactly the coherent-family condition. -/
-- blueprint.tex cf:tate-les-lc(i) (limit cone of the snake-target inverse system)
noncomputable def unSnakeTargetLimitCone (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    Cone (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) where
  pt := ModuleCat.of k ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono)
  π :=
    { app := fun U =>
        ModuleCat.ofHom (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U)
      naturality := fun V U φ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (x.2 V U (leOfHom φ)).symm }

-- `@[implicit_reducible]`: a transparent wrapper (`Cone.mk` of the known point
-- `ModuleCat.of k ↥(unSnakeTargetLimitSub …)` and evaluation legs, like a `ShortComplex.mk` of
-- known maps), so its point and legs are visible at `.implicit` transparency.
attribute [implicit_reducible] unSnakeTargetLimitCone

/-- The cone `unSnakeTargetLimitCone` is a limit cone. -/
-- blueprint.tex cf:tate-les-lc(i) (limit-cone universality of the snake target)
noncomputable def unSnakeTargetLimitConeIsLimit (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    IsLimit (unSnakeTargetLimitCone A' A A'' i j hij hexact hmono) where
  lift s := ModuleCat.ofHom <|
    LinearMap.codRestrict (unSnakeTargetLimitSub A' A A'' i j hij hexact hmono)
      (LinearMap.pi fun U => (s.π.app U).hom)
      (fun x V U h => by
        have hw := congrArg (fun m => m x) (s.w (homOfLE h))
        exact hw)
  fac s U := by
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
    have hval := congrArg (fun mm => mm x) (hm U)
    exact hval

/-- **The concrete `k`-submodule inverse-limit presentation of the snake target.**
`unSnakeTargetLimit … = varprojlim_U ((A')^G/N_{G/U}A'(U))` is the concrete
`k`-module inverse limit `↥(unSnakeTargetLimitSub …)`.  Purely formal — no
`IsLevelCompact` hypothesis is required. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U ((A')^G/N_{G/U}A'(U))` inverse-limit presentation)
noncomputable def unSnakeTargetInvLimIso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ≅
      ModuleCat.of k ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono) :=
  limit.isoLimitCone
    ⟨unSnakeTargetLimitCone A' A A'' i j hij hexact hmono,
      unSnakeTargetLimitConeIsLimit A' A A'' i j hij hexact hmono⟩

-- `@[implicit_reducible]`: a transparent wrapper (`limit.isoLimitCone` of the explicit limit
-- cone), so Mathlib's `limit.isoLimitCone_hom_π`/`_inv_π` apply to it at `.implicit`
-- transparency (separate `attribute` command: the signature text stays as at `port-source`).
attribute [implicit_reducible] unSnakeTargetInvLimIso

theorem unSnakeTargetLimitCone_π_app (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (unSnakeTargetLimitCone A' A A'' i j hij hexact hmono).π.app U
      = ModuleCat.ofHom (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U) := rfl

/-- The cone-leg law of `unSnakeTargetInvLimIso`: its `hom` followed by evaluation at `U`
is the limit projection at `U`. -/
@[reassoc]
theorem unSnakeTargetInvLimIso_hom_eval (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).hom
        ≫ ModuleCat.ofHom (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U)
      = limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U := by
  rw [← unSnakeTargetLimitCone_π_app]
  exact limit.isoLimitCone_hom_π _ U

/-- The cone-leg law of `unSnakeTargetInvLimIso`: its `inv` followed by the limit
projection at `U` is evaluation at `U`. -/
@[reassoc]
theorem unSnakeTargetInvLimIso_inv_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
      = ModuleCat.ofHom (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U) := by
  rw [← unSnakeTargetLimitCone_π_app]
  exact limit.isoLimitCone_inv_π _ U

/-! ## The `k`-linear diagonal of invariants into the snake-target limit

Mirroring `tateZeroDiagLinear` (`TateProfiniteZeroIsoQuot.lean`), we build the
`k`-linear diagonal `(A')^G → varprojlim_U ((A')^G/N_{G/U}A'(U))` sending an
invariant `c` to the CONSTANT coherent family of its classes `[c]_U`.  Since each
level object is a categorical `cokernel`, the class `[c]_U` is
`cokernel.π (unResidualNorm … U)` applied to `c`, and the target transitions are
induced by `𝟙` on `(A')^G`, so a constant family is automatically coherent.

The kernel of this diagonal is computed against the universal norms
`N_G A' = ⋂_U N_{G/U}(A')^U` (`universalNorms`).  The one non-formal input is the
**layer comparison** between the residual norm images `range(unResidualNorm … U)`
and the `\UN`-layer norm images `normImage A' U`: the residual leg only norms
those `(A')^U`-elements whose `i`-image lands in `\UN_U(A)`, so it is a *smaller*
submodule of `(A')^G` per level, yet the two down-directed families have the same
intersection over all `U` (blueprint.tex ~7455–7470).  The `⊇`-per-level
direction is elementary and proved here (`unResidualNorm_range_le_normImage`); the
intersection-level `⊆` is deferred to the layer-comparison grand-child. -/

/-- Exactness of the `ModuleCat` cokernel: an element of the target maps to `0`
under `cokernel.π f` iff it lies in the range of `f`.  This is the concrete
cokernel description `ModuleCat.cokernelIsoRangeQuotient`. -/
-- blueprint.tex cf:tate-les-lc(i) (cokernel exactness `[y] = 0 ↔ y ∈ range`)
theorem cokernelπ_hom_apply_eq_zero_iff {X Y : ModuleCat.{u} k} (f : X ⟶ Y) (y : Y) :
    (cokernel.π f).hom y = 0 ↔ y ∈ LinearMap.range f.hom := by
  have key : (ModuleCat.cokernelIsoRangeQuotient f).hom.hom ((cokernel.π f).hom y)
      = Submodule.Quotient.mk (p := LinearMap.range f.hom) y := by
    have h := congrArg (fun m => m.hom y)
      (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f := f))
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Submodule.mkQ_apply] at h
    exact h
  constructor
  · intro hy
    have h0 : Submodule.Quotient.mk (p := LinearMap.range f.hom) y = 0 := by
      rw [← key, hy, map_zero]
    rwa [Submodule.Quotient.mk_eq_zero] at h0
  · intro hy
    have hmk : Submodule.Quotient.mk (p := LinearMap.range f.hom) y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hy
    have hmono : Function.Injective (ModuleCat.cokernelIsoRangeQuotient f).hom.hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hmono
    rw [key, hmk, map_zero]

/-- Coherence of the constant family `[c]_U`: the target transition `N_{U/V}`
sends `[c]_V` to `[c]_U`, because it is a `cokernel.map` induced by `𝟙` on the
level-independent invariants `(A')^G` (`cokernel.π_desc`). -/
-- blueprint.tex cf:tate-les-lc(i) (constant family is coherent)
theorem unSnakeTargetTransition_cokernelπ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (c : invariants A'.ρ) :
    (unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom
        ((cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono V))).hom c)
      = (cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c := by
  have hc : cokernel.π (ModuleCat.ofHom
        (unResidualNorm A' A A'' i j hij hexact hmono V))
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono h
      = cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U)) := by
    simp only [unSnakeTargetTransition, cokernel.map, Category.id_comp]
    exact cokernel.π_desc _ _ _
  have hcomp := congrArg (fun m => m.hom c) hc
  -- BUMP (A.1): `rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp` no longer finds
  -- `Hom.hom (?f ≫ ?g)` at `implicit` transparency; the two sides are `default`-defeq.
  exact hcomp

/-- **The `k`-linear diagonal** `(A')^G →ₗ[k] varprojlim_U ((A')^G/N_{G/U}A'(U))`.
Sends an invariant `c` to the constant coherent family of its classes
`[c]_U = cokernel.π (unResidualNorm … U) c`.  The `k`-linear refinement mirroring
`tateZeroDiagLinear`. -/
-- blueprint.tex cf:tate-les-lc(i) (`(A')^G → varprojlim_U ((A')^G/N_{G/U}A'(U))`, ~7455–7470)
noncomputable def unSnakeTargetDiagLinear (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    invariants A'.ρ →ₗ[k] ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono) where
  toFun c := ⟨fun U => (cokernel.π (ModuleCat.ofHom
      (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c, fun V U h =>
        unSnakeTargetTransition_cokernelπ A' A A'' i j hij hexact hmono h c⟩
  map_add' a b := by
    apply Subtype.ext; funext U
    exact map_add (cokernel.π (ModuleCat.ofHom
      (unResidualNorm A' A A'' i j hij hexact hmono U))).hom a b
  map_smul' r a := by
    apply Subtype.ext; funext U
    exact map_smul (cokernel.π (ModuleCat.ofHom
      (unResidualNorm A' A A'' i j hij hexact hmono U))).hom r a

@[simp]
theorem unSnakeTargetDiagLinear_apply (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (c : invariants A'.ρ)
    (U : OpenNormalSubgroup G) :
    (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U
      = (cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c := rfl

/-- **`⊇`-per-level layer comparison.**  Every residual norm image lies inside the
`\UN`-layer norm image: for `x ∈ A'(U)`, `N_{G/U}(x') = layerNorm A' U (x')` with
`x' ∈ (A')^U`, which is a generator of `normImage A' U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`range(unResidualNorm … U) ⊆ normImage A' U`)
theorem unResidualNorm_mem_normImage (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    ((unResidualNorm A' A A'' i j hij hexact hmono U x : invariants A'.ρ) : A')
      ∈ normImage A' U := by
  rw [normImage]
  refine Submodule.mem_map.2
    ⟨layerNorm A' U (unResidualPreimageFixed A' A A'' i j hexact hmono U x),
      LinearMap.mem_range_self _ _, ?_⟩
  rw [Submodule.subtype_apply, unResidualNorm_coe]

/-- **Universal norms are norms of `\UN`-layer universal norms**
(`cf:universal-norms-lc`, blueprint.tex ~7455–7470).  For level-compact `A'`, if
`(↑c)` is an `N_{G/V}`-norm image from *every* level `V`, then already at a
*fixed* level `U` there is a single `U`-fixed element `x'` that is itself a
**universal norm** of the layer, `x' ∈ \UN_U(A')`, with `N_{G/U}(x') = ↑c`.

This is the Mittag-Leffler / Cantor finite-intersection compactness step, modelled
on `tateZeroDiag_surjective` (`UniversalNormLimits.lean`): the fibres
`S_V = {x' | N_{G/U}(x') = c} ∩ N_{U/V}(A'^V)` over the down-directed cofinal
system `V ≤ U` are nonempty (from norm membership at `V` via norm transitivity
`layerNorm_comp_normTransition`), closed and compact in the level-compact layer
`(A')^U` (`layerNorm_continuous`, `continuous_layerNormTransition`), so their
intersection is nonempty; any common point lands in
`⋂_{V ≤ U} N_{U/V}(A'^V) = \UN_U(A')`. -/
-- blueprint.tex cf:universal-norms-lc (`N_G A' = N_{G/U}(\UN_U(A'))`, ~7455–7470)
-- Proof length (~65 lines). Necessary: it sets up the level topologies on `(A')^U`/`(A')^V`
-- and checks the three Cantor hypotheses (directed, closed, nonempty) for the fibres. General
-- lemma: the Cantor core is Mathlib's
-- `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`; the fibre-family
-- set-up duplicates `tateZeroDiag_surjective` (`UniversalNormLimits.lean`) and
-- `unSnakeTargetDiagLinear_surjective` below, but over different index posets and carriers, so a
-- shared lemma would need a coherent-fibre interface no other consumer has yet. Strategy is the
-- blueprint's; not circular.
theorem exists_mem_layerUniversalNorms_layerNorm_eq
    (A' : Rep k G) (hA' : IsLevelCompact A') (c : invariants A'.ρ)
    (h : ∀ V : OpenNormalSubgroup G, ((c : invariants A'.ρ) : A') ∈ normImage A' V)
    (U : OpenNormalSubgroup G) :
    ∃ x' ∈ layerUniversalNorms A' U,
      ((layerNorm A' U x' : Rep.quotientToInvariants A' U.toSubgroup) : A')
        = ((c : invariants A'.ρ) : A') := by
  classical
  let tU : TopologicalSpace (Rep.quotientToInvariants A' U.toSubgroup) :=
    hA'.topology U.toOpenSubgroup
  have : CompactSpace (Rep.quotientToInvariants A' U.toSubgroup) :=
    hA'.compactSpace U.toOpenSubgroup
  have : T2Space (Rep.quotientToInvariants A' U.toSubgroup) := hA'.t2Space U.toOpenSubgroup
  have : Nonempty {V : OpenNormalSubgroup G // V ≤ U} := ⟨⟨U, le_refl U⟩⟩
  -- `c` viewed as a `U`-fixed element of `(A')^U`
  set cU : Rep.quotientToInvariants A' U.toSubgroup :=
    ⟨(c : invariants A'.ρ), (mem_invariants (A'.ρ.comp U.toSubgroup.subtype) _).mpr
      (fun u => ((mem_invariants A'.ρ _).mp c.2) u.val)⟩ with hcU
  -- fibre family over the cofinal system `V ≤ U`
  set S : {V : OpenNormalSubgroup G // V ≤ U} →
      Set (Rep.quotientToInvariants A' U.toSubgroup) :=
    fun V => {x' | layerNorm A' U x' = cU} ∩
      (LinearMap.range (layerNormTransition (A := A') V.2) : Set _) with hS
  -- the norm-value fibre is closed (preimage of a point under the continuous norm)
  have hNormClosed :
      IsClosed {x' : Rep.quotientToInvariants A' U.toSubgroup | layerNorm A' U x' = cU} :=
    isClosed_eq (layerNorm_continuous hA' U) continuous_const
  -- each `N_{U/V}(A'^V)` is closed (compact image of the compact layer `A'^V`)
  have hRangeClosed : ∀ V : {V : OpenNormalSubgroup G // V ≤ U},
      IsClosed (LinearMap.range (layerNormTransition (A := A') V.2)
        : Set (Rep.quotientToInvariants A' U.toSubgroup)) := by
    intro V
    let tV : TopologicalSpace (Rep.quotientToInvariants A' V.1.toSubgroup) :=
      hA'.topology V.1.toOpenSubgroup
    have : @CompactSpace _ tV := hA'.compactSpace V.1.toOpenSubgroup
    have hcont : @Continuous _ _ tV tU (layerNormTransition (A := A') V.2) :=
      continuous_layerNormTransition hA' V.2
    have hr : (LinearMap.range (layerNormTransition (A := A') V.2)
          : Set (Rep.quotientToInvariants A' U.toSubgroup))
        = Set.range (layerNormTransition (A := A') V.2) := by
      ext x; simp [LinearMap.mem_range]
    rw [hr]
    exact (@isCompact_range _ _ tV tU _ _ hcont).isClosed
  have hScl : ∀ V, IsClosed (S V) := fun V => hNormClosed.inter (hRangeClosed V)
  -- nonempty: from norm-membership at `V`, take `x' := N_{U/V}(w)`
  have hne : ∀ V, (S V).Nonempty := by
    intro V
    have hV := h V.1
    rw [normImage, Submodule.mem_map] at hV
    obtain ⟨z, hzrange, hzc⟩ := hV
    rw [LinearMap.mem_range] at hzrange
    obtain ⟨w, rfl⟩ := hzrange
    refine ⟨layerNormTransition (A := A') V.2 w, ?_, LinearMap.mem_range_self _ _⟩
    change layerNorm A' U (layerNormTransition (A := A') V.2 w) = cU
    apply Subtype.ext
    rw [hcU, layerNorm_comp_normTransition V.2 w]
    exact hzc
  -- antitone in `V`, hence directed by `⊇`
  have hanti : ∀ {V W : {V : OpenNormalSubgroup G // V ≤ U}}, V.1 ≤ W.1 → S V ⊆ S W := by
    intro V W hVW x' hx'
    refine ⟨hx'.1, ?_⟩
    obtain ⟨b, hb⟩ := hx'.2
    exact ⟨layerNormTransition (A := A') hVW b, by
      rw [layerNormTransition_comp hVW W.2 b]; exact hb⟩
  have hdir : Directed (· ⊇ ·) S := fun V W =>
    ⟨⟨V.1 ⊓ W.1, le_trans inf_le_left V.2⟩, hanti inf_le_left, hanti inf_le_right⟩
  obtain ⟨x', hx'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne (fun V => (hScl V).isCompact) hScl
  refine ⟨x', ?_, ?_⟩
  · rw [mem_layerUniversalNorms]
    exact fun V => (Set.mem_iInter.mp hx' V).2
  · have hnorm : layerNorm A' U x' = cU := (Set.mem_iInter.mp hx' ⟨U, le_refl U⟩).1
    rw [hnorm, hcU]

/-- **Intersection-level layer comparison (the residual-vs-`\UN` comparison).**
If `(↑c)` is a `\UN`-layer norm from *every* level `V`, then `c` is a *residual*
norm at each individual level `U`.  Although `range(unResidualNorm … U)` is a
strict submodule of `normImage A' U` per level (the residual leg only norms
`(A')^U`-elements whose `i`-image lands in `\UN_U(A)`), the two down-directed
families share the same intersection: `⋂_U range(unResidualNorm … U) = N_G A'`
(blueprint.tex ~7455–7470).

Proof: the compactness step `exists_mem_layerUniversalNorms_layerNorm_eq`
produces a `U`-fixed layer universal norm `x' ∈ \UN_U(A')` with `N_{G/U}(x') = c`.
Its `i`-image `i(x') ∈ \UN_U(A)` (`fhom_mem_layerUniversalNorms`) lies in
`A'(U) = ker(N_U(j))` (because `i ≫ j = 0`), so it is a residual witness whose
left-leg norm `N_{G/U}` recovers `c` (the residual preimage of `i(x')` is `x'`
itself by injectivity of `i`).

The `hA' : IsLevelCompact A'` hypothesis is a blueprint standing hypothesis of
the level-compact LES `cf:tate-les-lc` (the compactness step is genuinely a
Cantor finite-intersection argument, false without it — cf. `ℤ ↪ ℤ_p`); it is
not a strengthening, and is threaded through the sole caller
`unSnakeTargetDiagLinear_ker` at no downstream cost. -/
-- blueprint.tex cf:tate-les-lc(i) (`⋂_U range(unResidualNorm … U) = N_G A'`, ~7455–7470)
theorem mem_unResidualNorm_range_of_forall_mem_normImage
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (c : invariants A'.ρ)
    (h : ∀ V : OpenNormalSubgroup G, ((c : invariants A'.ρ) : A') ∈ normImage A' V)
    (U : OpenNormalSubgroup G) :
    c ∈ LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U) := by
  obtain ⟨x', hx'UN, hx'norm⟩ :=
    exists_mem_layerUniversalNorms_layerNorm_eq A' hA' c h U
  -- `i(x') ∈ \UN_U(A)`; package as the residual layer witness `y`
  have hiUN : (fixedRepMap A' A i U.toSubgroup).hom x' ∈ layerUniversalNorms A U :=
    fhom_mem_layerUniversalNorms A' A i U hx'UN
  set y : layerUniversalNorms A U :=
    ⟨(fixedRepMap A' A i U.toSubgroup).hom x', hiUN⟩ with hy
  -- `y ∈ ker(N_U(j)) = A'(U)`, using `i ≫ j = 0`
  have hyker : y ∈ unResidualA' A A'' j U := by
    rw [mem_unResidualA']
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, unNormImageMap_coe]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, fixedRepMap_val]
    change j.hom (((y : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A) = 0
    have hyv : (((y : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A)
        = i.hom (x' : A') := fixedRepMap_val A' A i U x'
    rw [hyv]
    have : (i ≫ j).hom (x' : A') = (0 : A' ⟶ A'').hom (x' : A') :=
      congrArg (fun f : A' ⟶ A'' => f.hom (x' : A')) hij
    simpa using this
  set xe : ↥(unResidualA' A A'' j U) := ⟨y, hyker⟩ with hxe
  -- the residual preimage of `y = i(x')` is `x'` itself (injectivity of `i`)
  have hpre : ((unResidualPreimageFixed A' A A'' i j hexact hmono U xe :
        Rep.quotientToInvariants A' U.toSubgroup) : A') = (x' : A') := by
    rw [unResidualPreimageFixed_coe]
    have key : i.hom (unResidualPreimage A' A A'' i j hexact hmono U xe)
        = i.hom (x' : A') := by
      rw [unResidualPreimage_spec, unResidualToA_apply]
      exact fixedRepMap_val A' A i U x'
    exact hmono key
  have hpre' : unResidualPreimageFixed A' A A'' i j hexact hmono U xe = x' :=
    Subtype.ext hpre
  -- hence the left-leg norm recovers `c`
  refine ⟨xe, ?_⟩
  apply Subtype.ext
  rw [unResidualNorm_coe, hpre']
  exact hx'norm

/-- **Kernel of the snake-target diagonal.**  `c ∈ ker` iff every class `[c]_U`
vanishes, i.e. `c` is a residual norm at every level, which (via the layer
comparison) is exactly `(↑c) ∈ N_G A'`, i.e. `c ∈ (universalNorms A').comap …`. -/
-- blueprint.tex cf:tate-les-lc(i) (`ker(diagonal) = N_G A' ∩ (A')^G`, ~7455–7470)
theorem unSnakeTargetDiagLinear_ker (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A') :
    LinearMap.ker (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono)
      = (universalNorms A').comap (invariants A'.ρ).subtype := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_universalNorms]
  constructor
  · -- `c ∈ ker` ⟹ every class vanishes ⟹ residual norm ⟹ `\UN`-norm at each `U`
    intro hker U
    -- `rw`, not `simp only`: `unSnakeTargetDiagLinear_apply` is `rfl`, and `simp … at` would
    -- change `hzero`'s type by a bare defeq (a seam on `unSnakeTargetDiagLinear`).
    have hzero : (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U = 0 := by
      rw [hker, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [unSnakeTargetDiagLinear_apply] at hzero
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 ((cokernelπ_hom_apply_eq_zero_iff
      (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) c).mp hzero)
    rw [ModuleCat.hom_ofHom] at hx
    have hmem := unResidualNorm_mem_normImage A' A A'' i j hij hexact hmono U x
    rwa [hx] at hmem
  · -- `(↑c) ∈ N_{G/U}(A')^U` for all `U` ⟹ residual norm at each `U` ⟹ classes vanish
    intro h
    apply Subtype.ext; funext U
    rw [unSnakeTargetDiagLinear_apply]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    refine (cokernelπ_hom_apply_eq_zero_iff
      (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) c).mpr ?_
    exact mem_unResidualNorm_range_of_forall_mem_normImage
      A' A A'' i j hij hexact hmono hA' c h U

/-- **Diagonal-kernel ⟺ limit-class-zero bridge (part b of the target-presentation
reconcile).**  The *class* of an invariant `c₀` in the snake-target limit — its
image `[c₀] = (unSnakeTargetInvLimIso …).inv (unSnakeTargetDiagLinear … c₀)`
under the concrete-limit identification of the diagonal class — vanishes iff
`c₀ ∈ ker(unSnakeTargetDiagLinear …)`, which by `unSnakeTargetDiagLinear_ker`
(needs `hA'`) is exactly `(↑c₀) ∈ N_G A' = universalNorms A'`.

This reconciles the *limit-class* presentation of `Θ⁰(G,A')` — where
`unSnakeZeroLimitExact` delivers `[c₀] = 0` — with the *diagonal* presentation,
where the universal-norm kernel `unSnakeTargetDiagLinear_ker` lives, closing the
final descent step of `relNegOneFibre_normImage_universalNorms` onto
`universalNorms A'`.  The forward step is just injectivity of the iso-inverse
`unSnakeTargetInvLimIso.inv` (so `[c₀] = 0 ↔ diag c₀ = 0`), matching the sibling
part-(a) presentation of the same class. -/
-- blueprint.tex cf:tate-les-lc(i) (limit-class-zero ⟺ `N_G A'`, ~7455–7470)
theorem unSnakeTargetInvLimIso_diag_eq_zero_iff (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (c₀ : invariants A'.ρ) :
    (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv.hom
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c₀) = 0
      ↔ ((c₀ : invariants A'.ρ) : A') ∈ universalNorms A' := by
  set e := unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono with he
  -- `.inv.hom` is the inverse leg of an iso, hence injective: `[c₀] = 0 ↔ diag c₀ = 0`.
  have hinj : Function.Injective e.inv.hom := by
    intro a b hab
    have h2 := congrArg e.hom.hom hab
    rwa [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply] at h2
  rw [show (0 : unSnakeTargetLimit A' A A'' i j hij hexact hmono)
        = e.inv.hom 0 from (map_zero _).symm,
    hinj.eq_iff, ← LinearMap.mem_ker,
    unSnakeTargetDiagLinear_ker A' A A'' i j hij hexact hmono hA',
    Submodule.mem_comap, Submodule.subtype_apply]

/-- **Crux layer-compactness sublemma:** the residual-preimage image
`range(unResidualPreimageFixed … U)` is a *closed* submodule of the compact
Hausdorff residual-preimage layer `(A')^U` (topology `hlc.topology U.toOpenSubgroup`).
The residual leg factors through this submodule (`x ↦ x'`, `x' ∈ (A')^U` the unique
`i`-preimage of `(x : A)`), and once this submodule is closed — hence compact — its
continuous norm image is closed in `(A')^G`; that is the content of
`unResidualNorm_range_isClosed`, which reduces to this lemma.  This is the
residual-preimage-layer analogue of the whole-layer compactness input to
`tateZeroDenom_isClosed` and of `residualNormSubmodule_isClosed`
(`DegreeZeroFlexibilityResidualCompact.lean`), adapted to `unResidualPreimageFixed`
rather than `FlexibleFamily.residualRep`.  Deferred to the grand-child. -/
--
-- Faithful formulation correction (see this lemma's proof-discharge task): the
-- blueprint's `cf:tate-les-lc` sequence is one of *level-compact* modules `A', A,
-- A''` *with continuous maps*, so the level-compactness of `A`/`A''` and the two
-- continuity witnesses `hi/hj` (`IsContinuousFixedMap`, the blueprint's "with
-- continuous maps" datum, provably NOT derivable from level-compactness of `A'`
-- alone) are genuine standing hypotheses.  They are required here: the ambient
-- `A`-layer `A^U` carries no topology under `hA'` alone, so the closedness of
-- `range(A'(U) → (A')^U)` cannot be established from `hA'` only.  These four data
-- are threaded from the terminal-snake callers (`tateδZeroSnake`), which already
-- carry them.
-- blueprint.tex cf:tate-les-lc(i) (`range(A'(U) → (A')^U)` closed in `(A')^U`, ~7455–7470)
theorem unResidualPreimageFixed_range_isClosed (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hA'.topology U.toOpenSubgroup)
      (SetLike.coe (LinearMap.range
        (unResidualPreimageFixed A' A A'' i j hexact hmono U))) := by
  -- The residual-preimage image is *exactly* the residual submodule `A'(U) ⊆ (A')^U`
  -- (`unResidualSub`), whose closedness in the compact `(A')^U` is `isClosed_unResidualSub`
  -- (using continuity `hi/hj` and level-compactness `hA/hA''`).  `x' ∈ (A')^U` is in the
  -- range iff its `i`-image `i.hom x'` is a `U`-layer universal norm of `A` killed by `j`
  -- (the `j`-kill being automatic on `range i` by exactness), i.e. `fixedRepMap i x' ∈
  -- unResidualFixed`, i.e. `x' ∈ unResidualSub`.
  have hEq : LinearMap.range (unResidualPreimageFixed A' A A'' i j hexact hmono U)
      = unResidualSub A' A A'' i j U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [unResidualSub, Submodule.mem_comap]
      have hval : (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap
            (unResidualPreimageFixed A' A A'' i j hexact hmono U x)
          = ((x : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) := by
        apply Subtype.ext
        -- underlying `A`-values agree; `fixedRepMap_val`/`unResidualPreimageFixed_coe`
        -- are definitional, so this is `unResidualPreimage_spec` + `unResidualToA_apply`.
        change i.hom (unResidualPreimage A' A A'' i j hexact hmono U x)
          = (((x : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A)
        rw [unResidualPreimage_spec, unResidualToA_apply]
      rw [hval, unResidualFixed, Submodule.mem_map]
      exact ⟨(x : layerUniversalNorms A U), x.2, rfl⟩
    · intro x' hx'
      rw [unResidualSub, Submodule.mem_comap, unResidualFixed, Submodule.mem_map] at hx'
      obtain ⟨c, hc, hcx'⟩ := hx'
      refine ⟨⟨c, hc⟩, ?_⟩
      apply Subtype.ext
      rw [unResidualPreimageFixed_coe]
      have key : i.hom (unResidualPreimage A' A A'' i j hexact hmono U ⟨c, hc⟩)
          = i.hom (x' : A') := by
        rw [unResidualPreimage_spec, unResidualToA_apply]
        -- `((c : Rep.quotientToInvariants A U) : A) = i.hom x'` by taking underlying values
        -- of `hcx'`
        -- (`fixedRepMap_val` is definitional).
        exact congrArg Subtype.val hcx'
      exact hmono key
  rw [hEq]
  exact isClosed_unResidualSub hA' hA hA'' hi hj U

/-- **Closedness of the residual norm denominator.**  For level-compact `A'`, each
residual-norm image `range(unResidualNorm … U)` is a closed subset of the compact
Hausdorff `(A')^G` (topology `invariantsTopology hlc`).  It is the image, under the
continuous norm map `layerNorm A' U`, of the residual layer
`A'(U) = ker(N_U(j))` (via `unResidualPreimageFixed`), which is a closed — hence
compact — submodule of the compact layer `(A')^U`.  This is the residual-layer
analogue of `tateZeroDenom_isClosed` (`InvariantsCompact.lean`, whose denominator
is the *full*-layer `normImage A' U`); the residual leg only norms the strictly
smaller `A'(U) ⊆ (A')^U`, so its closedness is a genuinely separate compactness
fact deferred to the grand-child.  It is the sole non-formal topological input of
the snake-target diagonal surjectivity. -/
-- blueprint.tex cf:tate-les-lc(i)
-- (`range(N_{G/U} : A'(U) → (A')^G)` closed in `(A')^G`, ~7455–7470)
-- Proof length (~80 lines). Necessary as structured: the range of `N_{G/U}` is closed because it
-- is the image of a compact set under the continuous map `Φ : (A')^U → (A')^G`, and continuity of
-- `Φ` has to be transported through the embedding `(A')^⊤ ↪ (A')^U` and the homeomorphism
-- `invariantsHomeomorph`. Extraction candidate: continuity of the norm into the full invariants
-- (`hnorm_cont`/`hΦ_cont`) is a statement about `IsLevelCompact` alone and would belong in
-- `LevelCompactMap.lean`; it has no second consumer in this module, so it stays local.
-- Not circular.
theorem unResidualNorm_range_isClosed (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (invariantsTopology hlc)
      (SetLike.coe (LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U))) := by
  -- Mirror of `tateZeroDenom_isClosed` (`InvariantsCompact.lean`): build the continuous
  -- norm map `Φ : (A')^U → (A')^G` transported through the top layer, and exhibit
  -- `range(unResidualNorm … U)` as `Φ '' range(unResidualPreimageFixed … U)`.  The
  -- residual-preimage image is closed (`unResidualPreimageFixed_range_isClosed`), hence
  -- compact in the compact `(A')^U`; its continuous image is compact, hence closed in
  -- the Hausdorff `(A')^G`.
  let := invariantsTopology hlc
  let tU := hlc.topology U.toOpenSubgroup
  let tT := hlc.topology (⊤ : OpenSubgroup G)
  have := invariants_t2Space hlc
  have := hlc.compactSpace U.toOpenSubgroup
  have := hlc.compactSpace (⊤ : OpenSubgroup G)
  have := hlc.t2Space U.toOpenSubgroup
  -- the inclusion `(A')^⊤ → (A')^U` (action of `1`), a continuous embedding
  have hincl : ∀ v : G, v ∈ U.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ (⊤ : OpenSubgroup G) := fun v _ => Subgroup.mem_top _
  set incl : invSub A' (⊤ : OpenSubgroup G) →ₗ[k] invSub A' U.toOpenSubgroup :=
    sigmaMap A' (1 : G) hincl with hincl_def
  have hincl_cont : @Continuous _ _ tT tU incl :=
    hlc.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hincl
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (Subtype.val) hab
    simpa [hincl_def, sigmaMap_apply] using this
  have hincl_emb : @Topology.IsEmbedding _ _ tT tU incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  -- the norm as a map `(A')^U → (A')^⊤`
  have hmem_top : ∀ a : Rep.quotientToInvariants A' U.toSubgroup,
      ((layerNorm A' U a : A')) ∈ invSub A' (⊤ : OpenSubgroup G) := by
    intro a u
    have h := congrArg (Subtype.val)
      (Representation.self_norm_apply (Rep.quotientToInvariants A' U.toSubgroup).ρ (u : G) a)
    exact h
  set normToTop :
      Rep.quotientToInvariants A' U.toSubgroup →ₗ[k] invSub A' (⊤ : OpenSubgroup G) :=
    { toFun := fun a => ⟨(layerNorm A' U a : A'), hmem_top a⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun m a => by apply Subtype.ext; simp } with hnormToTop_def
  have hcomp :
      (incl : invSub A' (⊤ : OpenSubgroup G) → invSub A' U.toOpenSubgroup) ∘ normToTop
      = ⇑(layerNorm A' U) := by
    funext a
    apply Subtype.ext
    simp [hincl_def, hnormToTop_def, sigmaMap_apply]
  have hnorm_cont : @Continuous _ _ tU tT normToTop := by
    rw [hincl_emb.continuous_iff, hcomp]
    exact layerNorm_continuous hlc U
  -- transport into `(A')^G` along the homeomorphism
  set Φ : Rep.quotientToInvariants A' U.toSubgroup → invariants A'.ρ :=
    fun a => (invariantsEquivTop A').symm (normToTop a) with hΦ_def
  have hΦ_cont : @Continuous _ _ tU (invariantsTopology hlc) Φ := by
    have hsymm := (invariantsHomeomorph hlc).symm.continuous
    exact hsymm.comp hnorm_cont
  have hΦ_val : ∀ a, ((Φ a : invariants A'.ρ) : A')
      = ((layerNorm A' U a : A')) := by
    intro a
    rw [hΦ_def]
    beta_reduce
    rw [invariantsEquivTop, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
    rfl
  -- the residual leg is `Φ` post-composed with the preimage map
  have hpoint : ∀ x, Φ (unResidualPreimageFixed A' A A'' i j hexact hmono U x)
      = unResidualNorm A' A A'' i j hij hexact hmono U x := by
    intro x
    apply Subtype.ext
    rw [hΦ_val, ← unResidualNorm_coe]
  -- `range(unResidualPreimageFixed … U)` is closed, hence compact, in the compact `(A')^U`
  have hScl : @IsClosed _ tU
      (SetLike.coe (LinearMap.range
        (unResidualPreimageFixed A' A A'' i j hexact hmono U))) :=
    unResidualPreimageFixed_range_isClosed A' A A'' i j hexact hmono hlc hA hA'' hi hj U
  have hScompact := hScl.isCompact
  -- `range(unResidualNorm … U) = Φ '' range(unResidualPreimageFixed … U)`
  have hrange :
      SetLike.coe (LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U))
        = Φ '' (SetLike.coe (LinearMap.range
            (unResidualPreimageFixed A' A A'' i j hexact hmono U))) := by
    rw [LinearMap.coe_range, LinearMap.coe_range, ← Set.range_comp]
    exact congrArg Set.range (funext fun x => (hpoint x).symm)
  rw [hrange]
  exact (hScompact.image hΦ_cont).isClosed

-- blueprint.tex cf:tate-les-lc(i) (per-level `[·]_U` onto)
-- Budget note: `hsurj z` and the final `exact` force the single defeq
-- `cokernel (ofHom (unResidualNorm … U)) =?= unSnakeTarget … U` (the opaque snake-target
-- carrier over the large `unResidualNorm` term); its `whnf` is the only cost here.  This
-- lemma owns that defeq once so the Cantor argument never re-checks it.  MEASURED
-- (hygiene-heartbeats-27): builds green at the 200000 default, so the former
-- `maxHeartbeats 800000` override is unnecessary and is retired.
/-- **Per-level component of the diagonal is surjective.**  The map
`c ↦ [c]_U = (unSnakeTargetDiagLinear … c).1 U` is onto the level object
`unSnakeTarget … U = (A')^G/N_{G/U}A'(U)`, because `cokernel.π` is epi.  Isolated
as its own lemma so the sole `cokernel (ofHom …) =?= unSnakeTarget …` defeq is
checked once here, not repeatedly inside the Cantor argument. -/
theorem unSnakeTargetDiag_component_surjective (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    Function.Surjective
      (fun c => (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U) := by
  intro z
  have hsurj : Function.Surjective (cokernel.π (ModuleCat.ofHom
      (unResidualNorm A' A A'' i j hij hexact hmono U))).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨c, hc⟩ := hsurj z
  refine ⟨c, ?_⟩
  change (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U = z
  rw [unSnakeTargetDiagLinear_apply]
  exact hc

-- blueprint.tex cf:tate-les-lc(i) (`[c]_U = [c']_U ↔ c - c' ∈ range(N_{G/U})`)
-- Budget note: same opaque snake-target-carrier defeq as `_component_surjective`; the
-- `unSnakeTargetDiagLinear_apply` rewrites restate the goal at the cokernel carrier so
-- `sub_eq_zero`/`map_sub` act on cokernel-typed terms.  MEASURED
-- (hygiene-heartbeats-27): builds green at the 200000 default, so the former
-- `maxHeartbeats 800000` override is unnecessary and is retired.
/-- **Fibre description of the diagonal component.**  Two invariants have the same
class `[·]_U` iff their difference is a residual norm at level `U`.  Isolated so
the cokernel-exactness bridge is checked once. -/
theorem unSnakeTargetDiag_component_eq_iff (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (c c' : invariants A'.ρ) :
    (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U
        = (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c').1 U
      ↔ c - c' ∈ LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U) := by
  rw [unSnakeTargetDiagLinear_apply, unSnakeTargetDiagLinear_apply, ← sub_eq_zero, ← map_sub,
    cokernelπ_hom_apply_eq_zero_iff, ModuleCat.hom_ofHom]

/-- **Surjectivity of the snake-target diagonal** (`cf:tate-les-lc`(i)).  For
level-compact `A'`, the diagonal
`(A')^G → varprojlim_U ((A')^G/N_{G/U}A'(U))` is onto.  Cantor's nested-closed-set
intersection over `OpenNormalSubgroup G` on the single compact Hausdorff space
`(A')^G` (`invariantsTopology hlc`): the fibre `S U` over `y_U` is a coset of the
closed denominator `range(unResidualNorm … U)` (`unResidualNorm_range_isClosed`),
nonempty because the component is onto (`unSnakeTargetDiag_component_surjective`),
and antitone in `U` by coherence of `y`, so the cofiltered intersection is
nonempty — exactly the argument of `tateZeroDiag_surjective`
(`UniversalNormLimits.lean`) adapted to the residual layers.  The fibre is phrased
via `[·]_U = (diag ·).1 U` (both `unSnakeTarget`-typed) so the Cantor core never
re-checks the `cokernel =?= unSnakeTarget` defeq (owned by the two bridge lemmas
above). -/
-- blueprint.tex cf:tate-les-lc(i)
-- (`(A')^G → varprojlim_U ((A')^G/N_{G/U}A'(U))` onto, ~7455–7470)
-- Proof length (~50 lines). Necessary: Cantor's intersection on `(A')^G` with fibres that are
-- cosets of the closed denominators `range(unResidualNorm … U)`; the closedness and nonemptiness
-- inputs are already extracted (`unResidualNorm_range_isClosed`,
-- `unSnakeTargetDiag_component_surjective`). The remaining body is the directedness / coherence
-- bookkeeping of `tateZeroDiag_surjective`; see the note on
-- `exists_mem_layerUniversalNorms_layerNorm_eq`. Not circular.
theorem unSnakeTargetDiagLinear_surjective (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    Function.Surjective (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono) := by
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  intro y
  -- the fibre of the diagonal over `y.1 U`, a subset of `(A')^G` (phrased via `[·]_U`)
  set S : OpenNormalSubgroup G → Set (invariants A'.ρ) :=
    fun U => {c | (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).1 U = y.1 U}
      with hS
  -- antitone in `U`: coherence of both `diag c` and `y` gives `S V ⊆ S U` for `V ≤ U`
  have hanti : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V ⊆ S U := by
    intro V U h c hc
    simp only [hS, Set.mem_ofPred_eq] at hc ⊢
    rw [← (mem_unSnakeTargetLimitSub A' A A'' i j hij hexact hmono).1
      (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c).2 V U h, hc,
      (mem_unSnakeTargetLimitSub A' A A'' i j hij hexact hmono).1 y.2 V U h]
  -- the family is downward directed via the cofiltered meet `U₁ ⊓ U₂`
  have hdir : Directed (· ⊇ ·) S :=
    fun U₁ U₂ => ⟨U₁ ⊓ U₂, hanti inf_le_left, hanti inf_le_right⟩
  -- each fibre is nonempty: the per-level component is onto
  have hne : ∀ U, (S U).Nonempty := by
    intro U
    obtain ⟨c, hc⟩ := unSnakeTargetDiag_component_surjective
      A' A A'' i j hij hexact hmono U (y.1 U)
    exact ⟨c, hc⟩
  -- each fibre is a coset of the closed denominator `range(unResidualNorm … U)`
  have hcl : ∀ U, IsClosed (S U) := by
    intro U
    obtain ⟨c₀, hc₀⟩ := unSnakeTargetDiag_component_surjective
      A' A A'' i j hij hexact hmono U (y.1 U)
    have hSeq : S U =
        (· + c₀) '' (SetLike.coe (LinearMap.range
          (unResidualNorm A' A A'' i j hij hexact hmono U))) := by
      ext c
      simp only [hS, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      rw [← hc₀, unSnakeTargetDiag_component_eq_iff A' A A'' i j hij hexact hmono U c c₀]
      constructor
      · intro h
        exact ⟨c - c₀, h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [hSeq]
    exact isClosedMap_add_right c₀ _
      (unResidualNorm_range_isClosed A' A A'' i j hij hexact hmono hlc hA hA'' hi hj U)
  -- Cantor's intersection theorem: a common point exists
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne (fun U => (hcl U).isCompact) hcl
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext U'
  exact Set.mem_iInter.mp hc U'

/-- **`cf:tate-les-lc`(i), `k`-linear form of the terminal target.**  For
level-compact `A'`, the concrete snake-target inverse limit
`↥(unSnakeTargetLimitSub …) = varprojlim_U ((A')^G/N_{G/U}A'(U))` is `k`-linearly
isomorphic to `(A')^G / (N_G A' ∩ (A')^G)`, via the diagonal (surjective with the
universal-norm kernel).  Mirror of `tateZeroLinearQuotEquiv`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U ((A')^G/N_{G/U}A'(U)) ≅ (A')^G/N_G A'`)
noncomputable def unSnakeTargetLinearQuotEquiv (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono) ≃ₗ[k]
      ((invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono)
        (unSnakeTargetDiagLinear_surjective A' A A'' i j hij hexact hmono hlc
          hA hA'' hi hj)).symm.trans
    (Submodule.quotEquivOfEq _ _
      (unSnakeTargetDiagLinear_ker A' A A'' i j hij hexact hmono hlc)))

/-- **`unSnakeTargetLinearQuotEquiv` on the diagonal.**  The diagonal family of an
invariant `c` is sent to its class `[c]`; the API lemma consumers use instead of unfolding
the `LinearEquiv.trans` (mirror of `tateZeroLinearQuotEquiv_diag`). -/
theorem unSnakeTargetLinearQuotEquiv_diag (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (c : invariants A'.ρ) :
    unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hlc hA hA'' hi hj
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c)
      = Submodule.Quotient.mk c := by
  rw [unSnakeTargetLinearQuotEquiv, LinearEquiv.trans_apply,
    show ((unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono).quotKerEquivOfSurjective
        (unSnakeTargetDiagLinear_surjective A' A A'' i j hij hexact hmono hlc hA hA'' hi hj)).symm
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c) = Submodule.Quotient.mk c by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk],
    Submodule.quotEquivOfEq_mk]

/-! ## Source identification of the terminal snake at `i = -1` (δ-kills-Y passage)

The `varprojlim` source of the assembled terminal deg-`0` snake connecting map is
`Θ⁻¹(G, A'')`.  We identify it with the flexibility limit of the universal-norm
family `\UN_·(A'')` at the **valid negative degree** `i = -1`.  This is the
exact source leg already used by the existing `TateLESBoundaryZero.tateδZero`
(the `flexibility …` isomorphism at `-1`), reused here verbatim.

**Why `flexibilityLimit (-1)` is the δ-kills-Y quotient source object.**  The
blueprint (proof of `cf:tate-les-lc`(i), blueprint.tex ~7455–7466) writes the
snake source as `X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)` (= the honest
carrier `unSnakeSource A'' U`) and observes that the connecting map `δ` **kills**
the augmentation submodule `Y(A'',U) = I_{G/U}\UN_U(A'') ⊆ X(A'',U)`, so it
passes to the quotient

    `X(A'',U) / Y(A'',U) = Θ⁻¹(G/U, \UN_U(A''))`.

Taking `varprojlim_U` of these quotients is *exactly*
`(univNormFamily A'').flexibilityLimit (-1) _` (per-level object
`Θ⁻¹(G/U, \UN_U(A''))`, built by the flexible-family machinery), whose limit is
`Θ⁻¹(G, A'')` by the flexibility lemma (`cf:flexibility`) at `-1`.  Thus the
δ-kills-Y quotient passage is *precisely* what the flexible-family construction
of `flexibilityLimit` internalises; we reuse it rather than duplicating a
Y-quotient of the honest `kernel`-carrier diagram `unSnakeSourceDiagram`
(reuse-before-redefining).  This fixes the codomain of the source iso as the
faithful quotient source object `(univNormFamily A'').flexibilityLimit (-1) _`,
which the sibling limit-map child `…-4-3-1-2-2` must take as the domain of
`unSnakeδLimit` (the *factored* connecting map `δ̄_U : Θ⁻¹(G/U,\UN_U(A'')) → …`,
not the unfactored `δ_U` on `X(A'',U)`; see the coordination note on that task). -/

/-- **Source identification of the terminal deg-`0` snake at `i = -1`.**  The
negative-range flexibility isomorphism

    `Θ⁻¹(G, A'') ≅ varprojlim_U Θ⁻¹(G/U, \UN_U(A''))
                 = (univNormFamily A'').flexibilityLimit (-1) _`,

identifying the `varprojlim` source of the assembled terminal snake with the
δ-kills-Y quotient source object.  This is the VALID negative-degree
(`i = -1 ≤ -1`) flexibility iso — the same source leg used by the existing
`TateLESBoundaryZero.tateδZero` — and is sorry-free.  It does **not** touch the
degree-`0` target side (that is `cf:universal-norms-lc`, handled by the
sibling target-reconciliation child `…-4-3-1-2-4`; NO degree-`0` flexibility
limit is introduced here). -/
-- blueprint.tex cf:tate-les-lc(i) (source segment: δ-kills-Y quotient, ~7455–7466)
-- blueprint.tex cf:flexibility (flexibility lemma at i = -1, source identification)
-- `@[implicit_reducible]`: a transparent wrapper — the flexibility iso
-- `flexibility hA'' (univNormFamily A'') …` at `-1`
-- (an iso relabel).
@[implicit_reducible]
noncomputable def tateδZeroSnakeSourceIso [TotallyDisconnectedSpace G]
    (A'' : Rep k G) (hA'' : IsLevelCompact A'') :
    tateProfinite A'' (-1)
      ≅ (univNormFamily A'').flexibilityLimit (-1) (le_refl (-1)) :=
  flexibility hA'' (univNormFamily A'') (fun V => layerUniversalNorms_isClosed hA'' V)
    (show (-1 : ℤ) ≤ -1 from le_refl _)

/-! ## Target reconciliation with `tateProfinite A' 0`

We now identify the snake-target limit `unSnakeTargetLimit …`
(= `varprojlim_U ((A')^G/N_{G/U}A'(U))`) with the degree-`0` profinite Tate group
`tateProfinite A' 0` (= `Θ⁰(G,A')`).  The correct degree-`0` identification is the
**sorry-free** `tateProfiniteZeroIsoQuot A' hA'` (`cf:universal-norms-lc`(i)),
which presents `tateProfinite A' 0` as `A'^G / (N_G A' ∩ A'^G)`.  We deliberately
do **not** use any degree-`0` flexibility-limit step (`flexibilityZero.inv`): that
route is FALSE (see the parent notes).

The two presentations `varprojlim_U ((A')^G/N_{G/U}A'(U))` and
`A'^G/(N_G A' ∩ A'^G)` are both cokernel-in-the-limit presentations of
`Θ⁰(G,A')`: `N_G A' = varprojlim_U N_{G/U}(\UN_U(A'))`, and `\UN_U(A') ⊆ A'(U)`,
so the two limits agree (blueprint.tex ~7455–7470).  They are not definitionally
equal — the layers `A'(U) = ker(N_U(j))` used by the snake target are strictly
larger than the `\UN`-layers `\UN_U(A')` used by `universalNorms`/the deflation
diagram, and only their limits coincide.  The reconciling iso is therefore stated
as its own lemma with its proof deferred to a grand-child. -/

variable [TotallyDisconnectedSpace G]

/-- **Reconciling iso between the two `Θ⁰(G,A')` presentations.**
`unSnakeTargetLimit … = varprojlim_U ((A')^G/N_{G/U}A'(U))` and
`A'^G / (N_G A' ∩ A'^G) = invariants A'.ρ ⧸ (universalNorms A').comap …` (the
codomain of `tateProfiniteZeroIsoQuot A' hA'`) are both cokernel-in-the-limit
presentations of `Θ⁰(G,A')`.  They are not definitionally equal (the snake target
uses the residual layers `A'(U) = ker(N_U(j))`, strictly larger than the
`\UN`-layers `\UN_U(A')` used by `universalNorms`), but their limits agree because
`N_G A' = varprojlim_U N_{G/U}(\UN_U(A'))` and `\UN_U(A') ⊆ A'(U)`
(blueprint.tex ~7455–7470).  Proof deferred to the grand-child. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc(i)
-- (reconciling the two Θ⁰(G,A') presentations)
-- The `hA' : IsLevelCompact A'` hypothesis was ADDED to the parent's literal
-- signature: it is genuinely required (a blueprint standing hypothesis for the
-- level-compact LES `cf:tate-les-lc`) and is not a strengthening.  Surjectivity
-- of the diagonal `(A')^G → varprojlim_U ((A')^G/N_{G/U}A'(U))` is a Cantor /
-- cofiltered-limit compactness argument exactly like `tateZeroDiag_surjective`
-- (`UniversalNormLimits.lean`), which itself requires `IsLevelCompact`.  Without
-- level compactness the diagonal need not be surjective (cf. `ℤ ↪ ℤ_p`), so the
-- iso is FALSE in general.  The sole caller `tateδZeroSnakeTargetIso` already
-- carries `hA'`, so this is threaded through with no downstream cost.
noncomputable def unSnakeTargetReconcileIso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ≅
      ModuleCat.of k
        ((invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype) :=
  unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono ≪≫
    (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA'
      hA hA'' hi hj).toModuleIso

-- `@[implicit_reducible]`: a transparent wrapper (an `Iso.trans` composite of two known isos).
attribute [implicit_reducible] unSnakeTargetReconcileIso

/-- **Target identification of the terminal deg-`0` snake.**
`unSnakeTargetLimit … = varprojlim_U ((A')^G/N_{G/U}A'(U)) ≅ tateProfinite A' 0`,
as the composite of the reconciling iso `unSnakeTargetReconcileIso` with the
**sorry-free** `(tateProfiniteZeroIsoQuot A' hA').symm` (`cf:universal-norms-lc`(i);
`tateProfinite A' 0 ≅ A'^G / (N_G A' ∩ A'^G)`).  This is the correct degree-`0`
identification: NO degree-`0` flexibility-limit step is used (that route is
FALSE — see parent notes).  The iso codomain is exactly `tateProfinite A' 0`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal segment target = `tateProfinite A' 0`, ~7466)
noncomputable def tateδZeroSnakeTargetIso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono ≅ tateProfinite A' 0 :=
  unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj ≪≫
    (tateProfiniteZeroIsoQuot A' hA').symm

-- `@[implicit_reducible]`: a transparent wrapper (an `Iso.trans` composite of two known isos).
attribute [implicit_reducible] tateδZeroSnakeTargetIso

/-! ## The natural transformation of terminal snake connecting maps and its limit

The per-layer terminal snake connecting maps `unSnakeδ_U` assemble into a natural
transformation of inverse systems, and `varprojlim_U δ_U` is its `limMap`.

### Indexing (surjectivity is only cofinal)

Blueprint `cf:tate-les-lc`(i) hypothesises surjectivity of `N_U(j)` over `\UN`
only on a **cofinal** system of open normal `U` (`UNSurjHyp A A'' j`), *not* at
every layer — and `unSnakeδ_U` genuinely needs `UNNormImageSurjAt A A'' j U` at
its index.  So the natural transformation is carried on the cofinal full
subcategory `(unNormImageSurjProperty A A'' j).FullSubcategory`, exactly as the
sibling boundary cones (`unSurjColumnδCone`, `UNSurjectivityColumnBoundaryCone.lean`)
do, with the per-level surjectivity supplied uniformly by each subcategory
object's own witness `U.2`.  The limit-level connecting map is then transported to
the full-poset limits `unSnakeSourceLimit`/`unSnakeTargetLimit` through the
cofinality isomorphism `Functor.Initial.limitIso` of
`unNormImageSurjProperty_ι_initial` (the same bridge used by `tateδZero`,
`TateLESBoundaryZero.lean`).  This is faithful: the load-bearing cofinal
hypothesis `UNSurjHyp A A'' j` is carried and neither strengthened to
layerwise-everywhere surjectivity nor dropped. -/

/-- **The natural transformation of terminal snake connecting maps.**  On the
cofinal `\UN`-surjectivity full subcategory `(unNormImageSurjProperty A A'' j).ι`,
the component at `U` is the terminal snake connecting map
`δ_U = unSnakeδ_U … U.obj U.2` (the per-level surjectivity being supplied by the
subcategory object's own witness `U.2 : UNNormImageSurjAt A A'' j U.obj`), and the
naturality squares are exactly `unSnakeδ_naturality` (the commuting square of `δ_U`
w.r.t. the norm transitions `N_{U/V}`, `TateLESBoundaryZeroSnakeLayer.lean`). -/
-- blueprint.tex cf:tate-les-lc(i) (natural transformation `δ_U` of the terminal snake systems)
@[implicit_reducible]
noncomputable def unSnakeδNatTrans (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    (unNormImageSurjProperty A A'' j).ι ⋙ unSnakeSourceDiagram A'' ⟶
      (unNormImageSurjProperty A A'' j).ι ⋙
        unSnakeTargetDiagram A' A A'' i j hij hexact hmono where
  app U := unSnakeδ_U A' A A'' i j hij hexact hmono U.obj U.2
  naturality X Y f := by
    have h : X.obj ≤ Y.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
    exact (unSnakeδ_naturality A' A A'' i j hij hexact hmono h X.2 Y.2).symm

/-- **`varprojlim_U δ_U`**: the cofiltered limit of the terminal snake connecting
maps, as a map `unSnakeSourceLimit A'' ⟶ unSnakeTargetLimit …`
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7455–7470).  Assembled as the
`limMap` of `unSnakeδNatTrans` between the cofinal subcategory limits, conjugated
by the cofinality isomorphisms `Functor.Initial.limitIso` (from
`unNormImageSurjProperty_ι_initial`, supplied by `UNSurjHyp A A'' j`) that identify
those subcategory limits with the full-poset limits `unSnakeSourceLimit` /
`unSnakeTargetLimit`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U δ_U` of the terminal snake connecting maps)
noncomputable def unSnakeδLimit (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j) :
    unSnakeSourceLimit A'' ⟶ unSnakeTargetLimit A' A A'' i j hij hexact hmono :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      (unSnakeSourceDiagram A'')).inv
    ≫ limMap (unSnakeδNatTrans A' A A'' i j hij hexact hmono)
    ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom

omit [TotallyDisconnectedSpace G] in
/-- **Projection of `varprojlim_U δ_U` at a surjectivity level** (morphism form).
At a level `U` carrying the `\UN`-surjectivity witness `hsurjU`, post-composing the
limit connecting map `unSnakeδLimit` with the target projection `limit.π … U`
equals the source projection `limit.π … U` followed by the per-level connecting map
`unSnakeδ_U … U hsurjU`.  This is the cofinality / limit-projection bookkeeping
conjugating `limMap unSnakeδNatTrans` back to the full-poset limits: unfold
`unSnakeδLimit`, then apply the `.hom`/`.inv` cone-leg laws of
`Functor.Initial.limitIso` (= `limit.pre_π`, at the subcategory object `⟨U, hsurjU⟩`
whose inclusion image is `U`) together with `limMap_π`; the natural transformation's
component at `⟨U, hsurjU⟩` is definitionally `unSnakeδ_U … U hsurjU`. -/
-- blueprint.tex cf:tate-les-lc(i) (projection of `varprojlim_U δ_U` at a surjectivity level)
theorem unSnakeδLimit_comp_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hsurj : UNSurjHyp A A'' j) (U : OpenNormalSubgroup G)
    (hsurjU : UNNormImageSurjAt A A'' j U) :
    unSnakeδLimit A' A A'' i j hij hexact hmono hsurj
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
      = limit.π (unSnakeSourceDiagram A'') U
        ≫ unSnakeδ_U A' A A'' i j hij hexact hmono U hsurjU := by
  have := unNormImageSurjProperty_ι_initial A A'' j hsurj
  -- the surjectivity level as an object of the cofinal `\UN`-surjectivity subcategory
  let V : (unNormImageSurjProperty A A'' j).FullSubcategory := ⟨U, hsurjU⟩
  -- `.hom` cone-leg law of the target-side cofinality iso at `U = ι.obj V`
  have hhom :
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V := by
    simp only [Functor.Initial.limitIso, Iso.symm_hom, asIso_inv]
    rw [IsIso.inv_comp_eq]
    exact (limit.pre_π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
      (unNormImageSurjProperty A A'' j).ι V).symm
  rw [unSnakeδLimit, Category.assoc, Category.assoc, hhom]
  rw [limMap_π (unSnakeδNatTrans A' A A'' i j hij hexact hmono) V, ← Category.assoc,
    Functor.Initial.limitIso_inv, limit.pre_π]
  rfl

/-! ## The FACTORED terminal snake connecting map (δ-kills-Y descent)

The unfactored connecting map `unSnakeδ_U … U hsurj` has honest source
`unSnakeSource A'' U = X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)`.  The
blueprint (proof of `cf:tate-les-lc`(i), blueprint.tex ~7455–7470) observes that
`δ_U` **kills** the augmentation submodule `Y(A'',U) = I_{G/U}\UN_U(A'')`, so it
descends to a *factored* map

    `δ̄_U : X(A'',U)/Y(A'',U) = Θ⁻¹(G/U, \UN_U(A'')) ⟶ (A')^G/N_{G/U}A'(U)`,

where `Θ⁻¹(G/U, \UN_U(A'')) = (tateCohomologyFunctor (-1)).obj
((univNormFamily A'').residualRep U)` is exactly the object at `U` of
`(univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))`.

This is the map whose limit `varprojlim_U δ̄_U` has domain
`(univNormFamily A'').flexibilityLimit (-1) (le_refl (-1)) = varprojlim_U
Θ⁻¹(G/U, \UN_U(A''))`, matching the source object fixed by the source-identification
child `…-4-3-1-2-3` (`tateδZeroSnakeSourceIso`).  The composite `…-4-3-1-2-5`
(`tateδZeroSnake`) consumes `unSnakeδFactoredLimit`, NOT the unfactored
`unSnakeδLimit` (whose domain is `varprojlim_U X(A'',U)`, from which there is only
a *surjection* to the flexibility limit, never a map the other way).

### Structure and status

The per-level factored map `unSnakeδFactored_U` (the genuine δ-kills-Y descent)
and its naturality `unSnakeδFactored_naturality` are the substantive content; they
are stated here faithfully and their construction/proof is deferred to the
follow-up children `…-2-6-1` / `…-2-6-2`.  The NatTrans assembly
`unSnakeδFactoredNatTrans` and the limit-level conjugation `unSnakeδFactoredLimit`
are assembled here in full (no `sorry`), reusing the cofinality machinery
`unNormImageSurjProperty_ι_initial` exactly as the unfactored
`unSnakeδNatTrans` / `unSnakeδLimit`. -/

/-- **The per-level FACTORED terminal snake connecting map** `δ̄_U`.
The unfactored `δ_U = unSnakeδ_U … U hsurj` kills the augmentation submodule
`Y(A'',U) = I_{G/U}\UN_U(A'')` of `X(A'',U) = ker(N_{G/U})`, hence descends to the
factored map

    `δ̄_U : Θ⁻¹(G/U, \UN_U(A'')) ⟶ (A')^G/N_{G/U}A'(U)`,

where the source `Θ⁻¹(G/U, \UN_U(A'')) = (tateCohomologyFunctor (-1)).obj
((univNormFamily A'').residualRep U)` is the `U`-object of the flexibility diagram.
The δ-kills-Y factorization is genuine substantive content (either descend
`unSnakeδ_U` through the honest quotient `X(A'',U) ↠ X/Y`, or read `δ̄_U` off the
snake-input homology directly). -/
-- blueprint.tex cf:tate-les-lc(i) (δ kills Y = I_{G/U}\UN_U(A''); factored δ̄_U, ~7455–7466)
@[implicit_reducible]
noncomputable def unSnakeδFactored_U (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (tateCohomologyFunctor (-1)).obj ((univNormFamily A'').residualRep U) ⟶
      unSnakeTarget A' A A'' i j hij hexact hmono U :=
  -- Descend `unSnakeδ_U` (source `X(A'',U) = unSnakeSource A'' U`) through the honest
  -- cokernel epi `q_U : X ↠ X/Y` of the augmentation inclusion `Y ↪ X`
  -- (`unSnakePresIso`, prerequisite `…-2-6-1-1`), using the δ-kills-Y vanishing
  -- `unSnakeδ_U_comp_unSnakeAug_subtype` (prerequisite `…-2-6-1-2`); precompose with
  -- the presentation iso `Θ⁻¹(G/U,\UN_U(A'')) ≅ cokernel (Y ↪ X)`.
  (unSnakePresIso A'' U).hom ≫
    cokernel.desc (ModuleCat.ofHom (unSnakeAug A'' U).subtype)
      (unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj)
      (unSnakeδ_U_comp_unSnakeAug_subtype A' A A'' i j hij hexact hmono U hsurj)

/-- **The honest source quotient epi** `q_U : X(A'',U) ↠ Θ⁻¹(G/U, \UN_U(A''))`, i.e.
the cokernel projection of the augmentation inclusion `Y ↪ X` post-composed with the
inverse of the cokernel presentation iso `unSnakePresIso`.  It is the honest
quotient map through which `unSnakeδ_U` factors: `q_U ≫ δ̄_U = unSnakeδ_U`
(`unSnakeδFactored_q_comp`). -/
@[implicit_reducible]
noncomputable def unSnakeQ (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    unSnakeSource A'' U ⟶
      (tateCohomologyFunctor (-1)).obj ((univNormFamily A'').residualRep U) :=
  cokernel.π (ModuleCat.ofHom (unSnakeAug A'' U).subtype) ≫ (unSnakePresIso A'' U).inv

instance unSnakeQ_epi (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    Epi (unSnakeQ A'' U) := by
  unfold unSnakeQ; infer_instance

omit [TotallyDisconnectedSpace G] in
/-- **Presentation-iso collapse of the honest source quotient epi.**
`unSnakeQ A'' U` collapses to the concrete composite
`unSnakeSourceIsoKer.hom ≫ ofHom kerUnLayerNormToTate ≫
tateCohomologyNegOneIsoKerNorm.inv`.  This is pure presentation-iso algebra (no
deflation content); it de-risks the `q`-transition-compatibility obligation by
exposing the honest `ker N / I·M` presentation of the degree-`(-1)` Tate group
underlying `q_U`.  The content lives in
`cokernelπ_comp_unSnakePresIso_inv` (Presentation module). -/
-- blueprint.tex cf:tate-les-lc(i) (presentation-iso collapse of `q_U`)
private theorem unSnakeQ_eq (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    unSnakeQ A'' U
      = (unSnakeSourceIsoKer A'' U).hom
          ≫ ModuleCat.ofHom (kerUnLayerNormToTate A'' U)
          ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm
                ((univNormFamily A'').residualRep U)).inv :=
  cokernelπ_comp_unSnakePresIso_inv A'' U

omit [TotallyDisconnectedSpace G] in
/-- **Factorization of `unSnakeδ_U` through the honest quotient epi.**
`q_U ≫ δ̄_U = unSnakeδ_U`: the factored connecting map `δ̄_U` composed with the
quotient epi `q_U` recovers the unfactored connecting map `unSnakeδ_U`.  Immediate
from `cokernel.π_desc` and the presentation-iso cancellation, since
`δ̄_U = presIso.hom ≫ cokernel.desc … (unSnakeδ_U)`. -/
theorem unSnakeδFactored_q_comp (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeQ A'' U ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurj
      = unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj := by
  simp only [unSnakeQ, unSnakeδFactored_U, Category.assoc, Iso.inv_hom_id_assoc,
    cokernel.π_desc]

/-- **Kernel-bridge naturality for the degree-`(-1)` functorial Tate map.**  Conjugated
through the kernel-of-norm presentation `tateCohomologyNegOneIsoKerNorm` and postcomposed
with the norm-kernel inclusion, the degree-`(-1)` functorial Tate map `Θ⁻¹(φ)` of any
`H`-representation morphism `φ : B ⟶ C` (`H` finite) is the coinvariants map
`B_* → C_*` (`coinvariantsFunctor.map φ`) induced by `φ`, restricted to the norm kernels.
This is the descent of `tateNegOneToH0` / `H0Iso` naturality
(`groupHomology.map_id_comp_H0Iso_hom`), i.e. the concrete form of
`kernelBridgeNegOne_naturality` in the honest `ker N` presentation. -/
-- blueprint.tex cf:tate-les-lc(i) (deg-(-1) kernel-bridge naturality)
private lemma tateNegOneIsoKerNorm_map_subtype {H : Type u} [Group H] [Finite H]
    {B C : Rep k H} (φ : B ⟶ C) :
    (TateCohomology.tateCohomologyNegOneIsoKerNorm B).inv
        ≫ (tateCohomologyFunctor (-1)).map φ
        ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm C).hom
        ≫ ModuleCat.ofHom (LinearMap.ker
            (TateCohomology.normCoinvariantsToInvariants C).hom).subtype
      = ModuleCat.ofHom (LinearMap.ker
            (TateCohomology.normCoinvariantsToInvariants B).hom).subtype
        ≫ (Rep.coinvariantsFunctor k H).map φ := by
  have keyB := TateCohomology.tateCohomologyNegOneIsoKerNorm_hom_subtype C
  have keyA := TateCohomology.tateCohomologyNegOneIsoKerNorm_hom_subtype B
  rw [keyB, reassoc_of% (TateCohomology.tateNegOneToH0_naturality φ),
    groupHomology.map_id_comp_H0Iso_hom φ,
    ← reassoc_of% keyA, Iso.inv_hom_id_assoc]

omit [TotallyDisconnectedSpace G] in
/-- **The honest-kernel `j`-map underlies `N_U(j)`.**  Under the objectwise kernel isos
`unSnakeSourceIsoKer`, the honest-kernel `j`-map `unSnakeSourceGMap` acts as the
layer coefficient map `N_U(j) = unNormImageMap A A'' j U` on the underlying
universal-norm elements.  Element form of `unSnakeSourceFromL₀_conj_subtype`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)|_{ker N_{G/U}}` underlying map)
lemma unSnakeSourceGMap_isoKer_coe (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) (x : unSnakeSource A U) :
    (((unSnakeSourceIsoKer A'' U).hom.hom
        ((unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj).hom x))
        : layerUniversalNorms A'' U)
      = unNormImageMap A A'' j U
          ((unSnakeSourceIsoKer A U).hom.hom x : layerUniversalNorms A U) := by
  have hgmap : unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj
        ≫ (unSnakeSourceIsoKer A'' U).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype
      = (ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A U))).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A U)).subtype
        ≫ ModuleCat.ofHom (unNormImageMap A A'' j U) := by
    have hconj := unSnakeSourceFromL₀_conj_subtype A' A A'' i j hij hexact hmono U hsurj
    rw [Iso.trans_inv] at hconj
    rw [← hconj, unSnakeSourceGMap]
    simp only [Category.assoc]
    rw [← Category.assoc (ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A U))).hom,
      Iso.hom_inv_id, Category.id_comp]
  have hx := congrArg (fun m => m.hom x) hgmap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at hx
  exact hx

omit [TotallyDisconnectedSpace G] in
/-- **`q`-naturality of the degree-`(-1)` layer `j`-map** (terminal snake).  The
honest source quotient epi `q_U : ker N_{G/U} ↠ Θ⁻¹(G/U, \UN_U(·))` intertwines the
honest-kernel `j`-map `unSnakeSourceGMap` (`N_U(j)` restricted to `ker N_{G/U}`) with
the functorial degree-`(-1)` Tate map `Θ⁻¹(g)` of the column `g = (unSurjColumn …).g`:

    `q_A ≫ Θ⁻¹(g) = unSnakeSourceGMap ≫ q_{A''}`.

This is the `\UN`-layer analogue of
`ContinuousCohomology.kernelBridgeNegOne_naturality`: the degree-`(-1)` Tate
functorial map is the descent, through the `Θ⁻¹ = ker N / I·M` quotient presentation, of
the restricted norm-kernel map `N_U(j)|_{ker N_{G/U}}`.  Proved via
`tateNegOneIsoKerNorm_map_subtype` (kernel-bridge naturality in the honest `ker N`
presentation) and `unSnakeSourceGMap_isoKer_coe` (`N_U(j)|_{ker N}` underlying map). -/
-- blueprint.tex cf:tate-les-lc(i) (q-naturality of the layer j-map, deg -1)
-- Proof length (~45 lines). Necessary: the two presentations `unSnakeQ_eq` are conjugated
-- through the injective `Θ⁻¹ ≅ ker N` iso and compared on coinvariant representatives; the
-- kernel-bridge naturality is already extracted (`tateNegOneIsoKerNorm_map_subtype`) and the
-- last step uses the value lemmas `kerUnLayerNormToTate_apply_coe` /
-- `unNormImageRepHom_hom_apply`; injectivity / cancellation of the `Θ⁻¹ ≅ ker N` iso are
-- one-liners (`ModuleCat.mono_iff_injective`, `ModuleCat.hom_inv_apply`). The rest is the
-- representative bookkeeping, which no other consumer shares. Not circular.
theorem unSnakeQ_comp_gmap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeQ A U
        ≫ (tateCohomologyFunctor (-1)).map (unSurjColumn A A'' j U).g
      = unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj ≫ unSnakeQ A'' U := by
  -- Presentation `q_U = isoKer.hom ≫ [·]_{G/U} ≫ Θ⁻¹≅kerN⁻¹`; cancel the shared
  -- `Θ⁻¹ ≅ ker N` iso at `A''` (injective), then compute on coinvariant representatives.
  -- View the column `j`-map `(unSurjColumn …).g` at its (definitionally equal) residual
  -- carriers `X₂ = residualRep A`, `X₃ = residualRep A''`, so that its Tate map lines up
  -- with the presentation `unSnakeQ_eq`.
  change unSnakeQ A U ≫ (tateCohomologyFunctor (-1)).map
        (X := (univNormFamily A).residualRep U) (Y := (univNormFamily A'').residualRep U)
        (unSurjColumn A A'' j U).g
      = unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj ≫ unSnakeQ A'' U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hinj : Function.Injective (TateCohomology.tateCohomologyNegOneIsoKerNorm
      ((univNormFamily A'').residualRep U)).hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  -- The degree-`(-1)` kernel-bridge naturality, transported to the residual isos
  -- (`residualRep = unLayerRep` definitionally).
  have hC2 := tateNegOneIsoKerNorm_map_subtype
    (B := (univNormFamily A).residualRep U) (C := (univNormFamily A'').residualRep U)
    (unSurjColumn A A'' j U).g
  apply hinj
  rw [unSnakeQ_eq A U, unSnakeQ_eq A'' U]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [ModuleCat.hom_inv_apply]
  apply Subtype.ext
  -- rewrite the LHS via `hC2` at the representative `w = [isoKer.hom x]`.
  have hRw := congrArg (fun m => m.hom
      (kerUnLayerNormToTate A U ((unSnakeSourceIsoKer A U).hom.hom x))) hC2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at hRw
  rw [hRw, kerUnLayerNormToTate_apply_coe, kerUnLayerNormToTate_apply_coe]
  -- remaining coinvariants identity: `[N_U(j) · isoKer x] = [isoKer(gmap x)]`
  simp only [Rep.coinvariantsFunctor_map_hom, unSurjColumn_g]
  rw [Representation.Coinvariants.map_mk, unNormImageRepHom_hom_apply]
  exact congrArg (Representation.Coinvariants.mk ((univNormFamily A'').residualRep U).ρ)
    (unSnakeSourceGMap_isoKer_coe A' A A'' i j hij hexact hmono U hsurj x).symm

omit [TotallyDisconnectedSpace G] in
/-- The kernel iso `unSnakeSourceIsoKer` followed by the `ker N` inclusion is the kernel
inclusion of the snake source. -/
private lemma unSnakeSourceIsoKer_hom_subtype (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    (unSnakeSourceIsoKer A'' U).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype
      = kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U)) := by
  rw [unSnakeSourceIsoKer]
  exact ModuleCat.kernelIsoKer_hom_ker_subtype _

omit [TotallyDisconnectedSpace G] in
/-- Through the kernel isos `unSnakeSourceIsoKer`, the honest source transition
`unSnakeSourceTransition A'' h` acts as `N_{U/V} = unLayerTransition A'' h` on the
underlying `ker N` elements (morphism form). -/
private lemma unSnakeSourceTransition_isoKer_subtype (A'' : Rep k G)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unSnakeSourceTransition A'' h
        ≫ (unSnakeSourceIsoKer A'' U).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype
      = (unSnakeSourceIsoKer A'' V).hom
          ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' V)).subtype
          ≫ ModuleCat.ofHom (unLayerTransition A'' h) := by
  rw [unSnakeSourceIsoKer_hom_subtype, ← Category.assoc, unSnakeSourceIsoKer_hom_subtype,
    unSnakeSourceTransition]
  exact kernel.lift_ι _ _ _

omit [TotallyDisconnectedSpace G] in
/-- **Compatibility of the honest source quotient epi `q_U` with the transitions.**
The honest quotient epi `q_U` descends the honest source transition
`unSnakeSourceTransition A'' h` (the `kernel.map` norm transition on `X(A'',·)`) to the
modified-deflation transition `(univNormFamily A'').transition h (-1)` on the residual
degree-(-1) Tate groups: for `V ≤ U`,

    `unSnakeSourceTransition A'' h ≫ q_U = q_V ≫ def_{U/V}`.

This is the source-system half of `unSnakeδFactored_naturality`: it says the
modified-deflation transition IS the descent of the honest kernel-of-norm transition
through the `Θ⁻¹ = X/Y` quotient presentation. -/
-- blueprint.tex cf:tate-les-lc(i) (q compatible with N_{U/V} vs modified-deflation transition)
-- Proof length (~70 lines). The level-wise kernel-iso bookkeeping was duplicated with
-- `unSnakeSourceTransition_isoKer_coe` and is now extracted
-- (`unSnakeSourceIsoKer_hom_subtype`, `unSnakeSourceTransition_isoKer_subtype`); the iso
-- injectivity / cancellation are one-liners (`ModuleCat.mono_iff_injective`,
-- `ModuleCat.hom_inv_apply`). The rest is necessary: identify the modified-deflation transition
-- with the coinvariant norm-kernel leg (`restrictedDeflationTateNegOne_kernelNormMap`), then
-- compare on representatives through the value lemmas `restrictedCoeffNormKerNorm_subtype`,
-- `kerUnLayerNormToTate_apply_coe`, `restrictedNormTransitionCoinv_mk`. Not circular; the
-- strategy follows `unSnakeQ_comp_gmap`.
theorem unSnakeSourceTransition_comp_unSnakeQ (A'' : Rep k G)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unSnakeSourceTransition A'' h ≫ unSnakeQ A'' U
      = unSnakeQ A'' V ≫ (univNormFamily A'').transition h (-1) (le_refl (-1)) := by
  -- Abbreviate the coinvariant norm-kernel leg (`N_{U/V}` on `ker N` of coinvariants).
  set rCNKN := restrictedCoeffNormKerNorm h ((univNormFamily A'').sub V)
      ((univNormFamily A'').sub U) ((univNormFamily A'').sub_le_comap V)
      ((univNormFamily A'').sub_le_comap U) ((univNormFamily A'').transition_le h) with hrCNKN
  -- C2: conjugated by the kerNorm presentation, the modified-deflation transition is
  -- the honest coinvariant norm-kernel leg `rCNKN`.
  have hC2 : (TateCohomology.tateCohomologyNegOneIsoKerNorm
          ((univNormFamily A'').residualRep V)).inv
        ≫ (univNormFamily A'').transition h (-1) (le_refl (-1))
        ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm
            ((univNormFamily A'').residualRep U)).hom
      = ModuleCat.ofHom rCNKN := by
    rw [FlexibleFamily.transition, restrictedDeflationTransition_negOne, hrCNKN]
    exact restrictedDeflationTateNegOne_kernelNormMap h ((univNormFamily A'').sub V)
      ((univNormFamily A'').sub U) ((univNormFamily A'').sub_le_comap V)
      ((univNormFamily A'').sub_le_comap U) ((univNormFamily A'').transition_le h)
  -- Underlying-value compatibility of `unSnakeSourceTransition` with the kernel iso:
  -- through `unSnakeSourceIsoKer` it acts as `N_{U/V} = unLayerTransition A'' h`.
  have hmor := unSnakeSourceTransition_isoKer_subtype A'' h
  -- The two composites agree; check on `x`, then cancel the shared `Θ⁻¹ ≅ ker N` iso
  -- (`tateCohomologyNegOneIsoKerNorm (residualRep U)`) at the element level.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- injectivity of the `Θ⁻¹ ≅ ker N` iso at `U`.
  have hinj : Function.Injective (TateCohomology.tateCohomologyNegOneIsoKerNorm
      ((univNormFamily A'').residualRep U)).hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  -- expand both sides through `unSnakeQ_eq`.
  rw [unSnakeQ_eq A'' U, unSnakeQ_eq A'' V]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  -- cancel `tU.hom ∘ tU.inv` on the LHS.
  rw [ModuleCat.hom_inv_apply]
  -- rewrite the RHS via `hC2` applied to the representative `w`.
  have hRw := congrArg (fun m => m.hom
      (kerUnLayerNormToTate A'' V ((unSnakeSourceIsoKer A'' V).hom.hom x))) hC2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hRw
  rw [hRw]
  -- remaining: `kerUnLayerNormToTate A'' U (N_{U/V} x) = rCNKN (kerUnLayerNormToTate A'' V x)`.
  have hval := congrArg (fun m : unSnakeSource A'' V
      ⟶ ModuleCat.of k ↥(layerUniversalNorms A'' U) => m.hom x) hmor
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at hval
  apply Subtype.ext
  -- LHS coinvariants class equals the norm-transition of the RHS class.
  have hcoinv : (kerUnLayerNormToTate A'' U
        ((unSnakeSourceIsoKer A'' U).hom.hom ((unSnakeSourceTransition A'' h).hom x))).1
      = Representation.Coinvariants.mk ((univNormFamily A'').residualRep U).ρ
          (restrictedNormTransition h ((univNormFamily A'').sub V) ((univNormFamily A'').sub U)
            ((univNormFamily A'').sub_le_comap V) ((univNormFamily A'').sub_le_comap U)
            ((univNormFamily A'').transition_le h)
            (((unSnakeSourceIsoKer A'' V).hom.hom x).1
              : ((univNormFamily A'').residualRep V))) := by
    rw [kerUnLayerNormToTate_apply_coe]
    refine congrArg (Representation.Coinvariants.mk ((univNormFamily A'').residualRep U).ρ) ?_
    apply Subtype.ext
    rw [restrictedNormTransition_coe, hval, unLayerTransition_coe]
  rw [hcoinv]
  -- the RHS is `restrictedNormTransitionCoinv` of the coinvariant class of `x`.
  have hsub := congrArg (fun m => m.hom
      (kerUnLayerNormToTate A'' V ((unSnakeSourceIsoKer A'' V).hom.hom x)))
    (restrictedCoeffNormKerNorm_subtype h ((univNormFamily A'').sub V)
      ((univNormFamily A'').sub U) ((univNormFamily A'').sub_le_comap V)
      ((univNormFamily A'').sub_le_comap U) ((univNormFamily A'').transition_le h))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply, ← hrCNKN] at hsub
  rw [hsub, kerUnLayerNormToTate_apply_coe]
  exact (restrictedNormTransitionCoinv_mk h _ _ _ _ _ _).symm

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the factored connecting map** `δ̄_U` w.r.t. the modified-deflation
transition `(univNormFamily A'').transition` (source) and the target norm transition
`unSnakeTargetTransition` (target).  This is the descended form of
`unSnakeδ_naturality`: for `V ≤ U`,

    `δ̄_V ≫ N_{U/V}^{tgt} = def_{U/V} ≫ δ̄_U`.

It is exactly the naturality square that makes the `δ̄_U` a morphism of the two
restricted inverse systems (source `ι ⋙ flexibilityDiagram (-1)`, target
`ι ⋙ unSnakeTargetDiagram`). -/
-- blueprint.tex cf:tate-les-lc(i) (naturality of the factored δ̄_U w.r.t. N_{U/V})
theorem unSnakeδFactored_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hsurjV : UNNormImageSurjAt A A'' j V) (hsurjU : UNNormImageSurjAt A A'' j U) :
    unSnakeδFactored_U A' A A'' i j hij hexact hmono V hsurjV
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono h
      = (univNormFamily A'').transition h (-1) (le_refl (-1))
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurjU := by
  -- Route (a): cancel the source quotient epi `q_V` and reduce to the unfactored
  -- naturality square `unSnakeδ_naturality`, using the compatibility of `q` with the
  -- transitions (`unSnakeSourceTransition_comp_unSnakeQ`) and the factorization
  -- `q_W ≫ δ̄_W = unSnakeδ_W` (`unSnakeδFactored_q_comp`).
  refine (cancel_epi (unSnakeQ A'' V)).1 ?_
  simp only [← Category.assoc]
  rw [unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono V hsurjV,
    ← unSnakeSourceTransition_comp_unSnakeQ A'' h]
  rw [Category.assoc, unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hsurjU]
  exact unSnakeδ_naturality A' A A'' i j hij hexact hmono h hsurjV hsurjU

/-- **The natural transformation of FACTORED terminal snake connecting maps.**
On the cofinal `\UN`-surjectivity full subcategory `(unNormImageSurjProperty A A'' j).ι`,
the component at `U` is the factored connecting map
`δ̄_U = unSnakeδFactored_U … U.obj U.2`, from the flexibility-diagram source
`ι ⋙ (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))` to the target
`ι ⋙ unSnakeTargetDiagram …`, with naturality the descended square
`unSnakeδFactored_naturality`. -/
-- blueprint.tex cf:tate-les-lc(i) (natural transformation of the FACTORED δ̄_U)
-- `@[implicit_reducible]`: a transparent wrapper — a `NatTrans` record whose `app U` is the named
-- `unSnakeδFactored_U …` (naturality is a proof); same as the tagged `unNormQuotCoeffNatTrans`.
@[implicit_reducible]
noncomputable def unSnakeδFactoredNatTrans (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    (unNormImageSurjProperty A A'' j).ι ⋙
        (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)) ⟶
      (unNormImageSurjProperty A A'' j).ι ⋙
        unSnakeTargetDiagram A' A A'' i j hij hexact hmono where
  app U := unSnakeδFactored_U A' A A'' i j hij hexact hmono U.obj U.2
  naturality X Y f := by
    have h : X.obj ≤ Y.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
    exact (unSnakeδFactored_naturality A' A A'' i j hij hexact hmono h X.2 Y.2).symm

/-- **`varprojlim_U δ̄_U` — the FACTORED terminal-snake connecting map at the limit
level** (blueprint `cf:tate-les-lc`(i), blueprint.tex ~7455–7470).  Its domain is
the δ-kills-Y quotient source object
`(univNormFamily A'').flexibilityLimit (-1) (le_refl (-1)) = varprojlim_U
Θ⁻¹(G/U, \UN_U(A''))` (fixed by `tateδZeroSnakeSourceIso`), so the composite
`…-4-3-1-2-5` (`tateδZeroSnake`) type-checks.  Assembled as the `limMap` of
`unSnakeδFactoredNatTrans` between the cofinal subcategory limits, conjugated by the
cofinality isomorphisms `Functor.Initial.limitIso` (from
`unNormImageSurjProperty_ι_initial`, supplied by `UNSurjHyp A A'' j`) that identify
those subcategory limits with the full-poset limits
`(univNormFamily A'').flexibilityLimit (-1) …` (source) and `unSnakeTargetLimit …`
(target). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U δ̄_U`, FACTORED connecting map at the limit)
-- `@[implicit_reducible]`: a transparent wrapper — the composite
-- `limitIso.inv ≫ limMap unSnakeδFactoredNatTrans ≫
-- limitIso.hom` of named maps.
@[implicit_reducible]
noncomputable def unSnakeδFactoredLimit (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j) :
    (univNormFamily A'').flexibilityLimit (-1) (le_refl (-1)) ⟶
      unSnakeTargetLimit A' A A'' i j hij hexact hmono :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
    ≫ limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)
    ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom

/-! ## The final assembled terminal deg-`0` connecting map `tateδZeroSnake`

The terminal deg-`0` connecting map of the level-compact Tate LES
(blueprint `cf:tate-les-lc`(i), terminal segment at `Θ⁰`) is the composite of the
three pieces assembled above:

  * `tateδZeroSnakeSourceIso A'' hA''` identifies the source
    `tateProfinite A'' (-1)` with the δ-kills-Y quotient limit
    `(univNormFamily A'').flexibilityLimit (-1) (le_refl (-1))`
    (`= varprojlim_U Θ⁻¹(G/U, \UN_U(A''))`);
  * `unSnakeδFactoredLimit …` is the FACTORED limit-level connecting map
    `varprojlim_U δ̄_U`, whose domain is exactly that flexibility limit (this is
    why the unfactored `unSnakeδLimit`, domain `varprojlim_U X(A'',U)`, cannot be
    used: there is only a surjection `varprojlim X ↠ varprojlim (X/Y)`, no inverse);
  * `tateδZeroSnakeTargetIso …` reconciles the snake-target limit with the
    degree-`0` profinite Tate group `tateProfinite A' 0` (sorry-free target side,
    via `tateProfiniteZeroIsoQuot`; NO degree-`0` flexibility-limit step).

The load-bearing data (left-exactness `hij/hexact/hmono`, level-compactness
`hA'/hA/hA''`, continuity `hi/hj`, cofinal `UNSurjHyp`) is carried exactly,
mirroring the naive-boundary `tateδZero` (`TateLESBoundaryZero.lean`); no
hypothesis is strengthened and no degree-`0` flexibility-limit identification of
`tateProfinite A' 0` is reintroduced.  The type is EXACTLY
`tateProfinite A'' (-1) ⟶ tateProfinite A' 0` — load-bearing for the `i = -1`
branch of `tateδLES` and consumed by the rewire child `…-4-3-2`. -/
-- blueprint.tex cf:tate-les-lc(i)
-- (terminal deg-0 connecting map Θ⁻¹(A'') ⟶ Θ⁰(A'), ~7455–7470)
-- `@[implicit_reducible]`: a transparent wrapper — the iso composite
-- `tateδZeroSnakeSourceIso.hom ≫ unSnakeδFactoredLimit ≫
-- tateδZeroSnakeTargetIso.hom` of named maps.
@[implicit_reducible]
noncomputable def tateδZeroSnake (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    tateProfinite A'' (-1) ⟶ tateProfinite A' 0 :=
  (tateδZeroSnakeSourceIso A'' hA'').hom
    ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
    ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom

/-! ## The SOURCE-side honest-kernel `j`-map at the limit level and its composite-zero

This is the SOURCE mirror of the already-landed TARGET composite-zero
`unSnakeδFactoredLimit_comp_unSnakeTargetιLimit_zero`
(`TateLESBoundaryZeroSnakeCoeffCompZero.lean`).  Whereas the target side composes
the connecting map with the target coefficient map (`δ ≫ ι = 0`, exactness at the
`Θ⁰(A')` node), the source side composes the layer `j`-map with the connecting map
(`g ≫ δ = 0`, exactness at the honest source `X(A'',·)` node).

**Type-consistency note (route decision).**  The per-level composite-zero we lift
is `unSnakeSourceGMap_comp_unSnakeδ_U`, which uses the *unfactored* connecting map
`unSnakeδ_U` (honest source `X(A'',U) = ker N_{G/U}`), NOT the factored `δ̄_U`
(whose domain is the δ-kills-`Y` quotient `Θ⁻¹(G/U,\UN_U(A''))`).  Correspondingly
the honest-kernel source `j`-map limit `unSnakeSourceGMapLimit` lands in
`unSnakeSourceLimit A''` and composes to zero with the *unfactored* limit-level
connecting map `unSnakeδLimit` (domain `unSnakeSourceLimit A''`), which is the only
type-consistent statement obtainable from `unSnakeSourceGMap_comp_unSnakeδ_U` by
`limMap`-functoriality.  (Composing instead with the FACTORED `unSnakeδFactoredLimit`,
whose domain is the flexibility limit `varprojlim_U Θ⁻¹(G/U,\UN_U(A''))`, would
require a separately-constructed *factored* source `j`-map on the `univNormFamily`
flexibility diagrams — that is not derivable from the cited unfactored per-level
composite-zero and is a distinct engine piece.) -/

omit [TotallyDisconnectedSpace G] in
/-- **Underlying-value action of the source transition under the kernel iso.**
For `V ≤ U`, the honest source transition `unSnakeSourceTransition B h`
(the `kernel.map` norm transition on `X(B,·)`) acts, through the objectwise kernel
iso `unSnakeSourceIsoKer`, as the `\UN`-layer norm transition `N_{U/V} =
unLayerTransition B h` on the underlying `layerUniversalNorms` values.  This is the
source-transition analogue of `unSnakeSourceGMap_isoKer_coe`; extracted from the
`kernel.map`/`kernelIsoKer` presentation exactly as in the inline square of
`unSnakeSourceTransition_comp_unSnakeQ`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/V}` underlies the honest source transition)
lemma unSnakeSourceTransition_isoKer_coe (B : Rep k G)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (x : unSnakeSource B V) :
    (((unSnakeSourceIsoKer B U).hom.hom ((unSnakeSourceTransition B h).hom x))
        : layerUniversalNorms B U)
      = unLayerTransition B h
          (((unSnakeSourceIsoKer B V).hom.hom x) : layerUniversalNorms B V) := by
  have hmor := unSnakeSourceTransition_isoKer_subtype B h
  have hx := congrArg (fun m => m.hom x) hmor
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at hx
  exact hx

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the honest-kernel source `j`-map** `unSnakeSourceGMap`
(`= N_U(j)` restricted to `ker N_{G/U}`) w.r.t. the honest source transitions
`unSnakeSourceTransition` (`= N_{U/V}` on `X(·,·)`).  For `V ≤ U`,

    `N_{U/V}^{src}(A) ≫ gmap_U = gmap_V ≫ N_{U/V}^{src}(A'')`.

Proved through the objectwise kernel iso `unSnakeSourceIsoKer`: both routes act on
the underlying `layerUniversalNorms` values as `N_U(j)` composed with `N_{U/V}`,
which commute by `unNormImageMap_unLayerTransition`.  This is the source-system
analogue of `unSnakeδ_naturality`; it makes `unSnakeSourceGMap` a morphism of the
two honest-kernel inverse systems `unSnakeSourceDiagram A` / `unSnakeSourceDiagram A''`. -/
-- blueprint.tex cf:tate-les-lc(i) (naturality of `N_U(j)|_{ker N}` w.r.t. `N_{U/V}`)
theorem unSnakeSourceGMap_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hsurjV : UNNormImageSurjAt A A'' j V) (hsurjU : UNNormImageSurjAt A A'' j U) :
    unSnakeSourceTransition A h
        ≫ unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurjU
      = unSnakeSourceGMap A' A A'' i j hij hexact hmono V hsurjV
        ≫ unSnakeSourceTransition A'' h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- The composite `z ↦ ((isoKer A'' U).hom z).1 : layerUniversalNorms A'' U` is injective
  -- (iso followed by the kernel subtype); reduce to equality of underlying values.
  have key : ∀ (a b : unSnakeSource A'' U),
      ((unSnakeSourceIsoKer A'' U).hom.hom a : layerUniversalNorms A'' U)
        = ((unSnakeSourceIsoKer A'' U).hom.hom b : layerUniversalNorms A'' U) → a = b := by
    intro a b hab
    apply (unSnakeSourceIsoKer A'' U).toLinearEquiv.injective
    exact Subtype.ext hab
  apply key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [unSnakeSourceGMap_isoKer_coe A' A A'' i j hij hexact hmono U hsurjU,
    unSnakeSourceTransition_isoKer_coe A h,
    unSnakeSourceTransition_isoKer_coe A'' h,
    unSnakeSourceGMap_isoKer_coe A' A A'' i j hij hexact hmono V hsurjV]
  exact unNormImageMap_unLayerTransition A A'' j h _

/-- **The natural transformation of honest-kernel source `j`-maps.**  On the cofinal
`\UN`-surjectivity full subcategory `(unNormImageSurjProperty A A'' j).ι`, the
component at `U` is `gmap_U = unSnakeSourceGMap … U.obj U.2`, from the honest source
system `ι ⋙ unSnakeSourceDiagram A` to `ι ⋙ unSnakeSourceDiagram A''`, with
naturality `unSnakeSourceGMap_naturality`.  Mirrors `unSnakeδNatTrans`. -/
-- blueprint.tex cf:tate-les-lc(i) (natural transformation of the honest source `j`-maps)
@[implicit_reducible]
noncomputable def unSnakeSourceGMapNatTrans (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    (unNormImageSurjProperty A A'' j).ι ⋙ unSnakeSourceDiagram A ⟶
      (unNormImageSurjProperty A A'' j).ι ⋙ unSnakeSourceDiagram A'' where
  app U := unSnakeSourceGMap A' A A'' i j hij hexact hmono U.obj U.2
  naturality X Y f := by
    have h : X.obj ≤ Y.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
    exact unSnakeSourceGMap_naturality A' A A'' i j hij hexact hmono h X.2 Y.2

/-- **`varprojlim_U N_U(j)|_{ker N}` — the honest-kernel source `j`-map at the limit.**
The map `unSnakeSourceLimit A ⟶ unSnakeSourceLimit A''`, assembled as the `limMap`
of `unSnakeSourceGMapNatTrans` between the cofinal subcategory limits, conjugated by
the cofinality isomorphisms `Functor.Initial.limitIso` (from
`unNormImageSurjProperty_ι_initial`, supplied by `UNSurjHyp A A'' j`) that identify
those subcategory limits with the full-poset limits `unSnakeSourceLimit A` /
`unSnakeSourceLimit A''`.  Mirrors `unSnakeδLimit`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U N_U(j)|_{ker N}`, honest source `j`-map)
noncomputable def unSnakeSourceGMapLimit (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j) :
    unSnakeSourceLimit A ⟶ unSnakeSourceLimit A'' :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      (unSnakeSourceDiagram A)).inv
    ≫ limMap (unSnakeSourceGMapNatTrans A' A A'' i j hij hexact hmono)
    ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeSourceDiagram A'')).hom

omit [TotallyDisconnectedSpace G] in
/-- **The SOURCE-side limit composite-zero `g ≫ δ = 0`** (honest-kernel form).
The honest-kernel source `j`-map limit `unSnakeSourceGMapLimit` composes to zero
with the (unfactored) limit-level connecting map `unSnakeδLimit`.  Obtained from the
per-level composite-zero `unSnakeSourceGMap_comp_unSnakeδ_U` by `limMap`-functoriality
(`limMap_comp_eq_zero'`) and the same cofinality-iso conjugation used in
`unSnakeδLimit`/`unSnakeδFactoredLimit`: the shared `A''`-source cofinality iso
cancels (`Iso.hom_inv_id_assoc`), leaving `limMap gmapNatTrans ≫ limMap δNatTrans =
limMap (gmapNatTrans ≫ δNatTrans) = limMap 0 = 0`.  This is the SOURCE mirror of the
landed TARGET composite-zero `unSnakeδFactoredLimit_comp_unSnakeTargetιLimit_zero`
(honest-kernel node; see the type-consistency note above). -/
-- blueprint.tex cf:tate-les-lc(i) (source `g ≫ δ = 0` at the limit, honest-kernel form)
theorem unSnakeSourceGMapLimit_comp_unSnakeδLimit_zero (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j) :
    unSnakeSourceGMapLimit A' A A'' i j hij hexact hmono h
        ≫ unSnakeδLimit A' A A'' i j hij hexact hmono h = 0 := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have hcomp : unSnakeSourceGMapNatTrans A' A A'' i j hij hexact hmono
        ≫ unSnakeδNatTrans A' A A'' i j hij hexact hmono = 0 := by
    ext U : 2
    simp only [NatTrans.comp_app, zero_app]
    exact unSnakeSourceGMap_comp_unSnakeδ_U A' A A'' i j hij hexact hmono U.obj U.2
  rw [unSnakeSourceGMapLimit, unSnakeδLimit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (limMap (unSnakeSourceGMapNatTrans A' A A'' i j hij hexact hmono))
      (limMap (unSnakeδNatTrans A' A A'' i j hij hexact hmono)),
    ContinuousCohomology.limMap_comp_eq_zero' _ _ hcomp]
  simp

end ClassFieldTheory
