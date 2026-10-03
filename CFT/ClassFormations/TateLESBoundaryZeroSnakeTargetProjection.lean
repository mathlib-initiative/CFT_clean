/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnake

/-!
# F2: reconcile / target-limit-projection compatibility (A'-side) for the degree-0 snake target

Task `class-formations-6-1-5-2-2` (child B of the degree-`0` target
projection-naturality bridge `class-formations-6-1-5-2`, blueprint
`\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`, blueprint.tex ~7455–7470).

This module supplies **F2**: the compatibility between the reconciling iso
`unSnakeTargetReconcileIso.hom` (codomain the A'-side global quotient
`(A')^G / (N_G A' ∩ (A')^G)`, presented as
`invariants A'.ρ ⧸ (universalNorms A').comap …`) and the honest per-layer
target-limit projection

    `projA'_U : unSnakeTargetLimit A' … ⟶ unSnakeTarget A' … U.obj`
              ` = (A')^G / N_{G/U}A'(U) = cokernel (unResidualNorm … U.obj)`

for each cofinal layer `U` in `(unNormImageSurjProperty A A'' j).FullSubcategory`.

The compatibility is stated as

    `unSnakeTargetReconcileIso.hom ≫ q'_U = projA'_U`,                    (F2)

where:

* `projA'_U = unSnakeTargetProj … h U` is the honest projection of the cofiltered
  limit `unSnakeTargetLimit … = limit (unSnakeTargetDiagram …)` onto its `U.obj`
  layer, built from the cofinality bridge `Functor.Initial.limitIso …` composed
  with `limit.π (…ι ⋙ unSnakeTargetDiagram …) U` — the SAME projection used by
  `unSnakeδFactoredLimit` (`TateLESBoundaryZeroSnake.lean`).  By `limit.pre_π`
  this equals the plain full-poset projection `limit.π (unSnakeTargetDiagram …)
  U.obj` (`unSnakeTargetProj_eq_π`).

* `q'_U = unSnakeTargetLayerQuotMap … U.obj` is the natural quotient map
  `(A')^G/(N_G A' ∩ (A')^G) ⟶ cokernel (unResidualNorm … U.obj)` induced by the
  identity on `(A')^G` (via `Submodule.liftQ` of `cokernel.π`), well-defined
  because the universal norms sit inside every residual layer-norm image
  (`universalNorms_comap_le_unResidualNorm_range`, itself a corollary of
  `unSnakeTargetDiagLinear_ker`).  The codomain `unSnakeTarget A' … U.obj =
  cokernel (unResidualNorm … U.obj)` is exactly the target of the shared
  `i`-induced cokernel-row map fixed by `class-formations-6-1-5-1`
  (`unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f`), so no additional
  `ModuleCat.cokernelIsoRangeQuotient` re-identification is needed downstream.

## Mathematical content

`unSnakeTargetReconcileIso = unSnakeTargetInvLimIso ≪≫ unSnakeTargetLinearQuotEquiv`,
both built from the diagonal `unSnakeTargetDiagLinear`
(`TateLESBoundaryZeroSnake.lean:428`, the constant-family map `c ↦ [c]_U`)
exactly as `tateZeroDiagLinear` on the A-side.  So F2 is the snake-target
analogue of child A's F1 and is proved the same way: a diagonal-of-a-class
computation.  Concretely, both sides send the class `[c]` of an invariant
`c ∈ (A')^G` to its layer class `[c]_U = cokernel.π (unResidualNorm … U.obj) c`.

The snake target uses the RESIDUAL layer `A'(U) = ker N_U(j)`, NOT the `\UN`
layer — this is why F2 is a distinct fact and cannot reuse the flexibility-limit
machinery.

## Elaboration discipline

Following the parent/6-1 sealing discipline: the cofinality identity is consumed
in term mode via `limit.pre_π` (never a `rw`/`conv` on `limit.π` inside the
concrete goal), the `limit.isoLimitCone` leg is consumed via
`limit.isoLimitCone_inv_π` + `Iso.inv_comp_eq`, and the reconcile decomposition
is `rfl` at `Iso.trans`; the only element-level chase is the (small) diagonal
computation on `invariants A'.ρ ⧸ …`.
-/

open CategoryTheory Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Universal norms sit inside every residual layer-norm image.**  For
level-compact `A'`, `(universalNorms A').comap (invariants A'.ρ).subtype ⊆
range (unResidualNorm … U)` at each level `U`.  This is the per-`U` consequence
of `unSnakeTargetDiagLinear_ker` (whose kernel is exactly the universal-norm
comap and is contained in each residual range, since a residual norm at *every*
level follows from being a universal norm).  It makes the natural layer quotient
map `q'_U` well-defined. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_G A' ∩ (A')^G ⊆ range(unResidualNorm … U)`, ~7455–7470)
theorem universalNorms_comap_le_unResidualNorm_range
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    (universalNorms A').comap (invariants A'.ρ).subtype
      ≤ LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U) := by
  intro c hc
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_universalNorms] at hc
  exact mem_unResidualNorm_range_of_forall_mem_normImage
    A' A A'' i j hij hexact hmono hA' c hc U

/-- **The natural per-layer target quotient map** `q'_U`.
`(A')^G/(N_G A' ∩ (A')^G) = invariants A'.ρ ⧸ (universalNorms A').comap … ⟶
unSnakeTarget A' … U = cokernel (unResidualNorm … U)`, induced by the identity on
`(A')^G` (i.e. the `Submodule.liftQ` of `cokernel.π (unResidualNorm … U)`),
well-defined by `universalNorms_comap_le_unResidualNorm_range`.  Sends the class
`[c]` of an invariant `c` to its layer class `[c]_U`. -/
-- blueprint.tex cf:tate-les-lc(i) (the projection `(A')^G/N_G A' ↠ (A')^G/N_{G/U}A'(U)`)
noncomputable def unSnakeTargetLayerQuotMap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    ModuleCat.of k ((invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype)
      ⟶ unSnakeTarget A' A A'' i j hij hexact hmono U :=
  ModuleCat.ofHom (Submodule.liftQ _
    (cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))).hom
    (fun c hc => by
      rw [LinearMap.mem_ker]
      refine (cokernelπ_hom_apply_eq_zero_iff
        (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) c).mpr ?_
      rw [ModuleCat.hom_ofHom]
      exact universalNorms_comap_le_unResidualNorm_range
        A' A A'' i j hij hexact hmono hA' U hc))

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unSnakeTargetLayerQuotMap_mk (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) (c : invariants A'.ρ) :
    (unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' U).hom
        (Submodule.Quotient.mk c)
      = (cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c := rfl

/-- **The honest per-layer target-limit projection** `projA'_U`.
`unSnakeTargetLimit A' … = limit (unSnakeTargetDiagram …) ⟶ unSnakeTarget A' …
U.obj`, projecting the cofiltered limit onto its `U.obj` layer.  Built from the
cofinality bridge `Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
(unSnakeTargetDiagram …)` composed with `limit.π (…ι ⋙ unSnakeTargetDiagram …) U`
— the SAME projection glue used by `unSnakeδFactoredLimit`
(`TateLESBoundaryZeroSnake.lean`). -/
-- blueprint.tex cf:tate-les-lc(i) (per-layer projection of the snake-target limit)
noncomputable def unSnakeTargetProj (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    unSnakeTargetLimit A' A A'' i j hij hexact hmono
      ⟶ unSnakeTarget A' A A'' i j hij hexact hmono U.obj :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv
    ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
        unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U

omit [TotallyDisconnectedSpace G] in
/-- **The cofinality projection is the full-poset projection.**  Via `limit.pre_π`
for the initial functor `(unNormImageSurjProperty A A'' j).ι`, `unSnakeTargetProj
… h U = limit.π (unSnakeTargetDiagram …) U.obj`. -/
-- blueprint.tex cf:tate-les-lc(i) (cofinality bridge, leg-wise)
theorem unSnakeTargetProj_eq_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    unSnakeTargetProj A' A A'' i j hij hexact hmono h U
      = limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U.obj := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  exact limit.pre_π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
    (unNormImageSurjProperty A A'' j).ι U

omit [TotallyDisconnectedSpace G] in
/-- **F2 — RECONCILE / TARGET-LIMIT-PROJECTION COMPATIBILITY (A'-side).**
For each cofinal layer `U`, the reconciling iso post-composed with the natural
layer quotient map `q'_U` recovers the honest per-layer projection `projA'_U`:

    `unSnakeTargetReconcileIso.hom ≫ unSnakeTargetLayerQuotMap … U.obj`
      `= unSnakeTargetProj … h U`.

Both sides send an invariant `c` (through the constant diagonal `[c]_·`) to its
layer class `[c]_U = cokernel.π (unResidualNorm … U.obj) c`.  Snake-target
analogue of child A's F1; proved by the diagonal-of-a-class computation. -/
-- blueprint.tex cf:tate-les-lc(i) (reconcile ≫ layer-projection = limit projection, A'-side)
theorem unSnakeTargetReconcileIso_hom_comp_layerQuotMap
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' U.obj
      = unSnakeTargetProj A' A A'' i j hij hexact hmono h U := by
  -- RHS = the full-poset projection `limit.π D U.obj`.
  rw [unSnakeTargetProj_eq_π]
  -- The `limit.isoLimitCone` leg: `InvLimIso.hom ≫ eval U.obj = limit.π D U.obj`.
  have hpi : limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U.obj
      = (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).hom
        ≫ ModuleCat.ofHom
            (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U.obj) :=
    (Iso.inv_comp_eq _).mp (limit.isoLimitCone_inv_π _ U.obj)
  rw [hpi]
  -- `reconcile.hom = InvLimIso.hom ≫ quotEquiv.toModuleIso.hom` (`Iso.trans`, `rfl`).
  have hrec : (unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
      = (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).hom
        ≫ (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA' hA hA''
            hi hj).toModuleIso.hom := rfl
  rw [hrec, Category.assoc]
  -- Cancel the shared `InvLimIso.hom`, reduce to the diagonal computation.
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Pick an invariant `c` with `diag c = x` (surjectivity of the diagonal).
  obtain ⟨c, hc⟩ := unSnakeTargetDiagLinear_surjective A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj x
  -- `quotEquiv x = [c]` in `(A')^G ⧸ (N_G A' ∩ (A')^G)`.
  have hqe : (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA' hA hA'' hi hj) x
      = Submodule.Quotient.mk c := by
    rw [← hc]
    simp only [unSnakeTargetLinearQuotEquiv, LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_coe, hqe, unSnakeTargetLimitSubEval_apply]
  -- Both sides are the layer class `[c]_U`.
  rw [unSnakeTargetLayerQuotMap_mk, ← hc, unSnakeTargetDiagLinear_apply]

end CFT.ClassFormations
