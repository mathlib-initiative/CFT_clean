/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjective


/-!
# A-side degree-`0` layer projection `projA_U : Θ⁰(G,A) ⟶ A^G / N_{G/U}A(U)`

Task `class-formations-6-1-5-2-1` (child A of the degree-`0` target
projection-naturality bridge `class-formations-6-1-5-2`).  This module supplies
the *A-side* algebraic inputs the bridge glue (`class-formations-6-1-5-2-3`)
consumes:

* `universalNorms_le_unLayerNorm_range` — the honest-layer analogue of
  `iInf_transition_range_le_inclusion` (`FlexibilityNormImage.lean`): the
  universal norms `N_G A`, viewed inside the full invariants `A^G`, lie inside the
  image `N_{G/U}A(U) = LinearMap.range (unLayerNorm A U)` of **every** layer norm.
* `projA_U` — the A-side degree-`0` layer projection
  `Θ⁰(G,A) = tateProfinite A 0 ⟶ cokernel(N_{G/U} : \UN_U(A) → A^G) = A^G/N_{G/U}A(U)`,
  the composite of the universal-norm presentation `tateProfiniteZeroIsoQuot`,
  the quotient factor map `q_U` (well defined by the containment above), and the
  identification `ModuleCat.cokernelIsoRangeQuotient` of the categorical cokernel
  with `A^G / range(unLayerNorm A U)`.

The deferred degree-`0` isoQuot coefficient-naturality fact (F1) is handled in its
own child `class-formations-6-1-5-2-1-1`.

-- blueprint.tex cf:tate-les-lc(i) (A-side terminal deg-0 layer projection)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G)

/-! ## The containment `N_G A ⊆ N_{G/U}A(U)` (honest-layer flexibility norm-image) -/

omit [TotallyDisconnectedSpace G] in
/-- **Universal norms sit inside every layer-norm image** (`\label{cf:flexibility}`
/ `cf:tate-les-lc(i)`).  Viewed inside the full `G`-invariants `A^G`, the
universal norms `N_G A = ⋂_V N_{G/V}A^V` lie inside the image
`N_{G/U}A(U) = LinearMap.range (unLayerNorm A U)` of the layer norm on the layer
universal norms `\UN_U(A) = layerUniversalNorms A U` for every open normal `U`.

This is the honest-layer analogue of `iInf_transition_range_le_inclusion`
(`FlexibilityNormImage.lean`): a universal norm is a norm from **every** layer,
compatibly, so by the König compact-fibre surjectivity
`universalNorms_limit_surjective` it lifts to a coherent norm-family `x`, whose
`U`-component `x_U` is itself a layer-universal norm (coherence exhibits it as a
`N_{U/W}`-norm from every `W ⊆ U`) with `N_{G/U}(x_U) = a`. -/
-- blueprint.tex cf:flexibility (universal norms ⊆ layer-norm image, honest-layer)
theorem universalNorms_le_unLayerNorm_range (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    (universalNorms A).comap (invariants A.ρ).subtype
      ≤ LinearMap.range (unLayerNorm A U) := by
  intro a ha
  rw [Submodule.mem_comap, Submodule.subtype_apply] at ha
  -- Lift the universal norm `a` to a coherent norm-family `x` (König argument).
  obtain ⟨x, hx⟩ := universalNorms_limit_surjective hlc
    (⟨(a : A), ha⟩ : universalNorms A)
  -- `(a : A)` is the underlying value of the `⊤`-component of `x`.
  have haTop : ((x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
        : Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A)
      = (a : A) := by
    rw [← layerNormLimitToUniversal_coe, hx]
  -- The coherence of `x`, read through the membership API of `AddInvLim`.
  have hxcoh := (mem_layerNormLimit A).mp x.property
  -- The `U`-component of `x`.
  set xU : Rep.quotientToInvariants A U.toSubgroup := x.val (OrderDual.toDual U) with hxUdef
  -- (1) `x_U` is a layer-universal norm: coherence exhibits it as an `N_{U/W}`-norm.
  have hxU_mem : xU ∈ layerUniversalNorms A U := by
    rw [mem_layerUniversalNorms]
    rintro ⟨W, hWU⟩
    have hcoh := hxcoh (i := OrderDual.toDual U) (j := OrderDual.toDual W)
      (OrderDual.toDual_le_toDual.mpr hWU)
    exact ⟨x.val (OrderDual.toDual W), hcoh⟩
  -- (2) `N_{G/U}(x_U) = a` on underlying values, via `⊤`-coherence + norm transitivity.
  have hle : U ≤ (topOpenNormal : OpenNormalSubgroup G) := fun g _ => Subgroup.mem_top g
  have hcohTop := hxcoh (i := OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
    (j := OrderDual.toDual U) (OrderDual.toDual_le_toDual.mpr hle)
  -- `hcohTop : layerNormTransition (U ≤ ⊤) x_U = x_⊤`
  refine ⟨⟨xU, hxU_mem⟩, Subtype.ext ?_⟩
  -- `(unLayerNorm A U ⟨x_U,_⟩ : A) = (N_{G/U} x_U : A)` (`unLayerNorm_coe`).
  rw [unLayerNorm_coe, ← layerNormTransition_top_coe A U hle xU, ← haTop]
  -- goal: `(N_{U/⊤} x_U : A) = (x_⊤ : A)`, exactly the `⊤`-coherence identity.
  exact congrArg
    (fun z : Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup =>
      (z : A)) hcohTop

/-! ## The A-side degree-`0` layer projection `projA_U` -/

/-- The quotient factor map
`q_U : A^G / N_G A →ₗ[k] A^G / N_{G/U}A(U)` induced by the identity on `A^G`,
well defined by the containment `universalNorms_le_unLayerNorm_range` (the
numerator subgroup `N_G A ∩ A^G` sits inside `N_{G/U}A(U) = range(unLayerNorm A U)`).
-/
-- blueprint.tex cf:tate-les-lc(i) (`A^G/N_G A ↠ A^G/N_{G/U}A(U)`)
noncomputable def projA_U_quot (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype)
      →ₗ[k] ((invariants A.ρ) ⧸ LinearMap.range (unLayerNorm A U)) :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]
    exact universalNorms_le_unLayerNorm_range A hlc U)

omit [TotallyDisconnectedSpace G] in
/-- `projA_U_quot` on a class is the class of the same representative (the API consumers
rewrite with instead of unfolding `projA_U_quot`). -/
theorem projA_U_quot_mk (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (x : invariants A.ρ) :
    projA_U_quot A hlc U (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

/-- **The A-side degree-`0` layer projection**
`projA_U : Θ⁰(G,A) = tateProfinite A 0 ⟶ A^G / N_{G/U}A(U)`
(`\label{cf:tate-les-lc}`(i)).

Its codomain is the categorical cokernel `cokernel (N_{G/U} : \UN_U(A) → A^G)`,
which is precisely `(normSnakeInputUN … U).L₃.X₂` — the codomain of the
`i`-induced cokernel target map `unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f`
fixed by `class-formations-6-1-5-1`; the two agree on the nose because both are
`cokernel (ModuleCat.ofHom (unLayerNorm A U))`.

`projA_U` is the composite of the universal-norm presentation
`tateProfiniteZeroIsoQuot A hA : Θ⁰(G,A) ≅ A^G/N_G A`, the quotient factor map
`projA_U_quot`, and the identification `ModuleCat.cokernelIsoRangeQuotient` of
`cokernel (unLayerNorm A U)` with `A^G / range(unLayerNorm A U)`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side terminal deg-0 layer projection)
noncomputable def projA_U (hA : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    tateProfinite A 0 ⟶ cokernel (ModuleCat.ofHom (unLayerNorm A U)) :=
  (tateProfiniteZeroIsoQuot A hA).hom
    ≫ ModuleCat.ofHom (projA_U_quot A hA U)
    ≫ (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).inv

end ClassFieldTheory
