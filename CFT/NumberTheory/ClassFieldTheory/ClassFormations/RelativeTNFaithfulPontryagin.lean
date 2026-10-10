/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeNakayamaTatePontryaginFaithful

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit


/-!
# Pontryagin-dual layer-congruence helper (formerly: faithful-action relative NT base)

This module previously hosted the **faithful-action base case** of a relative
finite Nakayama–Tate iso in Pontryagin form on the `N`-fixed `Hom(A,D)` layer with
`N` acting non-trivially on `A`.  That iso is **REFUTED and absent from the
blueprint** (see `class-formations-8-1-1-1-2-1-1-1-3`), so the false declarations
`relativeHomFixedLayerPontryaginEquiv_faithful{,_ne_bot}` — together with the
non-faithful-base `relativeHomFixedLayerPontryaginEquiv` in
`RelativeHomTNPontryagin.lean` — have been **eliminated**
(`class-formations-8-1-1-1-2-1-3-2`).  The blueprint uses only `A^U = A`
trivial-action layers, handled by `cofinalLayerNakayamaTatePontryaginEquiv`.

What remains here is the reusable, correct helper `pontryaginDualLayerCongr`
(dualising a `ModuleCat ℤ` iso of two discrete finite layers into a `MulEquiv` of
their topological Pontryagin duals), still consumed by the cofinal Hom-side
factors (`CofinalLayerHomTNPos`/`CofinalLayerHomTNNonpos`) and the A-side factor
`homSidePosLayerASideEquiv`.

`[Module.Free ℤ A]` and `[Module.Finite ℤ A]` are carried exactly; no new axioms.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology ContinuousCohomology

namespace ClassFieldTheory

/-- **Pontryagin-dual of a layer iso.**  A `ModuleCat ℤ` isomorphism `e : X ≅ Y`
of two discrete finite layers induces a group isomorphism of their topological
Pontryagin duals `PontryaginDual (Multiplicative ↥Y) ≃* PontryaginDual
(Multiplicative ↥X)` (contravariant), built from `PontryaginDual.map` of the
`layerHomToMulCont` continuous monoid homs of `e.hom` and `e.inv`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — dualising a layer iso.
noncomputable def pontryaginDualLayerCongr {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) :
    PontryaginDual (Multiplicative ↥Y) ≃* PontryaginDual (Multiplicative ↥X) where
  toFun := PontryaginDual.map (layerHomToMulCont e.hom)
  invFun := PontryaginDual.map (layerHomToMulCont e.inv)
  left_inv x := by
    refine PontryaginDual.ext ?_
    intro p
    simp only [PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd]
    congr 2
    have : e.hom.hom (e.inv.hom (Multiplicative.toAdd p)) = Multiplicative.toAdd p := by
      have h := e.inv_hom_id
      have := congrArg (fun f : Y ⟶ Y => f.hom (Multiplicative.toAdd p)) h
      simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] at this
      exact this
    rw [this, ofAdd_toAdd]
  right_inv x := by
    refine PontryaginDual.ext ?_
    intro p
    simp only [PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd]
    congr 2
    have : e.inv.hom (e.hom.hom (Multiplicative.toAdd p)) = Multiplicative.toAdd p := by
      have h := e.hom_inv_id
      have := congrArg (fun f : X ⟶ X => f.hom (Multiplicative.toAdd p)) h
      simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] at this
      exact this
    rw [this, ofAdd_toAdd]
  map_mul' x y := map_mul (PontryaginDual.map (layerHomToMulCont e.hom)) x y

/-- The forward map of `pontryaginDualLayerCongr e` is `PontryaginDual.map` of
`layerHomToMulCont e.hom` (API lemma: consumers rewrite with it instead of unfolding). -/
theorem pontryaginDualLayerCongr_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (χ : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e χ = PontryaginDual.map (layerHomToMulCont e.hom) χ :=
  rfl

/-- The inverse map of `pontryaginDualLayerCongr e` is `PontryaginDual.map` of
`layerHomToMulCont e.inv`. -/
theorem pontryaginDualLayerCongr_symm_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (χ : PontryaginDual (Multiplicative ↥X)) :
    (pontryaginDualLayerCongr e).symm χ = PontryaginDual.map (layerHomToMulCont e.inv) χ :=
  rfl

end ClassFieldTheory
