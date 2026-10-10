/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: `groupCohomology` change-of-group iso along a compatible pair

For a group isomorphism `e : H₁ ≃* H₂`, coefficient representations `A : Rep k H₁`,
`B : Rep k H₂`, and a *compatible* coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, we build the change-of-group isomorphism on
group cohomology
    `groupCohomologyIsoOfCompatiblePair e φ n : groupCohomology A n ≅ groupCohomology B n`.

This is the group-**cohomology** analogue of the group-homology compatible-pair
transport `TateCohomology.groupHomologyIsoOfCompatiblePair`
(`CFT/Foundations/HomologyGroupIso.lean`) and the Tate compatible-pair transport
`TateCohomology.tateCohomologyIsoOfCompatiblePair` (`CFT/Foundations/TateGroupIso.lean`).

We build it directly on Mathlib's inhomogeneous-cochain functoriality
`groupCohomology.cochainsMap`: for the group relabeling `e.symm : H₂ →* H₁` and the
compatible coefficient morphism `compatResSymmHom e φ : Rep.res e.symm A ⟶ B`
(underlying map `φ.inv`), the map
    `cochainsMap e.symm.toMonoidHom (compatResSymmHom e φ)
      : inhomogeneousCochains A ⟶ inhomogeneousCochains B`
is a *componentwise isomorphism* of cochain complexes (each component reindexes
functions on `H₁ⁿ` along the bijection `e.symm` and applies the linear equivalence
`φ.inv` in the coefficient), whose cohomology is the desired iso.

blueprint.tex `foundations:inf-res` (Prop. 1.29); group-cohomology functoriality
`groupCohomology.map` (`Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality`).
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]

/-- The underlying `k`-linear equivalence `A.V ≃ₗ[k] B.V` of a compatible
coefficient isomorphism `φ : Rep.res e.toMonoidHom B ≅ A`: the forward map is
`φ.inv` and the backward map is `φ.hom` (both act only on carriers, which
`Rep.res` leaves unchanged). -/
noncomputable def compatLinearEquivCohom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) : A.V ≃ₗ[k] B.V :=
  LinearEquiv.ofLinearMap φ.inv.hom.toLinearMap φ.hom.hom.toLinearMap
    (by rw [← Rep.hom_comp_toLinearMap, φ.hom_inv_id]; rfl)
    (by rw [← Rep.hom_comp_toLinearMap, φ.inv_hom_id]; rfl)

@[simp]
lemma compatLinearEquivCohom_toLinearMap (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (compatLinearEquivCohom e φ).toLinearMap = φ.inv.hom.toLinearMap := rfl

/-- The compatible coefficient morphism `Rep.res e.symm A ⟶ B` used to feed
`groupCohomology.cochainsMap`: its underlying `k`-linear map is `φ.inv`
(from `φ : Rep.res e.toMonoidHom B ≅ A`), which intertwines
`(Rep.res e.symm A).ρ g = A.ρ (e.symm g)` with `B.ρ g` because
`e (e.symm g) = g`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def compatResSymmHom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) : Rep.res e.symm.toMonoidHom A ⟶ B :=
  Rep.homEquiv.symm <|
    φ.inv.hom.toLinearMap.intertwiningMap_of_isIntertwiningMap
      (Rep.res e.symm.toMonoidHom A).ρ B.ρ
      (fun g v => by
        have h := Rep.hom_comm_apply φ.inv (e.symm g) v
        change φ.inv.hom (A.ρ (e.symm g) v) = B.ρ g (φ.inv.hom v)
        rw [h]
        change (B.ρ (e (e.symm g))) (φ.inv.hom v) = B.ρ g (φ.inv.hom v)
        rw [MulEquiv.apply_symm_apply])

@[simp]
lemma compatResSymmHom_hom_toLinearMap (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (compatResSymmHom e φ).hom.toLinearMap = φ.inv.hom.toLinearMap := rfl

/-- The change-of-group **cochain** map for a compatible pair `(e, φ)`:
`cochainsMap e.symm.toMonoidHom (compatResSymmHom e φ)
  : inhomogeneousCochains A ⟶ inhomogeneousCochains B`,
relabeling `H₁ⁿ → A` to `H₂ⁿ → B` by `e.symm` and `φ.inv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def cochainsMapOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    inhomogeneousCochains A ⟶ inhomogeneousCochains B :=
  groupCohomology.cochainsMap e.symm.toMonoidHom (compatResSymmHom e φ)

/-! ### Transparency of the compatible-pair wrappers

The three definitions above are transparent wrappers around known maps:
`compatLinearEquivCohom` is `LinearEquiv.ofLinearMap` of `φ.inv`/`φ.hom` (the two side goals are
`Prop`s), `compatResSymmHom` is `Rep.homEquiv.symm` of that same `φ.inv` viewed as an intertwining
map (again only a `Prop` side goal), and `cochainsMapOfCompatiblePair` is the composite
`groupCohomology.cochainsMap e.symm.toMonoidHom (compatResSymmHom e φ)`. None of them hides a
construction, a choice or a limit, so they are declared `implicit_reducible`: proofs about them
then typecheck at `.implicit` transparency and the `ours` seams they would otherwise create
disappear (PORT_STANDARD.md §3 rule 3, `verdict: tagged` in
`dashboard/definitions/<Fully.Qualified.Name>.json`).

The tag belongs here rather than at the consumers: it clears the seam in
`cochainsMapOfCompatiblePair_f_isIso` just below, and the one in
`ContinuousCohomology.ContinuousInfResDiagram.inf_comp_layerInfResLeftIso_inv`. -/
attribute [implicit_reducible]
  compatLinearEquivCohom compatResSymmHom cochainsMapOfCompatiblePair

/-- Each component of `cochainsMapOfCompatiblePair` is an isomorphism: it reindexes
functions on `H₁ⁿ` along the bijection `e.symm` and applies the linear
equivalence `compatLinearEquivCohom e φ` in the coefficient. -/
instance cochainsMapOfCompatiblePair_f_isIso (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    IsIso ((cochainsMapOfCompatiblePair e φ).f n) := by
  have hEq : (cochainsMapOfCompatiblePair e φ).f n =
      (LinearEquiv.funCongrLeft k A.V
          (Equiv.piCongrRight fun _ : Fin n => e.symm.toEquiv)).toModuleIso.hom
        ≫ (LinearEquiv.piCongrRight
            (fun _ : Fin n → H₂ => compatLinearEquivCohom e φ)).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    simp only [cochainsMapOfCompatiblePair, groupCohomology.cochainsMap_f,
      compatResSymmHom_hom_toLinearMap, LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp]
    rfl
  rw [hEq]; infer_instance

instance cochainsMapOfCompatiblePair_isIso (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    IsIso (cochainsMapOfCompatiblePair e φ) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The change-of-group cochain isomorphism for a compatible pair `(e, φ)`.** -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def cochainsIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    inhomogeneousCochains A ≅ inhomogeneousCochains B :=
  asIso (cochainsMapOfCompatiblePair e φ)

/-- **The `groupCohomology` change-of-group isomorphism induced by a compatible
pair `(e, φ)`.**  For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`,
`B : Rep k H₂`, a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, and every `n : ℕ`, an isomorphism
    `groupCohomology A n ≅ groupCohomology B n`
obtained by applying the `n`-th homology functor to `cochainsIsoOfCompatiblePair`.
Its forward map is the ordinary functoriality map
`groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ) n`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def groupCohomologyIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    groupCohomology A n ≅ groupCohomology B n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (cochainsIsoOfCompatiblePair e φ)

/-- The forward map of `groupCohomologyIsoOfCompatiblePair` is the ordinary
group-cohomology functoriality map
`groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ) n`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma groupCohomologyIsoOfCompatiblePair_hom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    (groupCohomologyIsoOfCompatiblePair e φ n).hom
      = groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ) n := rfl

end TateCohomology
