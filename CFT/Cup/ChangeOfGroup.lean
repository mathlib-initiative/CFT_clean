/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Cohomology

/-!
# Change-of-group naturality of the cohomology cup product `cupH`

`CFT/Cup/Cohomology.lean` establishes naturality of the cohomology-level cup
product `CFT.Cup.cupH` **within a fixed group** (`cupHPairing`, `cupHPairing_comp`,
all along `groupCohomology.map (MonoidHom.id G) φ`). This module supplies the
missing piece: naturality of `cupH` under a genuine **change of group**
`φ : H →* G'`, i.e. the standard functoriality of the cup product in cohomology.

For a group hom `φ : H →* G'`, representations `A, B : Rep k G'`, `A', B' : Rep k H`,
and coefficient morphisms `fA : res φ A ⟶ A'`, `fB : res φ B ⟶ B'`, the cup product
commutes with the change-of-group maps `groupCohomology.map φ fA`, `groupCohomology.map φ fB`,
with the induced coefficient morphism on the tensor being the genuine tensor of `fA`
and `fB` (`CFT.Cup.cupCoeff`).

## Main definitions and results

* `CFT.Cup.cupCoeff φ A B A' B' fA fB` — the coefficient morphism
  `res φ (A ⊗ B) ⟶ A' ⊗ B'` underlying `TensorProduct.map fA fB` (the genuine
  tensor of the two coefficient maps, equivariant because restriction is monoidal).

* `CFT.Cup.cupH_map` — change-of-group naturality of `cupH`:
  `cupH A' B' p q (map φ fA p x) (map φ fB q y) = map φ (cupCoeff …) (p+q) (cupH A B p q x y)`.
-/

open CategoryTheory MonoidalCategory TensorProduct
open groupCohomology inhomogeneousCochains

namespace CFT.Cup

universe u

variable {k : Type u} [CommRing k]

section ChangeOfGroup

variable {H G' : Type u} [Group H] [Group G'] (φ : H →* G')

/-- The change-of-group coefficient morphism `res φ (A ⊗ B) ⟶ A' ⊗ B'` underlying
`TensorProduct.map fA fB`. This is the genuine tensor of the coefficient maps `fA`,
`fB`; it is equivariant for the restricted action because `res φ (A ⊗ B)` and
`res φ A ⊗ res φ B` carry the same (tensor-of-restricted) action, so `fA ⊗ fB`
intertwines. -/
-- blueprint.tex cup:leibniz (functoriality of the cup product in the coefficients)
noncomputable def cupCoeff (A B : Rep k G') (A' B' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B') :
    (Rep.resFunctor.{u} φ).obj (A ⊗ B) ⟶ A' ⊗ B' :=
  Rep.ofHom ⟨TensorProduct.map fA.hom.toLinearMap fB.hom.toLinearMap, fun h => by
    apply TensorProduct.ext'
    intro a b
    have hA := congrArg (fun L : _ →ₗ[k] _ => L a) (fA.hom.2 h)
    have hB := congrArg (fun L : _ →ₗ[k] _ => L b) (fB.hom.2 h)
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidHom.comp_apply] at hA hB
    change TensorProduct.map fA.hom.toLinearMap fB.hom.toLinearMap
        (((A ⊗ B : Rep k G').ρ (φ h)) (a ⊗ₜ[k] b))
      = ((A' ⊗ B' : Rep k H).ρ h)
          (TensorProduct.map fA.hom.toLinearMap fB.hom.toLinearMap (a ⊗ₜ[k] b))
    rw [Rep.tensor_ρ, Rep.tensor_ρ, Representation.tprod_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, hA, hB]⟩

/-- The underlying linear map of `cupCoeff φ A B A' B' fA fB` is `TensorProduct.map fA fB`. -/
theorem cupCoeff_hom_toLinearMap (A B : Rep k G') (A' B' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B') :
    (cupCoeff φ A B A' B' fA fB).hom.toLinearMap
      = TensorProduct.map fA.hom.toLinearMap fB.hom.toLinearMap := rfl

@[simp]
theorem cupCoeff_hom_tmul (A B : Rep k G') (A' B' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B')
    (a : A) (b : B) :
    (cupCoeff φ A B A' B' fA fB).hom.toLinearMap (a ⊗ₜ[k] b)
      = fA.hom.toLinearMap a ⊗ₜ[k] fB.hom.toLinearMap b := rfl

/-- **Post-composition of a `cupCoeff` by a tensor of coefficient maps** collapses
into the `cupCoeff` of the composites: both sides are `TensorProduct.map` of the
underlying linear maps, so this is `TensorProduct.map_comp`.  Stated for a general
coefficient ring `k` (the specialisation `k = ℤ` used downstream would otherwise hit
an integer-module diamond on the restricted tensor carrier). -/
-- blueprint.tex cup:leibniz (functoriality of the cup product in the coefficients)
lemma cupCoeff_comp_tensorHom (A B : Rep k G') (A' B' A'' B'' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B')
    (gA : A' ⟶ A'') (gB : B' ⟶ B'') :
    cupCoeff φ A B A' B' fA fB ≫ MonoidalCategory.tensorHom gA gB
      = cupCoeff φ A B A'' B'' (fA ≫ gA) (fB ≫ gB) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  dsimp only
  rw [Rep.hom_comp_toLinearMap, cupCoeff_hom_toLinearMap, cupCoeff_hom_toLinearMap,
    Rep.hom_tensorHom, Representation.IntertwiningMap.toLinearMap_tensor,
    Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, TensorProduct.map_comp]

/-! ### The cochain-level pullback along `φ`

The chain map `groupCohomology.cochainsMap φ f` acts on a cochain `c : (Fin n → G') → M`
by `g ↦ f (c (φ ∘ g))`; we package this underlying function as `pull` and record its
compatibility with `cupCochain`. -/

/-- The underlying function of `cochainsMap φ f` in degree `n`: pull back a cochain
`c : (Fin n → G') → M` along `φ` and apply the coefficient map `f`. -/
noncomputable def pull {M : Rep k G'} {N : Rep k H} (f : (Rep.resFunctor.{u} φ).obj M ⟶ N)
    (n : ℕ) (c : (Fin n → G') → M) : (Fin n → H) → N :=
  fun g => f.hom.toLinearMap (c (fun i => φ (g i)))

@[simp]
theorem pull_apply {M : Rep k G'} {N : Rep k H} (f : (Rep.resFunctor.{u} φ).obj M ⟶ N)
    (n : ℕ) (c : (Fin n → G') → M) (g : Fin n → H) :
    pull φ f n c g = f.hom.toLinearMap (c (fun i => φ (g i))) := rfl

/-- `pull` along the identity coefficient map of `Rep.res φ M` is plain precomposition with
`φ`; unlike `pull_apply` this leaves no `(𝟙 _).hom.toLinearMap` residue.  Proved by
rewriting (not `rfl`) so that `simp` uses it as a propositional rewrite rather than a
definitional (`dsimp`) step, which would leave the unfolding of `pull` in consumers' terms. -/
@[simp]
theorem pull_id_apply (M : Rep k G') (n : ℕ) (c : (Fin n → G') → M) (g : Fin n → H) :
    pull φ (𝟙 (Rep.res φ M)) n c g = c (fun i => φ (g i)) := by
  rw [pull_apply, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_apply]

theorem cochainsMap_f_hom_apply {M : Rep k G'} {N : Rep k H}
    (f : (Rep.resFunctor.{u} φ).obj M ⟶ N) (n : ℕ) (c : (Fin n → G') → M) :
    ((cochainsMap φ f).f n).hom c = pull φ f n c := rfl

/-- `cupPrefix` commutes with the group hom `φ` (it is a product of the first `p`
coordinates, and `φ` is a monoid hom). -/
theorem cupPrefix_comp (p q : ℕ) (g : Fin (p + q) → H) :
    cupPrefix p q (fun i => φ (g i)) = φ (cupPrefix p q g) := by
  simp only [cupPrefix, ← List.prod_hom _ φ, List.map_ofFn]
  rfl

/-- **Cochain-level change-of-group naturality**: pulling back the cup product along
`φ` (with coefficient map `cupCoeff φ …`) equals the cup product of the pulled-back
cochains (with coefficient maps `fA`, `fB`). -/
theorem cupCochain_pull (A B : Rep k G') (A' B' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B')
    (p q : ℕ) (a : (Fin p → G') → A) (b : (Fin q → G') → B) :
    cupCochain A' B' p q (pull φ fA p a) (pull φ fB q b)
      = pull φ (cupCoeff φ A B A' B' fA fB) (p + q) (cupCochain A B p q a b) := by
  funext g
  rw [cupCochain_apply, pull_apply, pull_apply, pull_apply, cupCochain_apply, cupCoeff_hom_tmul]
  congr 1
  -- The `B`-block: `fB (B.ρ (φ prefix) (b …)) = B'.ρ prefix (fB (b …))`.
  rw [cupPrefix_comp]
  have hB := congrArg (fun L : _ →ₗ[k] _ => L (b fun j : Fin q => φ (g (Fin.natAdd p j))))
    (fB.hom.2 (cupPrefix p q g))
  simp only [LinearMap.coe_comp, Function.comp_apply, MonoidHom.comp_apply] at hB
  exact hB.symm

end ChangeOfGroup

/-! ## Descent to cohomology -/

section Descent

variable {H G' : Type u} [Group H] [Group G'] (φ : H →* G')

/-- Every cocycle equals `cocyclesMk` of its underlying cochain. -/
theorem cocyclesMk_iCocycles (A : Rep k G') (p : ℕ) (z : groupCohomology.cocycles A p) :
    cocyclesMk (groupCohomology.iCocycles A p z) (d_iCocycles_eq_zero A p z) = z := by
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A p)).1 inferInstance
  rw [iCocycles_mk]

/-- The pullback along `φ` of a cocycle's underlying cochain is again a cocycle. -/
theorem d_pull_eq_zero {A : Rep k G'} {A' : Rep k H}
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (p : ℕ) (a : (Fin p → G') → A)
    (ha : (inhomogeneousCochains.d A p).hom a = 0) :
    (inhomogeneousCochains.d A' p).hom (pull φ fA p a) = 0 := by
  have hcomm := (cochainsMap φ fA).comm p (p + 1)
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at hcomm
  have hc := congrArg (fun m : _ ⟶ _ => (ModuleCat.Hom.hom m) a) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  -- hc : `d A' p (f_p a) = f_{p+1} (d A p a)`.
  rw [← cochainsMap_f_hom_apply, hc, ha, map_zero]

/-- `groupCohomology.map φ fA p` on the class of a cocycle `z` is the class of the
pulled-back cocycle. -/
theorem map_π_cocyclesMk {A : Rep k G'} {A' : Rep k H}
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (p : ℕ) (a : (Fin p → G') → A)
    (ha : (inhomogeneousCochains.d A p).hom a = 0) :
    (groupCohomology.map φ fA p).hom (groupCohomology.π A p (cocyclesMk a ha))
      = groupCohomology.π A' p (cocyclesMk (pull φ fA p a) (d_pull_eq_zero φ fA p a ha)) := by
  rw [groupCohomology.π_map_apply]
  congr 1
  -- Compare cocycles via the mono `iCocycles`.
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A' p)).1 inferInstance
  rw [iCocycles_mk]
  have hnat := HomologicalComplex.cyclesMap_i (cochainsMap φ fA) p
  have hn := congrArg (fun m => (ConcreteCategory.hom m) (cocyclesMk a ha)) hnat
  simp only [ConcreteCategory.comp_apply] at hn
  change (ConcreteCategory.hom (groupCohomology.iCocycles A' p))
      (HomologicalComplex.cyclesMap (cochainsMap φ fA) p (cocyclesMk a ha)) = pull φ fA p a
  rw [hn, iCocycles_mk, cochainsMap_f_hom_apply]

/-- **Change-of-group naturality of `cupH`** (blueprint `cup:leibniz`, functoriality
of the cup product in the coefficients): for a group hom `φ : H →* G'`, coefficient
maps `fA : res φ A ⟶ A'`, `fB : res φ B ⟶ B'`, the cohomology cup product commutes
with the change-of-group maps `groupCohomology.map φ fA`, `groupCohomology.map φ fB`,
the coefficient map on the tensor being the genuine tensor `cupCoeff φ … fA fB`. -/
-- blueprint.tex cup:leibniz (Prop. 2.3, change-of-group naturality)
theorem cupH_map (A B : Rep k G') (A' B' : Rep k H)
    (fA : (Rep.resFunctor.{u} φ).obj A ⟶ A') (fB : (Rep.resFunctor.{u} φ).obj B ⟶ B')
    (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology B q) :
    cupH A' B' p q ((groupCohomology.map φ fA p).hom x)
                    ((groupCohomology.map φ fB q).hom y)
      = (groupCohomology.map φ (cupCoeff φ A B A' B' fA fB) (p + q)).hom
          (cupH A B p q x y) := by
  induction x using groupCohomology_induction_on with
  | h z =>
    induction y using groupCohomology_induction_on with
    | h w =>
      -- Replace `z`, `w` by `cocyclesMk` of their underlying cochains.
      set a := groupCohomology.iCocycles A p z with ha_def
      set b := groupCohomology.iCocycles B q w with hb_def
      have ha : (inhomogeneousCochains.d A p).hom a = 0 := d_iCocycles_eq_zero A p z
      have hb : (inhomogeneousCochains.d B q).hom b = 0 := d_iCocycles_eq_zero B q w
      rw [← cocyclesMk_iCocycles A p z, ← cocyclesMk_iCocycles B q w]
      rw [map_π_cocyclesMk, map_π_cocyclesMk, cupH_π_π, cupH_π_π]
      rw [map_π_cocyclesMk]
      congr 1
      -- Reduce to the cochain-level identity `cupCochain_pull`.
      apply (ModuleCat.mono_iff_injective
        (groupCohomology.iCocycles (A' ⊗ B') (p + q))).1 inferInstance
      rw [iCocycles_mk, iCocycles_mk]
      exact cupCochain_pull φ A B A' B' fA fB p q a b

end Descent

end CFT.Cup
