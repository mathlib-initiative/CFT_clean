/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.FiniteRepZeroModel
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Foundations: cross-universe cochain `LinearEquiv` and group-cohomology transfer
for the Type-0 `ℤ`-model (Deliverables B (cochain) + C (group cohomology))

Building on the Type-0 `ℤ`-model `CFT.Foundations.ModelRep` of a finite
`A : Rep k Γ` (`CFT/Foundations/FiniteRepZeroModel.lean`), we provide, for every
subgroup `H ≤ Γ`:

* `CFT.Foundations.cochainEquiv` — a degreewise `ℤ`-`LinearEquiv` between the
  (scalar-restricted) inhomogeneous-cochain complex of `Rep.res H.subtype A` and
  that of the model `Rep.res H₀.subtype A₀` (with `H₀ := H.map e`), commuting
  with the differentials `groupCohomology.inhomogeneousCochains.d`;
* `CFT.Foundations.isZero_groupCohomology_model_iff` — the two-way `IsZero`
  transfer of group cohomology across the model, in every degree `n : ℕ`.

The reindexing runs `(Fin n → ↥H) ≃ (Fin n → ↥H₀)` along `e.subgroupMap` and the
carrier equivalence `Shrink.linearEquiv ℤ A.V` on the `ℤ`-module carrier.
Commutation with the differential
`ρ(g 0) f(g∘succ) + Σⱼ (-1)^{j+1} • f(contractNth j (·*·) g)` follows from
`modelρ_apply` (`ρ₀ = φ⁻¹ ∘ ρ(e⁻¹ ·) ∘ φ`) and `Fin.comp_contractNth`
(`e.subgroupMap` is a monoid hom).  The `(-1)^{j+1}` sign is aligned by
restricting scalars along `algebraMap ℤ k` first (via `-1-1-3-1`): over `ℤ` the
model scalar is the image of the `k`-scalar, so `Int.cast_smul_eq_zsmul` closes
the coefficient gap.

Deliverables B (cochain) + C (group cohomology) of
`class-formations-un-residual-source-layer-cohtrivial-1-1-3-2`.
-/

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CFT.Foundations

universe u

section Cochain

variable {k Γ : Type u} [CommRing k] [Group Γ] [Fintype Γ] (A : Rep k Γ) [Small.{0} A.V]

/-- The image subgroup `H₀ = H.map e ≤ Shrink.{0} Γ` under the model group
isomorphism `e = modelGroupEquiv Γ`. -/
noncomputable abbrev modelSubgroup (H : Subgroup Γ) : Subgroup (Shrink.{0} Γ) :=
  H.map (modelGroupEquiv Γ : Γ →* Shrink.{0} Γ)

variable (H : Subgroup Γ)

/-- Coercion of the inverse of the model subgroup isomorphism `e.subgroupMap`:
`↑(e.subgroupMap H).symm h₀ = Shrink.mulEquiv Γ ↑h₀` (`= e.symm ↑h₀`). -/
lemma coe_subgroupMap_symm (h₀ : ↥(modelSubgroup H)) :
    (((((modelGroupEquiv Γ).subgroupMap H).symm h₀ : ↥H) : Γ)) =
      Shrink.mulEquiv.{0} (α := Γ) (h₀ : Shrink.{0} Γ) := by
  rw [MulEquiv.subgroupMap_symm_apply]
  change (modelGroupEquiv Γ).symm (h₀ : Shrink.{0} Γ) =
    Shrink.mulEquiv.{0} (α := Γ) (h₀ : Shrink.{0} Γ)
  rw [show (modelGroupEquiv Γ) = (Shrink.mulEquiv.{0} (α := Γ)).symm from rfl, MulEquiv.symm_symm]

set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable B (cochain).**  The degreewise `ℤ`-`LinearEquiv` between the
scalar-restricted inhomogeneous-cochain complex of `Rep.res H.subtype A` and the
inhomogeneous-cochain complex of the model `Rep.res H₀.subtype (ModelRep A)`,
reindexing `(Fin n → ↥H) ≃ (Fin n → ↥H₀)` along `e.subgroupMap` and transporting
the carrier along `Shrink.linearEquiv A = Shrink.linearEquiv ℤ A.V`. -/
noncomputable def cochainEquiv (n : ℕ) :
    ((((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
          (inhomogeneousCochains (Rep.res H.subtype A))).X n)
      ≃ₗ[ℤ]
        (inhomogeneousCochains (Rep.res (modelSubgroup H).subtype (ModelRep A))).X n where
  toFun f := fun g₀ =>
    (Shrink.linearEquiv.{0} ℤ A.V).symm (f fun t => ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t))
  invFun F := fun g =>
    (Shrink.linearEquiv.{0} ℤ A.V) (F fun t => ((modelGroupEquiv Γ).subgroupMap H) (g t))
  map_add' f₁ f₂ := by
    funext g₀
    exact map_add (Shrink.linearEquiv.{0} ℤ A.V).symm _ _
  map_smul' r f := by
    funext g₀
    change (Shrink.linearEquiv.{0} ℤ A.V).symm (algebraMap ℤ k r •
        (f fun t => ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t)))
      = r • (Shrink.linearEquiv.{0} ℤ A.V).symm (f fun t =>
        ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t))
    rw [eq_intCast (algebraMap ℤ k) r, Int.cast_smul_eq_zsmul, map_zsmul]
  left_inv f := by
    funext g
    simp only [MulEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv F := by
    funext g₀
    simp only [MulEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
      ]

@[simp] lemma cochainEquiv_apply (n : ℕ) (f) (g₀) :
    cochainEquiv A H n f g₀ =
      (Shrink.linearEquiv.{0} ℤ A.V).symm (f fun t => ((modelGroupEquiv Γ).subgroupMap H).symm
        (g₀ t)) :=
  rfl

/-- The action of the restricted model representation, in applied form:
`(res H₀.subtype A₀).ρ g₀ z = φ⁻¹ (A.ρ (e⁻¹ ↑g₀) (φ z))`. -/
lemma res_ModelRep_ρ_apply (g₀ : ↥(modelSubgroup H)) (z : Shrink.{0} A.V) :
    (Rep.res (modelSubgroup H).subtype (ModelRep A)).ρ g₀ z
      = (Shrink.linearEquiv.{0} ℤ A.V).symm
          (A.ρ (Shrink.mulEquiv.{0} (α := Γ) (g₀ : Shrink.{0} Γ))
            ((Shrink.linearEquiv.{0} ℤ A.V) z)) := by
  rw [Rep.coe_res_obj_ρ', ModelRep_ρ]
  exact modelρ_apply A _ z

set_option backward.isDefEq.respectTransparency false in
/-- Raw commutation of the reindex `LinearEquiv` with the inhomogeneous-cochain
differential. -/
lemma cochainEquiv_comm_d (n : ℕ)
    (x : (inhomogeneousCochains (Rep.res H.subtype A)).X n) :
    cochainEquiv A H (n + 1) ((inhomogeneousCochains.d (Rep.res H.subtype A) n).hom x)
      = (inhomogeneousCochains.d (Rep.res (modelSubgroup H).subtype (ModelRep A)) n).hom
          (cochainEquiv A H n x) := by
  funext g₀
  rw [cochainEquiv_apply, inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply,
      map_add, map_sum]
  congr 1
  · -- ρ-term
    rw [cochainEquiv_apply, res_ModelRep_ρ_apply, LinearEquiv.apply_symm_apply,
        Rep.coe_res_obj_ρ']
    -- the two group elements `↑(e.subgroupMap H).symm (g₀ 0)` and `Shrink.mulEquiv Γ ↑(g₀ 0)`
    -- agree definitionally (see `coe_subgroupMap_symm`); the reindexed cochain arguments too
    rfl
  · -- sum term
    apply Finset.sum_congr rfl
    intro j _
    rw [cochainEquiv_apply,
        show (fun t => (((modelGroupEquiv Γ).subgroupMap H).symm
              ((Fin.contractNth j (· * ·) g₀) t)))
          = Fin.contractNth j (· * ·)
              (fun t => ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t)) from
          Fin.comp_contractNth (· * ·) (· * ·) (fun a b => map_mul _ a b) j g₀,
        show ((-1 : k) ^ ((j : ℕ) + 1)) • x (Fin.contractNth j (· * ·)
              (fun t => ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t)))
          = ((-1 : ℤ) ^ ((j : ℕ) + 1)) • x (Fin.contractNth j (· * ·)
              (fun t => ((modelGroupEquiv Γ).subgroupMap H).symm (g₀ t))) from by
          rw [← Int.cast_smul_eq_zsmul k]; norm_cast]
    exact map_zsmul _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable C (group cohomology).**  Two-way `IsZero` transfer of group
cohomology across the Type-0 `ℤ`-model, for every subgroup `H ≤ Γ` and degree
`n : ℕ`. -/
theorem isZero_groupCohomology_model_iff (n : ℕ) :
    IsZero (groupCohomology (Rep.res H.subtype A) n)
      ↔ IsZero (groupCohomology (Rep.res (modelSubgroup H).subtype (ModelRep A)) n) := by
  change IsZero ((inhomogeneousCochains (Rep.res H.subtype A)).homology n)
    ↔ IsZero ((inhomogeneousCochains (Rep.res (modelSubgroup H).subtype (ModelRep A))).homology n)
  rw [← isZero_homology_restrictScalars_iff (algebraMap ℤ k)
        (inhomogeneousCochains (Rep.res H.subtype A)) n]
  refine isZero_homology_iff_of_linearEquiv _ _ (fun i => cochainEquiv A H i) ?_ n
  intro i j x
  rcases eq_or_ne j (i + 1) with rfl | hne
  · rw [show ((((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (inhomogeneousCochains (Rep.res H.subtype A))).d i (i + 1))
          = (ModuleCat.restrictScalars (algebraMap ℤ k)).map
              ((inhomogeneousCochains (Rep.res H.subtype A)).d i (i + 1)) from rfl,
        inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    exact cochainEquiv_comm_d A H i x
  · have hrel : ¬ (ComplexShape.up ℕ).Rel i j := by
      rw [ComplexShape.up_Rel]; omega
    rw [HomologicalComplex.shape _ i j hrel, HomologicalComplex.shape _ i j hrel]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

end Cochain

end CFT.Foundations
