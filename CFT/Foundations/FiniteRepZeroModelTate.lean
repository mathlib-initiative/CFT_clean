/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.FiniteRepZeroModelCochain
import CFT.Foundations.Tate

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

/-!
# Foundations: cross-universe Tate-complex `LinearEquiv` and Tate-cohomology transfer
for the Type-0 `ℤ`-model (Deliverables B (Tate) + C (Tate) + final bundle)

Building on the Type-0 `ℤ`-model `CFT.Foundations.ModelRep` of a finite
`A : Rep k Γ` and the cochain `LinearEquiv`/group-cohomology transfer of
`FiniteRepZeroModelCochain.lean`, this module provides, for every subgroup
`H ≤ Γ` (`H₀ := H.map e`):

* `CFT.Foundations.chainEquiv` — the degreewise `ℤ`-`LinearEquiv` on the chain
  half (reindexing `(Fin n → ↥H) ≃ (Fin n → ↥H₀)` and applying the carrier
  equivalence `Shrink.linearEquiv ℤ A.V`), commuting with
  `groupHomology.inhomogeneousChains.d`;
* `CFT.Foundations.tateEquiv` — the degreewise `ℤ`-`LinearEquiv` between the
  (scalar-restricted) Tate complex of `Rep.res H.subtype A` and that of the model
  `Rep.res H₀.subtype A₀`, gluing `chainEquiv` (`i < 0`) and `cochainEquiv`
  (`i ≥ 0`) along the norm seam `Rep.tateNorm` (`i = -1 → 0`);
* `CFT.Foundations.isZero_tateCohomology_model_iff` — the two-way `IsZero`
  transfer of Tate cohomology across the model, in every degree `n : ℤ`;
* `CFT.Foundations.modelSubgroupOrderIso` — the order isomorphism
  `Subgroup Γ ≃o Subgroup Γ₀`, `H ↦ H.map e`;
* `CFT.Foundations.ModelTransfer` — the bundled model object packaging the
  Type-0 model together with both the group- and Tate-cohomology `IsZero`
  iffs, consumed by the assembly child `-1-1-3-3`.

Commutation of the norm seam follows because the norm `∑_{σ} σ • a` reindexes
along `e.subgroupMap : ↥H ≃* ↥H₀` (`Shrink.mulEquiv Γ ↑(e.subgroupMap h) = ↑h`),
so the `k → ℤ` and universe transfer combine as in the cochain case.

Deliverables B (Tate) + C (Tate) + final bundle of
`class-formations-un-residual-source-layer-cohtrivial-1-1-3-2`.
-/

open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology

namespace CFT.Foundations

universe u

section Tate

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ] (A : Rep k Γ) [Small.{0} A.V]
variable (H : Subgroup Γ)

-- A subgroup of a finite group is finite; `tateComplex`/`tateCohomology` need
-- `Fintype` instances on the subgroup carriers.  (Cf. `instFintypeSubgroup` in
-- `CompleteResolutionComparisonExplicit.lean`.)
noncomputable local instance instFintypeSubgroupTate : Fintype ↥H := Fintype.ofFinite _
noncomputable local instance instFintypeModelSubgroupTate :
    Fintype ↥(modelSubgroup H) := Fintype.ofFinite _

/-! ### The chain-half `LinearEquiv` -/

/-- The domain reindexing `(Fin n → ↥H) ≃ (Fin n → ↥H₀)`, applying the subgroup
isomorphism `e.subgroupMap` in each coordinate. -/
noncomputable abbrev chainReindex (n : ℕ) : (Fin n → ↥H) ≃ (Fin n → ↥(modelSubgroup H)) :=
  Equiv.piCongrRight fun _ => ((modelGroupEquiv Γ).subgroupMap H).toEquiv

/-- The chain-half carrier `AddEquiv`: reindex the `Finsupp` domain along
`e.subgroupMap` and transport values along `(Shrink.linearEquiv A).symm`. -/
noncomputable def chainCarrierEquiv (n : ℕ) :
    ((inhomogeneousChains (Rep.res H.subtype A)).X n)
      ≃+ ((inhomogeneousChains (Rep.res (modelSubgroup H).subtype (ModelRep A))).X n) :=
  (Finsupp.domCongr (chainReindex H n)).trans
    (Finsupp.mapRange.addEquiv
      (show A.V ≃+ (ModelRep A).V from (Shrink.linearEquiv.{0} ℤ A.V).symm.toAddEquiv))

lemma chainCarrierEquiv_single (n : ℕ) (g : Fin n → ↥H) (a : A.V) :
    chainCarrierEquiv A H n (Finsupp.single g a)
      = Finsupp.single (fun t => ((modelGroupEquiv Γ).subgroupMap H) (g t))
          (show (ModelRep A).V from (Shrink.linearEquiv.{0} ℤ A.V).symm a) := by
  rw [chainCarrierEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single]
  rfl

/-- **Deliverable B (Tate, chain half).**  The degreewise `ℤ`-`LinearEquiv` on the
chain half, between the scalar-restricted inhomogeneous chains of
`Rep.res H.subtype A` and the inhomogeneous chains of the model.  Every additive
equivalence between `ℤ`-modules is `ℤ`-linear (`AddEquiv.toIntLinearEquiv`), so no
scalar-restriction bookkeeping is needed at the carrier level. -/
noncomputable def chainEquiv (n : ℕ) :
    ((ModuleCat.restrictScalars (algebraMap ℤ k)).obj
        ((inhomogeneousChains (Rep.res H.subtype A)).X n))
      ≃ₗ[ℤ]
        (inhomogeneousChains (Rep.res (modelSubgroup H).subtype (ModelRep A))).X n :=
  (chainCarrierEquiv A H n).toIntLinearEquiv

lemma chainEquiv_single (n : ℕ) (g : Fin n → ↥H) (a : A.V) :
    chainEquiv A H n (Finsupp.single g a)
      = Finsupp.single (fun t => ((modelGroupEquiv Γ).subgroupMap H) (g t))
          ((Shrink.linearEquiv.{0} ℤ A.V).symm a) :=
  chainCarrierEquiv_single A H n g a

/-- The action of the restricted model representation on the chain carrier, in
applied form (same content as `res_ModelRep_ρ_apply`, restated for readability). -/
lemma res_ModelRep_ρ_apply' (g₀ : ↥(modelSubgroup H)) (z : Shrink.{0} A.V) :
    (Rep.res (modelSubgroup H).subtype (ModelRep A)).ρ g₀ z
      = (Shrink.linearEquiv.{0} ℤ A.V).symm
          (A.ρ (Shrink.mulEquiv.{0} (α := Γ) (g₀ : Shrink.{0} Γ))
            ((Shrink.linearEquiv.{0} ℤ A.V) z)) :=
  res_ModelRep_ρ_apply A H g₀ z

/-- Raw commutation of the chain reindex `AddEquiv` (`chainCarrierEquiv`, whose
coercion agrees with `chainEquiv`) with the inhomogeneous-chain differential
`inhomogeneousChains.d`.  Stated on the bare carriers to avoid the
restrict-scalars instance on the domain of `chainEquiv`. -/
lemma chainCarrierEquiv_comm_d (n : ℕ)
    (x : (inhomogeneousChains (Rep.res H.subtype A)).X (n + 1)) :
    chainCarrierEquiv A H n ((inhomogeneousChains.d (Rep.res H.subtype A) n).hom x)
      = (inhomogeneousChains.d (Rep.res (modelSubgroup H).subtype (ModelRep A)) n).hom
          (chainCarrierEquiv A H (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; exact (map_add _ _ _).symm
  | single g a =>
    rw [chainCarrierEquiv_single, inhomogeneousChains.d_single, map_add, map_sum,
      inhomogeneousChains.d_single]
    congr 1
    · -- ρ-term
      rw [chainCarrierEquiv_single]
      congr 1
      -- the value: transport `ρ (g 0)⁻¹` through the carrier equiv and the model action
      change (Shrink.linearEquiv.{0} ℤ A.V).symm _ = _
      rw [res_ModelRep_ρ_apply, LinearEquiv.apply_symm_apply, Rep.coe_res_obj_ρ']
      -- the group elements `↑(g 0)⁻¹` and `Shrink.mulEquiv Γ ↑(e.subgroupMap (g 0))⁻¹` agree
      congr 3
      simp only [InvMemClass.coe_inv, MulEquiv.coe_subgroupMap_apply, map_inv,
        Subgroup.coe_subtype, MulEquiv.apply_symm_apply]
    · -- sum term
      apply Finset.sum_congr rfl
      intro j _
      -- rewrite the `(-1 : k)^{j+1}` scalar on the source into a `ℤ`-scalar
      rw [Finsupp.smul_single, show ((-1 : k) ^ ((j : ℕ) + 1)) • a
            = ((-1 : ℤ) ^ ((j : ℕ) + 1)) • a from by
          rw [← Int.cast_smul_eq_zsmul k]; norm_cast, ← Finsupp.smul_single,
        map_zsmul, chainCarrierEquiv_single]
      congr 2
      -- the reindexed `contractNth` argument transports along the monoid hom
      change (⇑((modelGroupEquiv Γ).subgroupMap H)) ∘ (Fin.contractNth j (· * ·) g)
         = Fin.contractNth j (· * ·) ((⇑((modelGroupEquiv Γ).subgroupMap H)) ∘ g)
      exact Fin.comp_contractNth (· * ·) (· * ·)
        (fun x y => map_mul ((modelGroupEquiv Γ).subgroupMap H) x y) j g

/-! ### The norm-seam commutation -/

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise norm-reindexing identity underlying the seam commutation:
`φ.symm (norm_src a) = norm_mod (φ.symm a)`, where the norm `∑_σ σ • a` reindexes
over `↥H₀` back to `↥H` along `e.subgroupMap : ↥H ≃* ↥H₀`. -/
lemma norm_comm (a : A.V) :
    (Shrink.linearEquiv.{0} ℤ A.V).symm ((Rep.res H.subtype A).ρ.norm a)
      = (Rep.res (modelSubgroup H).subtype (ModelRep A)).ρ.norm
        ((Shrink.linearEquiv.{0} ℤ A.V).symm a) := by
  rw [Representation.norm, Representation.norm, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  -- reindex the sum over `↥H₀` back to `↥H` along `e.subgroupMap`
  rw [← Equiv.sum_comp ((modelGroupEquiv Γ).subgroupMap H).toEquiv
      (fun h₀ => (Rep.res (modelSubgroup H).subtype (ModelRep A)).ρ h₀
        ((Shrink.linearEquiv.{0} ℤ A.V).symm a))]
  apply Finset.sum_congr rfl
  intro h _
  rw [res_ModelRep_ρ_apply', LinearEquiv.apply_symm_apply, Rep.coe_res_obj_ρ']
  congr 3
  exact (MulEquiv.apply_symm_apply (Shrink.mulEquiv.{0} (α := Γ)) (H.subtype h)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Commutation of the reindex `LinearEquiv`s with the Tate norm seam
`Rep.tateNorm` (the connecting differential of the Tate complex at `-1 → 0`). -/
lemma tateNorm_comm (x : (inhomogeneousChains (Rep.res H.subtype A)).X 0) :
    cochainEquiv A H 0 ((Rep.tateNorm (Rep.res H.subtype A)).hom x)
      = (Rep.tateNorm (Rep.res (modelSubgroup H).subtype (ModelRep A))).hom
          (chainCarrierEquiv A H 0 x) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero _).symm
  | add p q hp hq =>
    rw [map_add]
    erw [map_add]
    rw [map_add, map_add, hp, hq]
  | single g a =>
    funext g₀
    rw [Rep.tateNorm_eq, Rep.tateNorm_eq, chainCarrierEquiv_single, cochainEquiv_apply]
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_single, LinearMap.pi_apply]
    exact norm_comm A H a

/-! ### The Tate-complex `LinearEquiv` -/

/-- **Deliverable B (Tate).**  The degreewise `ℤ`-`LinearEquiv` between the
scalar-restricted Tate complex of `Rep.res H.subtype A` and the Tate complex of
the model, gluing `chainEquiv` (degrees `< 0`) and `cochainEquiv` (degrees `≥ 0`)
along the norm seam. -/
noncomputable def tateEquiv (i : ℤ) :
    ((((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).X i)
      ≃ₗ[ℤ]
        (tateComplex (Rep.res (modelSubgroup H).subtype (ModelRep A))).X i :=
  match i with
  | Int.ofNat n => cochainEquiv A H n
  | Int.negSucc n => chainEquiv A H n

/-! ### The Tate-cohomology `IsZero` transfer -/

set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable C (Tate).**  Two-way `IsZero` transfer of Tate cohomology across
the Type-0 `ℤ`-model, for every subgroup `H ≤ Γ` and degree `n : ℤ`. -/
theorem isZero_tateCohomology_model_iff (n : ℤ) :
    IsZero (tateCohomology (Rep.res H.subtype A) n)
      ↔ IsZero (tateCohomology (Rep.res (modelSubgroup H).subtype (ModelRep A)) n) := by
  change IsZero ((tateComplex (Rep.res H.subtype A)).homology n)
    ↔ IsZero ((tateComplex (Rep.res (modelSubgroup H).subtype (ModelRep A))).homology n)
  rw [← isZero_homology_restrictScalars_iff (algebraMap ℤ k)
        (tateComplex (Rep.res H.subtype A)) n]
  refine isZero_homology_iff_of_linearEquiv _ _ (fun i => tateEquiv A H i) ?_ n
  intro i j x
  -- abbreviations for the two complexes' differentials as `restrictScalars`-mapped / raw maps
  have hCd : ∀ p q : ℤ, (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).d p q
      = (ModuleCat.restrictScalars (algebraMap ℤ k)).map
          ((tateComplex (Rep.res H.subtype A)).d p q) := fun _ _ => rfl
  by_cases hrel : (ComplexShape.up ℤ).Rel i j
  · -- `j = i + 1`
    rw [ComplexShape.up_Rel] at hrel
    subst hrel
    obtain (m | m) := i
    · -- `i = m ≥ 0`: cochain differential
      have hd : (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).d
              (Int.ofNat m) (Int.ofNat m + 1)
            = (ModuleCat.restrictScalars (algebraMap ℤ k)).map
                (inhomogeneousCochains.d (Rep.res H.subtype A) m) := by
        have hsrc : (tateComplex (Rep.res H.subtype A)).d (Int.ofNat m) (Int.ofNat m + 1)
            = inhomogeneousCochains.d (Rep.res H.subtype A) m := by
          simp only [Int.ofNat_eq_natCast, tateComplex_d_ofNat, CochainComplex.of_d]
        rw [hCd]; exact congrArg _ hsrc
      have hd₀ : (tateComplex (Rep.res (modelSubgroup H).subtype (ModelRep A))).d
              (Int.ofNat m) (Int.ofNat m + 1)
            = (inhomogeneousCochains.d (Rep.res (modelSubgroup H).subtype (ModelRep A)) m) := by
        simp only [Int.ofNat_eq_natCast, tateComplex_d_ofNat, CochainComplex.of_d]
      rw [hd, hd₀]
      exact cochainEquiv_comm_d A H m x
    · obtain (_ | m) := m
      · -- `i = -1`, `j = 0`: the norm seam.  The connecting differential
        -- `d (negSucc 0) (negSucc 0 + 1) = tateNorm` holds definitionally.
        rw [hCd]
        exact tateNorm_comm A H x
      · -- `i = -(m+2)`, `j = -(m+1)`: chain differential
        have hd : (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).d
                (Int.negSucc (m + 1)) (Int.negSucc (m + 1) + 1)
              = (ModuleCat.restrictScalars (algebraMap ℤ k)).map
                  (inhomogeneousChains.d (Rep.res H.subtype A) m) := by
          -- `negSucc (m+1) = -(m+2)` and `negSucc (m+1) + 1 = -(m+1)` definitionally
          have hsrc : (tateComplex (Rep.res H.subtype A)).d (-((m : ℤ) + 2)) (-((m : ℤ) + 1))
              = inhomogeneousChains.d (Rep.res H.subtype A) m := by
            simp only [tateComplex_d_neg, ChainComplex.of_d]
          change (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).d
                (-((m : ℤ) + 2)) (-((m : ℤ) + 1)) = _
          rw [hCd]; exact congrArg _ hsrc
        have hd₀ : (tateComplex (Rep.res (modelSubgroup H).subtype (ModelRep A))).d
                (Int.negSucc (m + 1)) (Int.negSucc (m + 1) + 1)
              = (inhomogeneousChains.d (Rep.res (modelSubgroup H).subtype (ModelRep A)) m) := by
          change (tateComplex (Rep.res (modelSubgroup H).subtype (ModelRep A))).d
                (-((m : ℤ) + 2)) (-((m : ℤ) + 1)) = _
          simp only [tateComplex_d_neg, ChainComplex.of_d]
        rw [hd, hd₀]
        exact chainCarrierEquiv_comm_d A H m x
  · -- not adjacent: both differentials vanish
    rw [HomologicalComplex.shape _ i j hrel,
      HomologicalComplex.shape _ i j hrel]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-! ### The subgroup order-isomorphism and the bundled model object -/

/-- The order isomorphism `Subgroup Γ ≃o Subgroup Γ₀` induced by the model group
isomorphism `e`, sending `H ↦ H.map e = modelSubgroup H`. -/
noncomputable abbrev modelSubgroupOrderIso : Subgroup Γ ≃o Subgroup (Shrink.{0} Γ) :=
  MulEquiv.mapSubgroup (modelGroupEquiv Γ)

lemma modelSubgroupOrderIso_apply (H : Subgroup Γ) :
    modelSubgroupOrderIso (Γ := Γ) H = modelSubgroup H := rfl

end Tate

section Bundle

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ] (A : Rep k Γ) [Small.{0} A.V]

noncomputable local instance instFintypeSubgroupTate' (H : Subgroup Γ) : Fintype ↥H :=
  Fintype.ofFinite _
noncomputable local instance instFintypeModelSubgroupTate' (H : Subgroup Γ) :
    Fintype ↥(modelSubgroup H) := Fintype.ofFinite _

/-- **Final bundle.**  The Type-0 `ℤ`-model of a finite `A : Rep k Γ` (its group is
`Γ₀ = Shrink.{0} Γ` with `e = modelGroupEquiv Γ : Γ ≃* Γ₀` and
`A₀ = ModelRep A : Rep ℤ Γ₀`) packaged with the subgroup order-isomorphism
`H ↦ H.map e` and both the group- and Tate-cohomology `IsZero` transfer iffs
across all subgroups.  Consumed directly by the assembly child `-1-1-3-3`. -/
structure ModelTransfer where
  /-- The subgroup order-isomorphism `Subgroup Γ ≃o Subgroup Γ₀`, `H ↦ H.map e`. -/
  subgroupIso : Subgroup Γ ≃o Subgroup (Shrink.{0} Γ)
  /-- The order-iso sends `H` to the model subgroup `H.map e`. -/
  subgroupIso_apply : ∀ H : Subgroup Γ, subgroupIso H = modelSubgroup H
  /-- Two-way group-cohomology `IsZero` transfer over all subgroups and degrees. -/
  groupCohomology_iff : ∀ (H : Subgroup Γ) (n : ℕ),
    IsZero (groupCohomology (Rep.res H.subtype A) n)
      ↔ IsZero (groupCohomology (Rep.res (modelSubgroup H).subtype (ModelRep A)) n)
  /-- Two-way Tate-cohomology `IsZero` transfer over all subgroups and degrees. -/
  tateCohomology_iff : ∀ (H : Subgroup Γ) (n : ℤ),
    IsZero (tateCohomology (Rep.res H.subtype A) n)
      ↔ IsZero (tateCohomology (Rep.res (modelSubgroup H).subtype (ModelRep A)) n)

/-- The canonical `ModelTransfer` object built from the Type-0 model
`Shrink.{0} Γ`, `modelGroupEquiv Γ`, `ModelRep A`, assembling all the transfer
results of this module. -/
noncomputable def modelTransfer : ModelTransfer A where
  subgroupIso := modelSubgroupOrderIso
  subgroupIso_apply _ := rfl
  groupCohomology_iff H n := isZero_groupCohomology_model_iff A H n
  tateCohomology_iff H n := isZero_tateCohomology_model_iff A H n

end Bundle

end CFT.Foundations
