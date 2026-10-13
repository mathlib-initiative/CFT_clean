/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.FiniteRepZeroModelCochain

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate


/-!
# Foundations: cross-universe Tate-complex `LinearEquiv` and Tate-cohomology transfer
for the Type-0 `ℤ`-model (Deliverables B (Tate) + C (Tate) + final bundle)

Building on the Type-0 `ℤ`-model `TateCohomology.ModelRep` of a finite
`A : Rep k Γ` and the cochain `LinearEquiv`/group-cohomology transfer of
`FiniteRepZeroModelCochain.lean`, this module provides, for every subgroup
`H ≤ Γ` (`H₀ := H.map e`):

* `TateCohomology.chainEquiv` — the degreewise `ℤ`-`LinearEquiv` on the chain
  half (reindexing `(Fin n → ↥H) ≃ (Fin n → ↥H₀)` and applying the carrier
  equivalence `Shrink.linearEquiv ℤ A.V`), commuting with
  `groupHomology.inhomogeneousChains.d`;
* `TateCohomology.tateEquiv` — the degreewise `ℤ`-`LinearEquiv` between the
  (scalar-restricted) Tate complex of `Rep.res H.subtype A` and that of the model
  `Rep.res H₀.subtype A₀`, gluing `chainEquiv` (`i < 0`) and `cochainEquiv`
  (`i ≥ 0`) along the norm seam `Rep.tateNorm` (`i = -1 → 0`);
* `TateCohomology.isZero_tateCohomology_model_iff` — the two-way `IsZero`
  transfer of Tate cohomology across the model, in every degree `n : ℤ`;
* `TateCohomology.modelSubgroupOrderIso` — the order isomorphism
  `Subgroup Γ ≃o Subgroup Γ₀`, `H ↦ H.map e`;
* `TateCohomology.ModelTransfer` — the bundled model object packaging the
  Type-0 model together with both the group- and Tate-cohomology `IsZero`
  iffs, consumed by the assembly child `-1-1-3-3`.

Commutation of the norm seam follows because the norm `∑_{σ} σ • a` reindexes
along `e.subgroupMap : ↥H ≃* ↥H₀` (`Shrink.mulEquiv Γ ↑(e.subgroupMap h) = ↑h`),
so the `k → ℤ` and universe transfer combine as in the cochain case.

Deliverables B (Tate) + C (Tate) + final bundle of
`class-formations-un-residual-source-layer-cohtrivial-1-1-3-2`.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
-- `tateComplex` is assembled with `CochainComplex.ConnectData`; unfolding it at implicit
-- transparency lets its `Int.negSucc`-indexed differentials meet the chain-level ones.
attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex
  CochainComplex.ConnectData.X

open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology

namespace TateCohomology

universe u

section Tate

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ] (A : Rep k Γ) [Small.{0} A.V]
variable (H : Subgroup Γ)

-- A subgroup of a finite group is finite; `tateComplex`/`tateCohomology` need
-- `Fintype` instances on the subgroup carriers.  (Cf. `instFintypeSubgroup` in
-- `CompleteResolutionComparisonExplicit.lean`.)
noncomputable local instance instFintypeSubgroupTate : Fintype ↥H := Fintype.ofFinite _
attribute [local instance] Fintype.ofFinite in
noncomputable local instance instFintypeModelSubgroupTate :
    Fintype ↥(modelSubgroup H) := Fintype.ofFinite _

/-! ### The chain-half `LinearEquiv` -/

attribute [local instance] Fintype.ofFinite in
/-- The domain reindexing `(Fin n → ↥H) ≃ (Fin n → ↥H₀)`, applying the subgroup
isomorphism `e.subgroupMap` in each coordinate. -/
noncomputable abbrev chainReindex (n : ℕ) : (Fin n → ↥H) ≃ (Fin n → ↥(modelSubgroup H)) :=
  Equiv.piCongrRight fun _ => ((modelGroupEquiv Γ).subgroupMap H).toEquiv

attribute [local instance] Fintype.ofFinite in
/-- The chain-half carrier `AddEquiv`: reindex the `Finsupp` domain along
`e.subgroupMap` and transport values along `(Shrink.linearEquiv A).symm`. -/
noncomputable def chainCarrierEquiv (n : ℕ) :
    ((inhomogeneousChains (Rep.res H.subtype A)).X n)
      ≃+ ((inhomogeneousChains (Rep.res (modelSubgroup H).subtype (ModelRep A))).X n) :=
  (Finsupp.domCongr (chainReindex H n)).trans
    (Finsupp.mapRange.addEquiv
      (show A.V ≃+ (ModelRep A).V from (Shrink.linearEquiv.{0} ℤ A.V).symm.toAddEquiv))

attribute [local instance] Fintype.ofFinite in
lemma chainCarrierEquiv_single (n : ℕ) (g : Fin n → ↥H) (a : A.V) :
    chainCarrierEquiv A H n (Finsupp.single g a)
      = Finsupp.single (fun t => ((modelGroupEquiv Γ).subgroupMap H) (g t))
          (show (ModelRep A).V from (Shrink.linearEquiv.{0} ℤ A.V).symm a) := by
  rw [chainCarrierEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single]
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **Deliverable B (Tate, chain half).**  The degreewise `ℤ`-`LinearEquiv` on the
chain half, between the scalar-restricted inhomogeneous chains of
`Rep.res H.subtype A` and the inhomogeneous chains of the model.  Every additive
equivalence between `ℤ`-modules is `ℤ`-linear (`AddEquiv.toIntLinearEquiv`), so no
scalar-restriction bookkeeping is needed at the carrier level.  Tagged
`@[implicit_reducible]`: it is the relabel `(chainCarrierEquiv A H n).toIntLinearEquiv`. -/
@[implicit_reducible]
noncomputable def chainEquiv (n : ℕ) :
    ((ModuleCat.restrictScalars (algebraMap ℤ k)).obj
        ((inhomogeneousChains (Rep.res H.subtype A)).X n))
      ≃ₗ[ℤ]
        (inhomogeneousChains (Rep.res (modelSubgroup H).subtype (ModelRep A))).X n :=
  (chainCarrierEquiv A H n).toIntLinearEquiv

attribute [local instance] Fintype.ofFinite in
lemma chainEquiv_single (n : ℕ) (g : Fin n → ↥H) (a : A.V) :
    chainEquiv A H n (Finsupp.single g a)
      = Finsupp.single (fun t => ((modelGroupEquiv Γ).subgroupMap H) (g t))
          ((Shrink.linearEquiv.{0} ℤ A.V).symm a) :=
  chainCarrierEquiv_single A H n g a

attribute [local instance] Fintype.ofFinite in
/-- The action of the restricted model representation on the chain carrier, in
applied form (same content as `res_ModelRep_ρ_apply`, restated for readability). -/
lemma res_ModelRep_ρ_apply' (g₀ : ↥(modelSubgroup H)) (z : Shrink.{0} A.V) :
    (Rep.res (modelSubgroup H).subtype (ModelRep A)).ρ g₀ z
      = (Shrink.linearEquiv.{0} ℤ A.V).symm
          (A.ρ (Shrink.mulEquiv.{0} (α := Γ) (g₀ : Shrink.{0} Γ))
            ((Shrink.linearEquiv.{0} ℤ A.V) z)) :=
  res_ModelRep_ρ_apply A H g₀ z

attribute [local instance] Fintype.ofFinite in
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
      exact Fin.comp_contractNth (· * ·) (· * ·)
        (fun x y => map_mul ((modelGroupEquiv Γ).subgroupMap H) x y) j g

/-! ### The norm-seam commutation -/

attribute [local instance] Fintype.ofFinite in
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
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.coe_subgroupMap_apply,
    MulEquiv.apply_symm_apply, Subgroup.subtype_apply]

attribute [local instance] Fintype.ofFinite in
/-- `cochainEquiv_apply` with the argument at the unrestricted carrier
`(inhomogeneousCochains (Rep.res H.subtype A)).X n` (the codomain spelling of
`Rep.tateNorm`), so that it rewrites goals whose argument is not displayed through
`ModuleCat.restrictScalars`. -/
lemma cochainEquiv_apply_of_X (n : ℕ) (f : (inhomogeneousCochains (Rep.res H.subtype A)).X n)
    (g₀ : Fin n → ↥(modelSubgroup H)) :
    cochainEquiv A H n f g₀ =
      (Shrink.linearEquiv.{0} ℤ A.V).symm (f fun t => ((modelGroupEquiv Γ).subgroupMap H).symm
        (g₀ t)) :=
  cochainEquiv_apply A H n f g₀

attribute [local instance] Fintype.ofFinite in
/-- Commutation of the reindex `LinearEquiv`s with the Tate norm seam
`Rep.tateNorm` (the connecting differential of the Tate complex at `-1 → 0`). -/
lemma tateNorm_comm (x : (inhomogeneousChains (Rep.res H.subtype A)).X 0) :
    cochainEquiv A H 0 ((Rep.tateNorm (Rep.res H.subtype A)).hom x)
      = (Rep.tateNorm (Rep.res (modelSubgroup H).subtype (ModelRep A))).hom
          (chainCarrierEquiv A H 0 x) := by
  funext g₀
  rw [cochainEquiv_apply_of_X]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, Pi.add_apply, map_add, map_add, Pi.add_apply, hp, hq]
  | single g a =>
    rw [Rep.tateNorm_eq, Rep.tateNorm_eq, chainCarrierEquiv_single, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.pi_apply,
      LinearMap.pi_apply]
    exact norm_comm A H a

/-! ### The Tate-complex `LinearEquiv` -/

attribute [local instance] Fintype.ofFinite in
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

attribute [local instance] Fintype.ofFinite in
/-- `tateEquiv` in nonnegative degrees is `cochainEquiv`. -/
lemma tateEquiv_ofNat_apply (n : ℕ)
    (x : (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).X (Int.ofNat n)) :
    tateEquiv A H (Int.ofNat n) x = cochainEquiv A H n x := by
  rw [tateEquiv]

/-- `tateEquiv` in negative degrees is `chainEquiv`. -/
lemma tateEquiv_negSucc_apply (n : ℕ)
    (x : (((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (tateComplex (Rep.res H.subtype A))).X (Int.negSucc n)) :
    tateEquiv A H (Int.negSucc n) x = chainEquiv A H n x := by
  rw [tateEquiv]

/-! ### The Tate-cohomology `IsZero` transfer -/

/-- The Tate differential `d n (n + 1)` in the `Int.ofNat` spelling produced by case analysis
on the degree is the inhomogeneous-cochain differential. -/
lemma tateComplex_d_ofNat_add_one {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (M : Rep R G) (m : ℕ) :
    (tateComplex M).d (Int.ofNat m) (Int.ofNat m + 1) = inhomogeneousCochains.d M m := by
  simp only [Int.ofNat_eq_natCast, tateComplex_d_ofNat, CochainComplex.of_d]

/-- The Tate differential `d (-(m+2)) (-(m+1))` in the `Int.negSucc` spelling produced by case
analysis on the degree is the inhomogeneous-chain differential. -/
lemma tateComplex_d_negSucc_add_one {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (M : Rep R G) (m : ℕ) :
    (tateComplex M).d (Int.negSucc (m + 1)) (Int.negSucc (m + 1) + 1)
      = inhomogeneousChains.d M m := by
  change (tateComplex M).d (-((m : ℤ) + 2)) (-((m : ℤ) + 1)) = _
  simp only [tateComplex_d_neg, ChainComplex.of_d]

attribute [local instance] Fintype.ofFinite in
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
      have e (y) : tateEquiv A H (Int.ofNat m + 1) y = cochainEquiv A H (m + 1) y :=
        tateEquiv_ofNat_apply A H (m + 1) y
      rw [tateEquiv_ofNat_apply, e, hCd, tateComplex_d_ofNat_add_one,
        tateComplex_d_ofNat_add_one]
      exact cochainEquiv_comm_d A H m x
    · obtain (_ | m) := m
      · -- `i = -1`, `j = 0`: the norm seam.  The connecting differential
        -- `d (negSucc 0) (negSucc 0 + 1) = tateNorm` holds definitionally.
        have e (y) : tateEquiv A H (Int.negSucc 0 + 1) y = cochainEquiv A H 0 y :=
          tateEquiv_ofNat_apply A H 0 y
        rw [tateEquiv_negSucc_apply, e, hCd]
        exact tateNorm_comm A H x
      · -- `i = -(m+2)`, `j = -(m+1)`: chain differential
        have e (y) : tateEquiv A H (Int.negSucc (m + 1) + 1) y = chainEquiv A H m y :=
          tateEquiv_negSucc_apply A H m y
        rw [tateEquiv_negSucc_apply, e, hCd, tateComplex_d_negSucc_add_one,
          tateComplex_d_negSucc_add_one]
        exact chainCarrierEquiv_comm_d A H m x
  · -- not adjacent: both differentials vanish
    rw [HomologicalComplex.shape _ i j hrel,
      HomologicalComplex.shape _ i j hrel]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-! ### The subgroup order-isomorphism and the bundled model object -/

attribute [local instance] Fintype.ofFinite in
/-- The order isomorphism `Subgroup Γ ≃o Subgroup Γ₀` induced by the model group
isomorphism `e`, sending `H ↦ H.map e = modelSubgroup H`. -/
noncomputable abbrev modelSubgroupOrderIso : Subgroup Γ ≃o Subgroup (Shrink.{0} Γ) :=
  MulEquiv.mapSubgroup (modelGroupEquiv Γ)

attribute [local instance] Fintype.ofFinite in
lemma modelSubgroupOrderIso_apply (H : Subgroup Γ) :
    modelSubgroupOrderIso (Γ := Γ) H = modelSubgroup H := rfl

end Tate

section Bundle

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ] (A : Rep k Γ) [Small.{0} A.V]

noncomputable local instance instFintypeSubgroupTate' (H : Subgroup Γ) : Fintype ↥H :=
  Fintype.ofFinite _
attribute [local instance] Fintype.ofFinite in
noncomputable local instance instFintypeModelSubgroupTate' (H : Subgroup Γ) :
    Fintype ↥(modelSubgroup H) := Fintype.ofFinite _

attribute [local instance] Fintype.ofFinite in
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

attribute [local instance] Fintype.ofFinite in
/-- The canonical `ModelTransfer` object built from the Type-0 model
`Shrink.{0} Γ`, `modelGroupEquiv Γ`, `ModelRep A`, assembling all the transfer
results of this module. -/
noncomputable def modelTransfer : ModelTransfer A where
  subgroupIso := modelSubgroupOrderIso
  subgroupIso_apply _ := rfl
  groupCohomology_iff H n := isZero_groupCohomology_model_iff A H n
  tateCohomology_iff H n := isZero_tateCohomology_model_iff A H n

end Bundle

end TateCohomology
