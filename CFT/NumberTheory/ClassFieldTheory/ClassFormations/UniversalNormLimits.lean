/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Group.Basic
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvariantsCompact


/-!
# Part 9: degree `(-1)` universal-norm limits and level-compact identifications

This module completes the base layer of Part 9 (`\label{cf:universal-norms}`,
`\label{cf:universal-norms-lc}`) begun in `CFT/ClassFormations/UniversalNorms.lean`
(which delivered the finite-layer norm images/kernels/augmentation submodules and
`N_G C = ⋂_U N_{G/U}C^U`). It adds the pieces that need the *norm-transition*
inverse limits:

* a general inverse limit `AddInvLim` of an inverse system of additive commutative
  groups with `AddMonoidHom` transition maps (the repo's
  `ContinuousCohomology.invLim` only handles *inclusion* transitions);
* the **norm transition maps** `N_{U/V} : C^V → C^U` for `V ⊆ U`
  (`layerNormTransition`), a finite sum of the action `σ·(-)` over `U/V`, realised
  as `Representation.norm` of the residual `U/V`-representation on `C^V`;
* the degree-`(-1)` limits
  `𝔫_G C = varprojlim_U {}_{N_{G/U}}C^U` (`negOneLimit`) and
  `I_G C = varprojlim_U I_{G/U}C^U` (`augLimit`), both along the norm transitions;
* the `cf:universal-norms-lc` identifications for level-compact `C`
  (`tateZero_iso_quot`, `tateNegOne_iso_quot`, `universalNorms_limit_surjective`),
  proofs deferred to `class-formations-6`.

## Reuse

`skeleton.md` tags `cf:universal-norms` as `build`. The general inverse limit is
greenfield (it is the `AddMonoidHom`-transition analogue of
`ContinuousCohomology.invLim`); the norm transition reuses
`Representation.norm` (`Mathlib/RepresentationTheory/Basic.lean`) of the residual
`U/V`-representation obtained by restricting `Rep.quotientToInvariants A V` along the inclusion
`U/V ↪ G/V`.
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

/-! ## A general inverse limit with `AddMonoidHom` transitions -/

section AddInvLim

variable {ι : Type*} [Preorder ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]

/-- The inverse limit of an inverse system `M : ι → Type` of additive commutative
groups over a preorder `ι`, with `AddMonoidHom` transition maps `f h : M j →+ M i`
for `i ≤ j`: the additive subgroup of the product `∀ i, M i` of families `x` that
are *coherent*, i.e. `f h (x j) = x i` whenever `i ≤ j`.

Unlike `ContinuousCohomology.invLim` (which only models limits along the
inclusion transitions `B_j ⊆ B_i`), the transition maps here are arbitrary
`AddMonoidHom`s — as needed for the degree-`(-1)` universal-norm limits, whose
transitions are the *norms* `N_{U/V}`, not inclusions. -/
-- blueprint.tex cf:universal-norms (`varprojlim_U` along the norms `N_{U/V}`)
def AddInvLim (f : ∀ ⦃i j : ι⦄, i ≤ j → (M j →+ M i)) : AddSubgroup (∀ i, M i) where
  carrier := {x | ∀ ⦃i j : ι⦄ (h : i ≤ j), f h (x j) = x i}
  zero_mem' := by intro i j h; simp
  add_mem' := by
    intro x y hx hy i j h
    simp only [Pi.add_apply, map_add, hx h, hy h]
  neg_mem' := by
    intro x hx i j h
    simp only [Pi.neg_apply, map_neg, hx h]

@[simp]
theorem mem_AddInvLim {f : ∀ ⦃i j : ι⦄, i ≤ j → (M j →+ M i)} {x : ∀ i, M i} :
    x ∈ AddInvLim f ↔ ∀ ⦃i j : ι⦄ (h : i ≤ j), f h (x j) = x i :=
  Iff.rfl

end AddInvLim

/-! ## Norm transition maps `N_{U/V} : C^V → C^U` -/

section NormTransition

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- `(V.subgroupOf U)` is normal in `U` for `V` open normal in `G`, hence the
quotient `U ⧸ (V.subgroupOf U)` is a group. -/
instance normalSubgroupOf (V U : OpenNormalSubgroup G) :
    (V.toSubgroup.subgroupOf U.toSubgroup).Normal :=
  Subgroup.normal_subgroupOf

/-- The finite quotient `U ⧸ V ≅ U/(V ∩ U)`, the deck group of the finite layer
`C^V → C^U`. -/
noncomputable instance fintypeQuotSubgroupOf (V U : OpenNormalSubgroup G) :
    Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) := by
  haveI : Finite (G ⧸ V.toSubgroup) := inferInstance
  haveI : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (V.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex := inferInstance
  exact Fintype.ofFinite _

-- Transparent wrapper (`QuotientGroup.map` of the inclusion): tagged so the norm expansions
-- see through it at `.implicit` (port standard rule 2).
/-- The group homomorphism `U ⧸ V → G ⧸ V` induced by the inclusion `U ↪ G`
(injective; realises `U/V` as a subgroup of `G/V`). -/
@[implicit_reducible]
noncomputable def quotInclHom (V U : OpenNormalSubgroup G) :
    (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) →* (G ⧸ V.toSubgroup) :=
  QuotientGroup.map (V.toSubgroup.subgroupOf U.toSubgroup) V.toSubgroup
    U.toSubgroup.subtype (le_of_eq rfl)

-- Transparent wrapper (`ρ.comp quotInclHom`), tagged for the same reason.
/-- The residual `U/V`-representation on `C^V = Rep.quotientToInvariants A V`, obtained by
restricting the `G/V`-representation `Rep.quotientToInvariants A V` along `U/V ↪ G/V`. Its
`Representation.norm` is the norm `N_{U/V}`. -/
@[implicit_reducible]
noncomputable def resQuotRep (A : Rep k G) (V U : OpenNormalSubgroup G) :
    Representation k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
      (Rep.quotientToInvariants A V.toSubgroup) :=
  (Rep.quotientToInvariants A V.toSubgroup).ρ.comp (quotInclHom V U)

-- `h : V ≤ U` is kept for `port-source`'s signature (rule 5): it records the tower the map
-- belongs to, but the construction (the norm of the residual `U/V`-action) does not use it.
set_option linter.unusedVariables false in
/-- The **norm transition map** `N_{U/V} : C^V → C^U` for `V ⊆ U`
(`h : V ≤ U`), the finite sum `a ↦ ∑_{σ ∈ U/V} σ·a` of the action over the deck
group `U/V`. Realised as `Representation.norm` of the residual
`U/V`-representation on `C^V`; its image is `U`-invariant, so it lands in `C^U`. -/
-- blueprint.tex cf:universal-norms (transition maps induced by the norms `N_{U/V}`)
noncomputable def layerNormTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    Rep.quotientToInvariants A V.toSubgroup →ₗ[k] Rep.quotientToInvariants A U.toSubgroup where
  toFun a := ⟨((Representation.norm (resQuotRep A V U)) a : A), by
    rw [Representation.mem_invariants]
    rintro ⟨s, hs⟩
    have hnorm := Representation.self_norm_apply (resQuotRep A V U)
      (QuotientGroup.mk (⟨s, hs⟩ : U.toSubgroup)) a
    exact congrArg (Subtype.val) hnorm⟩
  map_add' a b := Subtype.ext (by
    simp only [map_add, Submodule.coe_add])
  map_smul' m a := Subtype.ext (by
    simp only [map_smul, SetLike.val_smul, RingHom.id_apply])

@[simp]
theorem layerNormTransition_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (a : Rep.quotientToInvariants A V.toSubgroup) :
    ((layerNormTransition (A := A) h a : Rep.quotientToInvariants A U.toSubgroup) : A) =
      ((Representation.norm (resQuotRep A V U)) a : A) :=
  rfl

end NormTransition

/-! ## The degree `(-1)` universal-norm limits `𝔫_G C`, `I_G C` -/

section NegLimits

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (A : Rep k G)

/-- The inverse limit of the finite layers `C^U = Rep.quotientToInvariants A U` along the norm
transition maps `N_{U/V}`, indexed by `OpenNormalSubgroup G` ordered by *reverse*
inclusion (`OpenNormalSubgroup G`ᵒᵈ, so `U ≤ V` in the dual means `V ⊆ U`). The
degree-`(-1)` universal-norm limits are the sub-limits of coherent families all of
whose components lie in the norm kernels / augmentation submodules. -/
-- blueprint.tex cf:universal-norms (`varprojlim_U C^U` along `N_{U/V}`)
noncomputable def layerNormLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) :=
  AddInvLim
    (M := fun U : (OpenNormalSubgroup G)ᵒᵈ =>
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup)
    (fun _i _j h =>
      (layerNormTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom)

/-- Membership in the norm inverse limit `layerNormLimit A`: coherence along the norm
transitions. The intended unfolding point of `layerNormLimit` (with `mem_AddInvLim`). -/
theorem mem_layerNormLimit {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup} :
    x ∈ layerNormLimit A ↔ ∀ ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (h : i ≤ j),
      layerNormTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h) (x j) = x i :=
  Iff.rfl

/-- The `Submodule k` refinement of the norm limit `layerNormLimit A`:
its underlying set is defeq to `layerNormLimit A`, now carrying its native
`k`-module structure (the norm transitions `layerNormTransition` are `k`-linear).
This is the level above the degree-`(-1)` carriers `negOneLimitSub` / `augLimitSub`
(no fibre-submodule side condition), and it is what refines the functorial map
`layerNormLimitMap` and the projection `layerNormLimitToUniversal` to `k`-linear
maps. -/
-- blueprint.tex cf:universal-norms (`varprojlim_U C^U` as a `k`-submodule inverse limit)
-- Tagged (as `negOneLimitSub`): `layerNormLimitMapLinear` / `layerNormLimitToUniversalLinear` and
-- their consumers feed `x : layerNormLimitSub A` to maps on `layerNormLimit A`, which is only
-- well-typed at `.implicit` when the carrier is visible.
@[implicit_reducible]
noncomputable def layerNormLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := layerNormLimit A
  zero_mem' := (layerNormLimit A).zero_mem
  add_mem' hx hy := (layerNormLimit A).add_mem hx hy
  smul_mem' c x hx := by
    change c • x ∈ layerNormLimit A
    rw [layerNormLimit, mem_AddInvLim]
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

theorem mem_layerNormLimitSub {x} :
    x ∈ layerNormLimitSub A ↔ x ∈ layerNormLimit A := Iff.rfl

-- Tagged: `tateNegOneDiag` and `tateNegOneDiag_val_apply` project `x.2.2` out of membership,
-- which is only well-typed at `.implicit` when the carrier is visible.
/-- **The degree `(-1)` norm-kernel limit** `𝔫_G C = varprojlim_U {}_{N_{G/U}}C^U`,
the inverse limit of the norm kernels `{}_{N_{G/U}}C^U ⊆ C^U` along the norm
transition maps `N_{U/V}`: the coherent families in `layerNormLimit` all of whose
components lie in `normKer`. -/
-- blueprint.tex cf:universal-norms (`𝔫_G C = varprojlim_U {}_{N_{G/U}}C^U`)
@[implicit_reducible]
noncomputable def negOneLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := {x | x ∈ layerNormLimit A ∧
    ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A (OrderDual.ofDual U)}
  zero_mem' := ⟨(layerNormLimit A).zero_mem, fun _ => (normKer A _).zero_mem⟩
  add_mem' hx hy := ⟨(layerNormLimit A).add_mem hx.1 hy.1,
    fun U => (normKer A _).add_mem (hx.2 U) (hy.2 U)⟩
  neg_mem' hx := ⟨(layerNormLimit A).neg_mem hx.1, fun U => (normKer A _).neg_mem (hx.2 U)⟩

/-- **The degree `(-1)` augmentation limit** `I_G C = varprojlim_U I_{G/U}C^U`,
the inverse limit of the augmentation submodules `I_{G/U}C^U ⊆ {}_{N_{G/U}}C^U`
along the norm transition maps: the coherent families in `layerNormLimit` all of
whose components lie in `augSub`. Since `augSub ≤ normKer` (`augSub_le_normKer`),
`I_G C ≤ 𝔫_G C` (`augLimit_le_negOneLimit`). -/
-- blueprint.tex cf:universal-norms (`I_G C = varprojlim_U I_{G/U}C^U`)
-- Tagged (as `negOneLimit`): `FlexibilityProduct`'s fibre statements project `hx.2 U` out of
-- membership, which is only well-typed at `.implicit` when the carrier is visible.
@[implicit_reducible]
noncomputable def augLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := {x | x ∈ layerNormLimit A ∧
    ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ augSub A (OrderDual.ofDual U)}
  zero_mem' := ⟨(layerNormLimit A).zero_mem, fun _ => (augSub A _).zero_mem⟩
  add_mem' hx hy := ⟨(layerNormLimit A).add_mem hx.1 hy.1,
    fun U => (augSub A _).add_mem (hx.2 U) (hy.2 U)⟩
  neg_mem' hx := ⟨(layerNormLimit A).neg_mem hx.1, fun U => (augSub A _).neg_mem (hx.2 U)⟩

theorem mem_negOneLimit {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup} :
    x ∈ negOneLimit A ↔ x ∈ layerNormLimit A ∧
      ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A (OrderDual.ofDual U) :=
  Iff.rfl

theorem mem_augLimit {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup} :
    x ∈ augLimit A ↔ x ∈ layerNormLimit A ∧
      ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ augSub A (OrderDual.ofDual U) :=
  Iff.rfl

/-- `I_G C ⊆ 𝔫_G C`: the augmentation limit sits inside the norm-kernel limit,
by `augSub_le_normKer` componentwise. -/
-- blueprint.tex cf:universal-norms (`I_{G/U}C^U ⊆ {}_{N_{G/U}}C^U`)
theorem augLimit_le_negOneLimit : augLimit A ≤ negOneLimit A :=
  fun _ hx => mem_negOneLimit A |>.mpr
    ⟨(mem_augLimit A |>.mp hx).1,
      fun U => augSub_le_normKer A (OrderDual.ofDual U) ((mem_augLimit A |>.mp hx).2 U)⟩

end NegLimits

/-! ## Norm transitivity `N_{G/U} ∘ N_{U/V} = N_{G/V}` and `normImage` monotonicity -/

section NormTransitivity

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Underlying-module value of the finite-layer `G ⧸ S`-action on
`C^S = Rep.quotientToInvariants A S`:
`(Rep.quotientToInvariants A S).ρ ⟦g⟧` acts as `A.ρ g` on the underlying module of `A`. -/
-- blueprint.tex cf:universal-norms (the `G/S`-action on `C^S`)
theorem fixedRep_ρ_mk_coe (S : Subgroup G) [S.Normal] (g : G) (x : Rep.quotientToInvariants A S) :
    (((Rep.quotientToInvariants A S).ρ (QuotientGroup.mk g) x : Rep.quotientToInvariants A S) : A)
      = A.ρ g (x : A) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Two group elements congruent mod `S` act identically on `S`-fixed vectors: the
action `A.ρ g` on `C^S` factors through `G ⧸ S`. -/
-- blueprint.tex cf:universal-norms (well-definedness of the coset action on `C^S`)
theorem ρ_apply_fixed_congr {S : Subgroup G} [S.Normal] (x : Rep.quotientToInvariants A S)
    {g₁ g₂ : G}
    (hg : (QuotientGroup.mk g₁ : G ⧸ S) = QuotientGroup.mk g₂) :
    A.ρ g₁ (x : A) = A.ρ g₂ (x : A) := by
  have hmem : g₁⁻¹ * g₂ ∈ S := QuotientGroup.eq.mp hg
  have hfix : A.ρ (g₁⁻¹ * g₂) (x : A) = (x : A) := by
    have := (Representation.mem_invariants (A.ρ.comp S.subtype) (x : A)).mp x.property ⟨g₁⁻¹ * g₂,
        hmem⟩
    simpa using this
  have hkey : A.ρ g₂ (x : A) = A.ρ g₁ (x : A) := by
    conv_lhs => rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group]
    rw [map_mul, mul_apply_eq_comp, hfix]
  exact hkey.symm

/-- Underlying-value expansion of the finite-layer norm `N_{G/U}` as a sum over the
deck group `G/U`. -/
-- blueprint.tex cf:universal-norms (`N_{G/U}(y) = ∑_{t∈G/U} t·y`)
theorem layerNorm_coe_sum (U : OpenNormalSubgroup G) (y : Rep.quotientToInvariants A U.toSubgroup) :
    ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A)
      = ∑ t : G ⧸ U.toSubgroup, A.ρ (Quotient.out t) (y : A) := by
  rw [layerNorm, Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  conv_lhs => rw [← Quotient.out_eq' t]
  exact fixedRep_ρ_mk_coe _ _ _

/-- Underlying-value expansion of the norm transition `N_{U/V}` as a sum over the
deck group `U/V`. -/
-- blueprint.tex cf:universal-norms (`N_{U/V}(a) = ∑_{s∈U/V} s·a`)
theorem layerNormTransition_coe_sum {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (a : Rep.quotientToInvariants A V.toSubgroup) :
    ((layerNormTransition (A := A) h a : Rep.quotientToInvariants A U.toSubgroup) : A)
      = ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
          A.ρ ((Quotient.out s : U.toSubgroup) : G) (a : A) := by
  rw [layerNormTransition_coe, Representation.norm, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  conv_lhs => rw [← Quotient.out_eq' s]
  simp only [resQuotRep, MonoidHom.coe_comp, Function.comp_apply, quotInclHom]
  exact fixedRep_ρ_mk_coe _ _ _

/-- **Norm transitivity** `N_{G/U} ∘ N_{U/V} = N_{G/V}` (blueprint's coset
decomposition `G/V ≅ (G/U) × (U/V)`, `∑_{τ∈G/V} τ·a = ∑_{s∈G/U} s·(∑_{u∈U/V} u·a)`),
stated as the equality of the underlying `A`-values of the two maps `C^V → C^G`. -/
-- blueprint.tex cf:universal-norms (`N_{G/U} ∘ N_{U/V} = N_{G/V}`)
theorem layerNorm_comp_normTransition {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (a : Rep.quotientToInvariants A V.toSubgroup) :
    ((layerNorm A U (layerNormTransition (A := A) h a) :
        Rep.quotientToInvariants A U.toSubgroup) : A)
      = ((layerNorm A V a : Rep.quotientToInvariants A V.toSubgroup) : A) := by
  have hsub : V.toSubgroup ≤ U.toSubgroup := h
  -- the two-fold sum decomposition of the left-hand side
  have hLHS : ((layerNorm A U (layerNormTransition (A := A) h a) :
        Rep.quotientToInvariants A U.toSubgroup) : A)
      = ∑ t : G ⧸ U.toSubgroup, ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
          A.ρ (Quotient.out t * ((Quotient.out s : U.toSubgroup) : G)) (a : A) := by
    rw [layerNorm_coe_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [layerNormTransition_coe_sum, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_mul, mul_apply_eq_comp]
  -- the coset decomposition bijection `(G/U) × (U/V) → G/V` is the inverse of Mathlib's
  -- `Subgroup.quotientEquivProdOfLE'` for the section `Quotient.out`
  set φ : (G ⧸ U.toSubgroup) × (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
      → G ⧸ V.toSubgroup :=
    fun p => QuotientGroup.mk (Quotient.out p.1 * ((Quotient.out p.2 : U.toSubgroup) : G))
    with hφdef
  have hφbij : Function.Bijective φ := by
    have hφeq : φ = (Subgroup.quotientEquivProdOfLE' hsub Quotient.out
        (fun q => QuotientGroup.out_eq' q)).symm := by
      funext ⟨t, s⟩
      conv_rhs => rw [← QuotientGroup.out_eq' s]
      rfl
    rw [hφeq]
    exact Equiv.bijective _
  -- reindex the `G/V`-sum through `φ` and match term by term
  rw [hLHS, layerNorm_coe_sum,
    ← Fintype.sum_bijective φ hφbij
      (fun p => A.ρ (Quotient.out (φ p)) (a : A))
      (fun τ => A.ρ (Quotient.out τ) (a : A)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  refine (ρ_apply_fixed_congr a ?_).symm
  rw [QuotientGroup.out_eq']

/-- **Monotonicity of the norm images**: for `V ⊆ U` open normal, every
`N_{G/V}`-norm is an `N_{G/U}`-norm, since `N_{G/V}(a) = N_{G/U}(N_{U/V}(a))`.
This is the inclusion `N_{G/V}C^V ⊆ N_{G/U}C^U` that makes the degree-`0` Tate
transition maps `C^G/N_{G/V}C^V → C^G/N_{G/U}C^U` well defined. -/
-- blueprint.tex cf:universal-norms (`N_{G/V}C^V ⊆ N_{G/U}C^U` for `V ⊆ U`)
theorem normImage_mono {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    normImage A V ≤ normImage A U := by
  rintro x hx
  simp only [normImage, Submodule.mem_map, LinearMap.mem_range] at hx ⊢
  obtain ⟨y, ⟨a, rfl⟩, rfl⟩ := hx
  refine ⟨layerNorm A U (layerNormTransition (A := A) h a),
    ⟨layerNormTransition (A := A) h a, rfl⟩, ?_⟩
  exact layerNorm_comp_normTransition h a

-- Long proof (≈54 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: injectivity needs the two projections (to `W/U`, then
--   the `U/V`-fibre), each a `QuotientGroup.eq` membership computation through
--   `Subgroup.inclusion`; surjectivity is the `relIndex` count.
-- * General lemma to extract, or a construction to fix?  This lemma *is* the extraction from
--   `layerNormTransition_comp` (which was 112 lines).  At the ambient level (`W = G`) it is the
--   inverse of Mathlib's `Subgroup.quotientEquivProdOfLE'` (used so in
--   `layerNorm_comp_normTransition`); here the second factor is `U/V`, not
--   `(U ⊓ W)/(V ⊓ W)` inside `W`, so that equivalence only applies after a reindexing iso that
--   would cost as much as the direct proof.
-- * Strategy suboptimal or circular?  Not circular; injective + equal cardinality is the
--   shortest route for a map between finite types.
/-- The coset decomposition `(W/U) × (U/V) → W/V`, `(t, s) ↦ ⟦out t · out s⟧`, of a tower
`V ⊆ U ⊆ W` of open normal subgroups is a bijection; its cardinality identity is
`Subgroup.relIndex_mul_relIndex`.  Extracted from `layerNormTransition_comp`. -/
-- blueprint.tex cf:universal-norms (coset decomposition `W/V ≅ (W/U) × (U/V)`)
theorem cosetDecomp_bijective {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W) :
    Function.Bijective fun p : (W.toSubgroup ⧸ U.toSubgroup.subgroupOf W.toSubgroup)
        × (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) =>
      (QuotientGroup.mk (Quotient.out p.1 *
          Subgroup.inclusion (show U.toSubgroup ≤ W.toSubgroup from hUW) (Quotient.out p.2)) :
        W.toSubgroup ⧸ V.toSubgroup.subgroupOf W.toSubgroup) := by
  have hVUs : V.toSubgroup ≤ U.toSubgroup := hVU
  have hUWs : U.toSubgroup ≤ W.toSubgroup := hUW
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, s⟩ ⟨t', s'⟩ heq
    dsimp only at heq
    -- project to `W/U` to conclude `t = t'`
    have hle : V.toSubgroup.subgroupOf W.toSubgroup ≤ U.toSubgroup.subgroupOf W.toSubgroup :=
      Subgroup.comap_mono hVUs
    have ht : t = t' := by
      have hmap := congrArg
        (QuotientGroup.map (V.toSubgroup.subgroupOf W.toSubgroup)
          (U.toSubgroup.subgroupOf W.toSubgroup) (MonoidHom.id W.toSubgroup) hle) heq
      -- instantiate `map_mk` explicitly: the hypothesis `hle` is only `default`-defeq to
      -- the expected `≤ comap (MonoidHom.id _) _`, so `rw` no longer unifies it on its own
      rw [QuotientGroup.map_mk (V.toSubgroup.subgroupOf W.toSubgroup)
          (U.toSubgroup.subgroupOf W.toSubgroup) (MonoidHom.id W.toSubgroup) hle,
        QuotientGroup.map_mk (V.toSubgroup.subgroupOf W.toSubgroup)
          (U.toSubgroup.subgroupOf W.toSubgroup) (MonoidHom.id W.toSubgroup) hle] at hmap
      simp only [MonoidHom.id_apply] at hmap
      have hmemS : (Subgroup.inclusion hUWs (Quotient.out s) : W.toSubgroup)
          ∈ U.toSubgroup.subgroupOf W.toSubgroup := by
        rw [Subgroup.mem_subgroupOf]
        simp
      have hmemS' : (Subgroup.inclusion hUWs (Quotient.out s') : W.toSubgroup)
          ∈ U.toSubgroup.subgroupOf W.toSubgroup := by
        rw [Subgroup.mem_subgroupOf]
        simp
      rwa [QuotientGroup.mk_mul_of_mem _ hmemS, QuotientGroup.mk_mul_of_mem _ hmemS',
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmap
    subst ht
    -- now conclude `s = s'`
    rw [QuotientGroup.eq] at heq
    have hVW : (Subgroup.inclusion hUWs (Quotient.out s))⁻¹
        * Subgroup.inclusion hUWs (Quotient.out s') ∈ V.toSubgroup.subgroupOf W.toSubgroup := by
      have hrw : (Quotient.out t * Subgroup.inclusion hUWs (Quotient.out s))⁻¹
          * (Quotient.out t * Subgroup.inclusion hUWs (Quotient.out s'))
          = (Subgroup.inclusion hUWs (Quotient.out s))⁻¹
            * Subgroup.inclusion hUWs (Quotient.out s') := by group
      rwa [hrw] at heq
    have hs : s = s' := by
      rw [← QuotientGroup.out_eq' s, ← QuotientGroup.out_eq' s', QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf] at hVW
      push_cast at hVW ⊢
      simpa using hVW
    subst hs
    rfl
  · -- card equality via `relIndex` multiplicativity
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    change Subgroup.relIndex U.toSubgroup W.toSubgroup
        * Subgroup.relIndex V.toSubgroup U.toSubgroup
      = Subgroup.relIndex V.toSubgroup W.toSubgroup
    rw [mul_comm]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hVUs hUWs

-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: two sum expansions, one reindexing through the coset
--   bijection, and the congruence of the representatives in `G/V`.
-- * General lemma to extract?  Done: the bijection is `cosetDecomp_bijective`, the expansions
--   are `layerNormTransition_coe_sum`.
-- * Strategy suboptimal or circular?  No; it is the blueprint's coset decomposition.
/-- **General norm-transition transitivity** `N_{W/U} ∘ N_{U/V} = N_{W/V}` for a
tower `V ⊆ U ⊆ W` of open normal subgroups (blueprint's coset decomposition
`W/V ≅ (W/U) × (U/V)`, `N_{W/U}(N_{U/V}(a)) = N_{W/V}(a)`). This generalises
`layerNorm_comp_normTransition` (the case `W = G`, norm all the way to `A^G`) to an
arbitrary open normal `W ⊇ U`, working through the residual `W/V`-representation on
`A^V`. The proof reindexes the double deck-group sum by the coset bijection
`(W/U) × (U/V) → W/V`, `(t, s) ↦ ⟦out t · out s⟧`, whose cardinality identity is
`Subgroup.relIndex_mul_relIndex`. -/
-- blueprint.tex cf:universal-norms (`N_{W/U} ∘ N_{U/V} = N_{W/V}`)
theorem layerNormTransition_comp {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
    (a : Rep.quotientToInvariants A V.toSubgroup) :
    layerNormTransition (A := A) hUW (layerNormTransition (A := A) hVU a)
      = layerNormTransition (A := A) (hVU.trans hUW) a := by
  apply Subtype.ext
  have hVUs : V.toSubgroup ≤ U.toSubgroup := hVU
  have hUWs : U.toSubgroup ≤ W.toSubgroup := hUW
  -- LHS as a double sum over `(W/U) × (U/V)`
  have hLHS : ((layerNormTransition (A := A) hUW (layerNormTransition (A := A) hVU a)
        : Rep.quotientToInvariants A W.toSubgroup) : A)
      = ∑ t : W.toSubgroup ⧸ U.toSubgroup.subgroupOf W.toSubgroup,
          ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
            A.ρ (((Quotient.out t : W.toSubgroup) : G)
              * ((Quotient.out s : U.toSubgroup) : G)) (a : A) := by
    rw [layerNormTransition_coe_sum hUW]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [layerNormTransition_coe_sum hVU, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_mul, mul_apply_eq_comp]
  -- RHS as a sum over `W/V`
  have hRHS : ((layerNormTransition (A := A) (hVU.trans hUW) a :
        Rep.quotientToInvariants A W.toSubgroup) : A)
      = ∑ r : W.toSubgroup ⧸ V.toSubgroup.subgroupOf W.toSubgroup,
          A.ρ ((Quotient.out r : W.toSubgroup) : G) (a : A) :=
    layerNormTransition_coe_sum (hVU.trans hUW) a
  -- the coset decomposition bijection `(W/U) × (U/V) → W/V`
  set φ : (W.toSubgroup ⧸ U.toSubgroup.subgroupOf W.toSubgroup)
        × (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
      → W.toSubgroup ⧸ V.toSubgroup.subgroupOf W.toSubgroup :=
    fun p => QuotientGroup.mk (Quotient.out p.1 * Subgroup.inclusion hUWs (Quotient.out p.2))
    with hφdef
  have hφbij : Function.Bijective φ := cosetDecomp_bijective hVU hUW
  -- reindex the `W/V`-sum through `φ` and match term by term
  rw [hLHS, hRHS,
    ← Fintype.sum_bijective φ hφbij
      (fun p => A.ρ ((Quotient.out (φ p) : W.toSubgroup) : G) (a : A))
      (fun r => A.ρ ((Quotient.out r : W.toSubgroup) : G) (a : A)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  refine ρ_apply_fixed_congr a ?_
  -- `⟦out t · out s⟧ = ⟦out (φ (t,s))⟧` in `G/V`
  have hout : (QuotientGroup.mk (Quotient.out (φ (t, s)))
        : W.toSubgroup ⧸ V.toSubgroup.subgroupOf W.toSubgroup)
      = QuotientGroup.mk (Quotient.out t * Subgroup.inclusion hUWs (Quotient.out s)) := by
    rw [QuotientGroup.out_eq']
  have hmapV := congrArg
    (QuotientGroup.map (V.toSubgroup.subgroupOf W.toSubgroup) V.toSubgroup
      W.toSubgroup.subtype (le_of_eq rfl)) hout
  rw [QuotientGroup.map_mk, QuotientGroup.map_mk] at hmapV
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inclusion] at hmapV
  exact hmapV.symm

-- Long proof (≈66 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the two sides expand (`layerNormTransition_coe_sum`)
--   to sums over `U/V` of `(out s)·g` and `g·(out s)`, matched by the conjugation
--   reindexing `s ↦ g⁻¹ s g`; injectivity and the term congruence are both `QuotientGroup.eq`
--   membership computations with a `group` rearrangement.
-- * General lemma to extract?  The conjugation automorphism of `U/V` is used only here; a
--   Mathlib `MulAut.conjNormal`-based reindexing would still need the same congruence of
--   representatives `out (φ s)` vs `g⁻¹ (out s) g`, so extracting it saves nothing.
-- * Strategy suboptimal or circular?  No; it is the standard reindexing proof.
/-- **Equivariance of the norm transition** `N_{U/V}` for the tower `V ⊆ U ⊆ G`:
`N_{U/V}(σ·a) = σ·N_{U/V}(a)` where on the left `σ ∈ G/V` acts on `C^V` and on the
right `σ ∈ G/U` acts on `C^U`. Equivalently, `N_{U/V}` intertwines the residual
`G`-actions through the projection `G/V ↠ G/U`. The proof reindexes the deck-group
sum by conjugation `s ↦ g⁻¹ s g` (an automorphism of `U/V` since `U, V ⊴ G`). -/
-- blueprint.tex cf:universal-norms (norm equivariance `N_{U/V}(σ·a)=σ·N_{U/V}(a)`)
theorem layerNormTransition_ρ {V U : OpenNormalSubgroup G} (h : V ≤ U) (g : G)
    (a : Rep.quotientToInvariants A V.toSubgroup) :
    layerNormTransition (A := A) h
        ((Rep.quotientToInvariants A V.toSubgroup).ρ (QuotientGroup.mk g) a)
      = (Rep.quotientToInvariants A U.toSubgroup).ρ (QuotientGroup.mk g)
          (layerNormTransition (A := A) h a) := by
  apply Subtype.ext
  have hLHS : ((layerNormTransition (A := A) h
        ((Rep.quotientToInvariants A V.toSubgroup).ρ (QuotientGroup.mk g) a) :
          Rep.quotientToInvariants A U.toSubgroup) : A)
      = ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
          A.ρ (((Quotient.out s : U.toSubgroup) : G) * g) (a : A) := by
    rw [layerNormTransition_coe_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fixedRep_ρ_mk_coe, ← mul_apply_eq_comp, ← map_mul]
  have hRHS : (((Rep.quotientToInvariants A U.toSubgroup).ρ (QuotientGroup.mk g)
        (layerNormTransition (A := A) h a) : Rep.quotientToInvariants A U.toSubgroup) : A)
      = ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
          A.ρ (g * ((Quotient.out s : U.toSubgroup) : G)) (a : A) := by
    rw [fixedRep_ρ_mk_coe, layerNormTransition_coe_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_apply_eq_comp, ← map_mul]
  rw [hLHS, hRHS]
  -- membership of the `g`-conjugate of a lift `out s ∈ U` back in `U` (`U ⊴ G`)
  have hmem : ∀ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
      g⁻¹ * ((Quotient.out s : U.toSubgroup) : G) * g ∈ U.toSubgroup := by
    intro s
    have hn := (inferInstance : U.toSubgroup.Normal)
    simpa using hn.conj_mem _ (SetLike.coe_mem (Quotient.out s)) g⁻¹
  -- the conjugation reindexing `φ` of `U/V`
  set φ : (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
      → (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
    fun s => QuotientGroup.mk ⟨g⁻¹ * ((Quotient.out s : U.toSubgroup) : G) * g, hmem s⟩
    with hφdef
  have hφinj : Function.Injective φ := by
    intro s t hst
    have h2 := QuotientGroup.eq.mp hst
    rw [Subgroup.mem_subgroupOf] at h2
    have hVn := (inferInstance : V.toSubgroup.Normal)
    have hV : ((Quotient.out s : U.toSubgroup) : G)⁻¹ *
        ((Quotient.out t : U.toSubgroup) : G) ∈ V.toSubgroup := by
      have hc := hVn.conj_mem _ h2 g
      simpa [mul_assoc] using hc
    have hmk : (QuotientGroup.mk (Quotient.out s)
          : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
        = QuotientGroup.mk (Quotient.out t) := by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa using hV
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk
  have hφbij : Function.Bijective φ := (Finite.injective_iff_bijective).mp hφinj
  refine Fintype.sum_bijective φ hφbij
    (fun s => A.ρ (((Quotient.out s : U.toSubgroup) : G) * g) (a : A))
    (fun s => A.ρ (g * ((Quotient.out s : U.toSubgroup) : G)) (a : A))
    (fun s => ?_)
  -- term identity: `(out s)·g` and `g·out(φ s)` are congruent mod `V`
  refine ρ_apply_fixed_congr a ?_
  have hout : (QuotientGroup.mk (Quotient.out (φ s))
        : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) = φ s := Quotient.out_eq' _
  rw [hφdef] at hout
  have h3 := QuotientGroup.eq.mp hout
  rw [Subgroup.mem_subgroupOf] at h3
  -- h3 : (out (φ s))⁻¹ * (g⁻¹ * out s * g) ∈ V
  have hinv := V.toSubgroup.inv_mem h3
  rw [QuotientGroup.eq]
  -- reduce the required membership to `hinv` by group rearrangement
  have hEq : (((Quotient.out s : U.toSubgroup) : G) * g)⁻¹ *
      (g * ((Quotient.out (φ s) : U.toSubgroup) : G))
      = (((Quotient.out (φ s) : U.toSubgroup) : G)⁻¹ *
          (g⁻¹ * ((Quotient.out s : U.toSubgroup) : G) * g))⁻¹ := by
    group
  rw [hEq]
  simpa using hinv

/-- **The norm transition preserves the augmentation submodule**:
`N_{U/V}(I_{G/V}C^V) ⊆ I_{G/U}C^U`, by equivariance on the generators
`σ·a - a` of `I_{G/V}C^V`. -/
-- blueprint.tex cf:universal-norms (`N_{U/V}(I_{G/V}C^V) ⊆ I_{G/U}C^U`)
theorem layerNormTransition_augSub_le {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ∀ a ∈ augSub A V, layerNormTransition (A := A) h a ∈ augSub A U := by
  intro a ha
  rw [augSub, Representation.Coinvariants.ker] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨σ, y⟩, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
      rw [map_sub, layerNormTransition_ρ]
      exact Representation.Coinvariants.sub_mem_ker _ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (augSub A U).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (augSub A U).smul_mem c hx

/-! ### Tate transition maps -/

/-- The **degree-`0` Tate transition** `Θ⁰(G/V,C^V) → Θ⁰(G/U,C^U)` for `V ≤ U`,
i.e. the quotient projection `C^G/N_{G/V}C^V → C^G/N_{G/U}C^U`, well defined by
`normImage_mono`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` Tate deflation)
noncomputable def tateZeroTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    layerTateZero A V →ₗ[k] layerTateZero A U :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]
    exact Submodule.comap_mono (normImage_mono h))

/-- `tateZeroTransition` on a class: it keeps the `A^G`-representative (the quotient map
is induced by the identity). The API consumers should rewrite with instead of unfolding. -/
theorem tateZeroTransition_mk {V U : OpenNormalSubgroup G} (h : V ≤ U) (x : invariants A.ρ) :
    tateZeroTransition (A := A) h (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : layerTateZero A U) :=
  rfl

/-- The restriction of the norm transition `N_{U/V}` to the norm kernels,
`{}_{N_{G/V}}C^V → {}_{N_{G/U}}C^U`, well defined by norm transitivity. -/
-- blueprint.tex cf:universal-norms-lc (degree-`(-1)` norm-kernel transition)
noncomputable def normKerTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    normKer A V →ₗ[k] normKer A U :=
  (layerNormTransition (A := A) h).restrict (fun a ha => by
    rw [normKer, LinearMap.mem_ker] at ha ⊢
    apply Subtype.ext
    rw [layerNorm_comp_normTransition h a, ha]
    rfl)

attribute [implicit_reducible] normKerTransition

@[simp]
theorem normKerTransition_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (x : normKer A V) :
    ((normKerTransition (A := A) h x : normKer A U) : Rep.quotientToInvariants A U.toSubgroup)
      = layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup) :=
  rfl

/-- The **degree-`(-1)` Tate transition** `Θ⁻¹(G/V,C^V) → Θ⁻¹(G/U,C^U)` for
`V ≤ U`, induced by `N_{U/V}` on the norm kernels modulo the augmentation
submodules, well defined by `layerNormTransition_augSub_le`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`(-1)` Tate deflation)
noncomputable def tateNegOneTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    layerTateNegOne A V →ₗ[k] layerTateNegOne A U :=
  Submodule.mapQ _ _ (normKerTransition (A := A) h) (by
    intro x hx
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      normKerTransition_coe]
    exact layerNormTransition_augSub_le h _ hx)

attribute [implicit_reducible] tateNegOneTransition

end NormTransitivity

/-!
## Level-compact identifications (`cf:universal-norms-lc`)

With the Tate transition maps `tateZeroTransition` / `tateNegOneTransition` in
hand we form the concrete profinite Tate limit objects `tateZeroLimit`,
`tateNegOneLimit` and state the three `cf:universal-norms-lc` identifications for
level-compact `C`, deferring their proofs to `class-formations-6`.
-/

section TateLimits

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- Tagged: `topQuotEquiv` feeds `Subgroup.topEquiv : ↥⊤ ≃* G` at `topOpenNormal.toSubgroup`.
/-- The whole group as an open normal subgroup (`OpenNormalSubgroup G` carries no
`Top` instance, so we name it explicitly). Its fixed layer `C^⊤` is `C^G`. -/
@[implicit_reducible]
def topOpenNormal : OpenNormalSubgroup G := ⟨⊤, by exact Subgroup.normal_top⟩

-- Transparent wrapper (`AddInvLim` at the Tate transitions), so `mem_AddInvLim` applies.
/-- **The concrete profinite degree-`0` Tate object** `Θ⁰(G,C)`, realised as the
inverse limit `varprojlim_U Θ⁰(G/U,C^U)` of the finite-layer Tate quotients
`layerTateZero A U = C^G/N_{G/U}C^U` along the degree-`0` Tate transition maps
`tateZeroTransition` (the quotient projections). Indexed by
`OpenNormalSubgroup G` under reverse inclusion. -/
-- BLUEPRINT: cf:universal-norms-lc — this concrete limit IS the blueprint's
-- `Θ⁰(G,C)` for `i ≤ 0` (`profinite-cohom:tate-profinite`, absent from code).
@[implicit_reducible]
noncomputable def tateZeroLimit (A : Rep k G) :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateZero A (OrderDual.ofDual U)) :=
  AddInvLim (M := fun U : (OpenNormalSubgroup G)ᵒᵈ => layerTateZero A (OrderDual.ofDual U))
    (fun _i _j hh =>
      (tateZeroTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr hh)).toAddMonoidHom)

/-- **The concrete profinite degree-`(-1)` Tate object** `Θ⁻¹(G,C)`, realised as
the inverse limit `varprojlim_U Θ⁻¹(G/U,C^U)` of the finite-layer Tate quotients
`layerTateNegOne A U = {}_{N_{G/U}}C^U / I_{G/U}C^U` along the degree-`(-1)` Tate
transition maps `tateNegOneTransition` (induced by `N_{U/V}`). -/
-- BLUEPRINT: cf:universal-norms-lc — this concrete limit IS the blueprint's
-- `Θ⁻¹(G,C)` (`profinite-cohom:tate-profinite`, absent from code).
noncomputable def tateNegOneLimit (A : Rep k G) :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ, layerTateNegOne A (OrderDual.ofDual U)) :=
  AddInvLim (M := fun U : (OpenNormalSubgroup G)ᵒᵈ => layerTateNegOne A (OrderDual.ofDual U))
    (fun _i _j hh =>
      (tateNegOneTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr hh)).toAddMonoidHom)

/-- The reindexing isomorphism `⊤ ⧸ (U.subgroupOf ⊤) ≃* G ⧸ U`, a
`QuotientGroup.congr` along `Subgroup.topEquiv`, identifying the deck group of the
top norm transition `N_{⊤/U}` with `G/U`. -/
-- blueprint.tex cf:universal-norms-lc (deck group `⊤/U ≅ G/U` for the top layer)
noncomputable def topQuotEquiv (U : OpenNormalSubgroup G) :
    ((topOpenNormal : OpenNormalSubgroup G).toSubgroup ⧸
        U.toSubgroup.subgroupOf (topOpenNormal : OpenNormalSubgroup G).toSubgroup) ≃*
      (G ⧸ U.toSubgroup) :=
  QuotientGroup.congr (U.toSubgroup.subgroupOf (topOpenNormal : OpenNormalSubgroup G).toSubgroup)
    U.toSubgroup Subgroup.topEquiv (by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩)

/-- The **top norm transition equals the finite-layer norm** on underlying values:
`N_{⊤/U}(y) = N_{G/U}(y)` for `y ∈ C^U`, since the deck group `⊤/U ≅ G/U`
(`topQuotEquiv`). This identifies the `⊤`-component of a coherent norm-family as a
genuine `N_{G/U}`-norm, so it lands in `normImage A U`. -/
-- blueprint.tex cf:universal-norms-lc (`N_{⊤/U} = N_{G/U}`)
theorem layerNormTransition_top_coe (A : Rep k G) (U : OpenNormalSubgroup G)
    (h : U ≤ (topOpenNormal : OpenNormalSubgroup G)) (y : Rep.quotientToInvariants A U.toSubgroup) :
    ((layerNormTransition (A := A) h y :
        Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A)
      = ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A) := by
  rw [layerNormTransition_coe_sum, layerNorm_coe_sum]
  refine Fintype.sum_bijective (topQuotEquiv U) (topQuotEquiv U).bijective
    (fun s => A.ρ ((Quotient.out s :
        (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : G) (y : A))
    (fun t => A.ρ (Quotient.out t) (y : A)) (fun s => ?_)
  refine ρ_apply_fixed_congr y ?_
  -- `⟦(out s : ⊤) : G⟧ = ⟦out (topQuotEquiv s)⟧` in `G/U`
  have hs : (topQuotEquiv U) s
      = QuotientGroup.mk ((Quotient.out s :
          (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : G) := by
    conv_lhs => rw [← QuotientGroup.out_eq' s]
    -- instantiate `congr_mk` fully: the ambient group of the quotient is
    -- `topOpenNormal.toSubgroup`, which is only `default`-defeq to the `⊤` of `topEquiv`
    rw [topQuotEquiv, QuotientGroup.congr_mk
      (U.toSubgroup.subgroupOf (topOpenNormal : OpenNormalSubgroup G).toSubgroup)
      U.toSubgroup Subgroup.topEquiv _ (Quotient.out s)]
    rfl
  rw [QuotientGroup.out_eq', hs]

/-- The **natural map** `varprojlim_{U,N} C^U → N_G C` onto the universal norms:
project a coherent (norm-)family to its top (`⊤`) component `C^G`, which lands in
`N_G C` because coherence exhibits it as `N_{G/U}(x_U)` for every `U`. The proof
that the top component lies in `universalNorms` is the norm-compatibility argument
deferred to `class-formations-6`. -/
-- blueprint.tex cf:universal-norms-lc (`varprojlim_{U,N} C^U → N_G C`)
noncomputable def layerNormLimitToUniversal (A : Rep k G) :
    layerNormLimit A →+ universalNorms A where
  toFun x :=
    ⟨((x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
        : Rep.quotientToInvariants A (OrderDual.ofDual
            (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).toSubgroup)
        : A),
      by
        -- the `⊤`-component lies in `N_G C = ⋂_U N_{G/U}C^U` (`mem_universalNorms`)
        rw [mem_universalNorms]
        intro U
        -- coherence of the norm-family at `(⊤, U)`: `N_{⊤/U}(x_U) = x_⊤`
        have hle : U ≤ (topOpenNormal : OpenNormalSubgroup G) := fun g _ => Subgroup.mem_top g
        have hcoh := x.property (i := OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
          (j := OrderDual.toDual U) (OrderDual.toDual_le_toDual.mpr hle)
        set w : Rep.quotientToInvariants A U.toSubgroup := x.val (OrderDual.toDual U) with hw
        -- `x_⊤ = N_{⊤/U}(x_U) = N_{G/U}(x_U)`, so it is a norm from the layer `U`
        have hval : ((x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
            : Rep.quotientToInvariants A (OrderDual.ofDual (OrderDual.toDual
                (topOpenNormal : OpenNormalSubgroup G))).toSubgroup) : A)
            = ((layerNorm A U w : Rep.quotientToInvariants A U.toSubgroup) : A) := by
          rw [← layerNormTransition_top_coe A U hle w]
          exact congrArg Subtype.val hcoh.symm
        rw [normImage, Submodule.mem_map]
        exact ⟨layerNorm A U w, ⟨w, rfl⟩, hval.symm⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, Pi.add_apply]

/-- Underlying value of `layerNormLimitToUniversal`: the `⊤`-component of the family. -/
theorem layerNormLimitToUniversal_coe (A : Rep k G) (x : layerNormLimit A) :
    ((layerNormLimitToUniversal A x : universalNorms A) : A)
      = ((x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
        : Rep.quotientToInvariants A (OrderDual.ofDual
            (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).toSubgroup) : A) :=
  rfl

/-- **The `k`-linear refinement of `layerNormLimitToUniversal`.**  Over the
`Submodule k` carrier `layerNormLimitSub A` (defeq to `layerNormLimit A`), the
top-component projection onto the universal norms `N_G C` is `k`-linear. -/
-- blueprint.tex cf:universal-norms-lc (`varprojlim_{U,N} C^U → N_G C`, `k`-linear)
noncomputable def layerNormLimitToUniversalLinear (A : Rep k G) :
    layerNormLimitSub A →ₗ[k] universalNorms A where
  toFun x := layerNormLimitToUniversal A x
  map_add' x y := (layerNormLimitToUniversal A).map_add x y
  map_smul' _ _ := rfl

@[simp]
theorem layerNormLimitToUniversalLinear_apply (A : Rep k G) (x : layerNormLimitSub A) :
    (layerNormLimitToUniversalLinear A x : universalNorms A)
      = layerNormLimitToUniversal A x :=
  rfl

/-- **`cf:universal-norms-lc` (i).** For level-compact `C`, the degree-`0`
profinite Tate group is the quotient of `C^G` by the universal norms:
`Θ⁰(G,C) ≅ C^G / N_G C`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,C) ≅ C^G / N_G C`)
noncomputable def tateZeroDiag (A : Rep k G) :
    invariants A.ρ →+ tateZeroLimit A where
  toFun c :=
    ⟨fun _U => Submodule.Quotient.mk c, by
      intro i j h
      change (tateZeroTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
          (Submodule.Quotient.mk c) = Submodule.Quotient.mk c
      rw [LinearMap.toAddMonoidHom_coe, tateZeroTransition, Submodule.mapQ_apply,
        LinearMap.id_apply]⟩
  map_zero' := by
    apply Subtype.ext; funext U
    simp
  map_add' a b := by
    apply Subtype.ext; funext U
    simp [Submodule.Quotient.mk_add]

@[simp]
theorem tateZeroDiag_val_apply (A : Rep k G) (c : invariants A.ρ)
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (tateZeroDiag A c).val U = Submodule.Quotient.mk c :=
  rfl

/-- The kernel of the degree-`0` diagonal is exactly the universal norms. -/
-- blueprint.tex cf:universal-norms-lc (`ker(C^G → Θ⁰) = N_G C`)
theorem tateZeroDiag_ker (A : Rep k G) :
    (tateZeroDiag A).ker
      = ((universalNorms A).comap (invariants A.ρ).subtype).toAddSubgroup := by
  ext c
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
    Submodule.subtype_apply, mem_universalNorms]
  constructor
  · intro h V
    have hval := congrFun (congrArg Subtype.val h) (OrderDual.toDual V)
    rw [tateZeroDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hval
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hmem
    exact hmem
  · intro h
    apply Subtype.ext; funext U
    rw [tateZeroDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    exact h (OrderDual.ofDual U)

-- Long proof (≈60 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: one application of Cantor's intersection theorem
--   (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`); each `have`
--   (antitone, directed, nonempty, closed) discharges one of its hypotheses.
-- * General lemma to extract?  The closedness of a fibre is a coset of the closed
--   denominator (`tateZeroDenom_isClosed`, already a lemma); the rest is family-specific.
-- * Strategy suboptimal or circular?  No; same shape as `exists_mem_pSylow_map_eq`.
/-- **`cf:universal-norms-lc` (i), surjectivity half.** Deferred to
`class-formations-6-4-1`. -/
-- blueprint.tex cf:universal-norms-lc (`C^G → Θ⁰(G,C)` onto)
theorem tateZeroDiag_surjective {A : Rep k G} (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroDiag A) := by
  -- Cantor's nested-closed-set intersection over `OpenNormalSubgroup G`, using the
  -- compact Hausdorff topology on `C^G` and closedness of each denominator.
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  intro y
  -- the fibre of the diagonal over `y.val U`, a subset of `C^G`
  set S : OpenNormalSubgroup G → Set (invariants A.ρ) :=
    fun U => {c | Submodule.Quotient.mk c = y.val (OrderDual.toDual U)} with hS
  -- the degree-`0` Tate transition sends `mk c` to `mk c` (it is the quotient
  -- projection induced by `LinearMap.id`)
  have htrans : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U) (c : invariants A.ρ),
      (tateZeroTransition (A := A) h).toAddMonoidHom (Submodule.Quotient.mk c)
        = Submodule.Quotient.mk c := by
    intro V U h c
    rw [LinearMap.toAddMonoidHom_coe, tateZeroTransition, Submodule.mapQ_apply,
      LinearMap.id_apply]
  -- antitone in `U`: coherence of `y` gives `S V ⊆ S U` for `V ≤ U`
  have hanti : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V ⊆ S U := by
    intro V U h c hc
    simp only [hS, Set.mem_ofPred_eq] at hc ⊢
    have hcoh := mem_AddInvLim.mp y.property (i := OrderDual.toDual U) (j := OrderDual.toDual V)
      (OrderDual.toDual_le_toDual.mpr h)
    rw [← hc, htrans] at hcoh
    exact hcoh
  -- the family is downward directed via the cofiltered meet `U₁ ⊓ U₂`
  have hdir : Directed (· ⊇ ·) S :=
    fun U₁ U₂ => ⟨U₁ ⊓ U₂, hanti inf_le_left, hanti inf_le_right⟩
  -- each fibre is nonempty: `Submodule.Quotient.mk` is surjective
  have hne : ∀ U, (S U).Nonempty := by
    intro U
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (y.val (OrderDual.toDual U))
    exact ⟨c, hc⟩
  -- each fibre is a coset of the closed denominator, hence closed
  have hcl : ∀ U, IsClosed (S U) := by
    intro U
    obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective _ (y.val (OrderDual.toDual U))
    have hSeq : S U =
        (· + c₀) ''
          (SetLike.coe ((normImage A U).comap (invariants A.ρ).subtype)) := by
      ext c
      simp only [hS, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      rw [← hc₀, Submodule.Quotient.eq]
      constructor
      · intro h
        exact ⟨c - c₀, h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [hSeq]
    exact isClosedMap_add_right c₀ _ (tateZeroDenom_isClosed hlc U)
  -- Cantor's intersection theorem: a common point exists
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne (fun U => (hcl U).isCompact) hcl
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext U'
  have hmem := Set.mem_iInter.mp hc (OrderDual.ofDual U')
  simp only [hS, Set.mem_ofPred_eq] at hmem
  rw [tateZeroDiag_val_apply]
  exact hmem

noncomputable def tateZero_iso_quot {A : Rep k G} (hlc : IsLevelCompact A) :
    tateZeroLimit A ≃+
      ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (tateZeroDiag_ker A)).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (tateZeroDiag A)
        (tateZeroDiag_surjective hlc))).symm

/-- **`cf:universal-norms-lc` (ii).** For level-compact `C`, the degree-`(-1)`
profinite Tate group is `𝔫_G C / I_G C`:
`Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`)
noncomputable def tateNegOneDiag (A : Rep k G) :
    negOneLimit A →+ tateNegOneLimit A where
  toFun x :=
    ⟨fun U => Submodule.Quotient.mk ⟨x.val U, x.property.2 U⟩, by
      intro i j h
      change (tateNegOneTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
          (Submodule.Quotient.mk ⟨x.val j, x.property.2 j⟩)
          = Submodule.Quotient.mk ⟨x.val i, x.property.2 i⟩
      rw [LinearMap.toAddMonoidHom_coe, tateNegOneTransition, Submodule.mapQ_apply]
      congr 1
      apply Subtype.ext
      rw [normKerTransition_coe]
      exact x.property.1 (OrderDual.ofDual_le_ofDual.mpr h)⟩
  map_zero' := by
    apply Subtype.ext; funext U
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simp)
  map_add' _ _ := rfl

@[simp]
theorem tateNegOneDiag_val_apply (A : Rep k G) (x : negOneLimit A)
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (tateNegOneDiag A x).val U = Submodule.Quotient.mk ⟨x.val U, x.property.2 U⟩ :=
  rfl

/-- The kernel of the degree-`(-1)` diagonal is exactly the augmentation limit. -/
-- blueprint.tex cf:universal-norms-lc (`ker(𝔫_G C → Θ⁻¹) = I_G C`)
theorem tateNegOneDiag_ker (A : Rep k G) :
    (tateNegOneDiag A).ker = (augLimit A).addSubgroupOf (negOneLimit A) := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    refine (mem_augLimit A).mpr ⟨((mem_negOneLimit A).mp x.property).1, fun U => ?_⟩
    have hval := congrFun (congrArg Subtype.val h) U
    rw [tateNegOneDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    have := (Submodule.Quotient.mk_eq_zero _).mp hval
    simpa [Submodule.mem_comap] using this
  · intro h
    apply Subtype.ext; funext U
    rw [tateNegOneDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (by simpa [Submodule.mem_comap] using ((mem_augLimit A).mp h).2 U)

-- **`cf:universal-norms-lc` (ii), surjectivity half.** `tateNegOneDiag_surjective`
-- and the induced iso `tateNegOne_iso_quot : Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C` are proved
-- by the König compact-fibre argument in `CFT/ClassFormations/NegOneSurjective.lean`
-- (it consumes the fibre inverse system in `NegOneFibreSystem.lean`, which imports
-- this file, so the proof lives downstream to avoid an import cycle — exactly as
-- (iii) `universalNorms_limit_surjective` lives in `UNSurjective.lean`). The fibres
-- of `tateNegOneDiag` live in *different* spaces `{}_{N_{G/U}}C^U` as `U` varies,
-- so unlike the degree-`0` case (`tateZeroDiag_surjective`, a single-space Cantor
-- intersection) the cofiltered-limit lemma is genuinely required here.
-- blueprint.tex cf:universal-norms-lc (`𝔫_G C → Θ⁻¹(G,C)` onto)

-- `cf:universal-norms-lc` (iii) — surjectivity of `layerNormLimitToUniversal`,
-- `universalNorms_limit_surjective`, is proved by the König compact-fibre
-- argument in `CFT/ClassFormations/UNSurjective.lean` (it consumes the fibre
-- inverse system in `UNFibreSystem.lean`, which imports this file, so the proof
-- lives downstream to avoid an import cycle).

end TateLimits

end ClassFieldTheory
