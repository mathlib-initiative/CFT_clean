/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFlexibilityLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneNormKernelLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityAugLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneQuotFibreSystem

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: A(U)-side degree-`(-1)` `varprojlim`-commutes-with-quotient comparison

Task `class-formations-5-3-3-1-2-2`.  This module is the degree-`(-1)`, `A(U)`-side
analogue of the `i = 0` "limit-commutes-with-quotient" comparison layer
(`DegreeZeroFlexibilityCompare.lean` + `tateZeroLinearQuotEquiv` in
`TateProfiniteZeroIsoQuot.lean`).  Blueprint `\label{cf:flexibility}`
(blueprint.tex ~7404–7427, the `i = -1` augmentation/norm-kernel identification).

It provides:

* `FlexibleFamily.augLimitSub_le_negOneLimitOverSub F` — the sub-relation
  `F.augLimitSub ≤ F.negOneLimitOverSub` needed for the quotient sense, mirroring
  `augLimit_le_negOneLimit` (`UniversalNormLimits.lean`).
* `FlexibleFamily.negOneLimitOverSubMod` / `augLimitSubMod` — the `Submodule k`
  refinements of `negOneLimitOverSub` / `augLimitSub` (the norm transitions
  `layerNormTransition` are `k`-linear, so the coherent-family carriers are
  `k`-submodules of the product, not merely additive subgroups).
* `FlexibleFamily.augLimitSubMod_le_negOneLimitOverSubMod F` — the `Submodule k`
  form of the sub-relation.
* `FlexibleFamily.negOneLimitCommQuotEquiv F` — the `k`-linear equiv
  `↥(F.flexTateNegOneLimitSub) ≃ₗ[k] (↥negOneLimitOverSubMod ⧸ augLimitSubMod)`,
  i.e. the statement that `varprojlim` commutes with the per-layer quotient
  `normKer(A(U)) ⧸ augSub(A(U))`.  Its proof is deferred (see below).

## Reuse

Reuses `FlexibleFamily.{flexTateNegOneLimitSub, negOneLimitOverSub,
negOneLimitOverSub_eq, augLimitSub, augSubLayer, augSubLayer_le_augSub}` and
`ClassFieldTheory.{negOneLimit, layerNormLimit, augSub_le_normKer,
mem_AddInvLim}`.  No new norm machinery is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- **Deliverable 1: `F.augLimitSub ≤ F.negOneLimitOverSub`.** Every coherent
augmentation thread `x ∈ varprojlim_U aug_{G/U} A(U)` lies in the norm-kernel
sub-limit `varprojlim_U ({}_{N_{G/U}}A^U over A(U))`.  Componentwise
`augSubLayer ≤ augSub ≤ normKer` (`augSubLayer_le_augSub`, `augSub_le_normKer`)
puts `x` in `negOneLimit A`; and by `negOneLimitOverSub_eq` every `negOneLimit`
thread already lands in each `A(U) = F.sub U`, so `x ∈ negOneLimitOverSub`.
Mirror `augLimit_le_negOneLimit`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
theorem augLimitSub_le_negOneLimitOverSub :
    F.augLimitSub ≤ F.negOneLimitOverSub := by
  rw [F.negOneLimitOverSub_eq]
  intro x hx
  obtain ⟨hx1, hx2⟩ := F.mem_augLimitSub.mp hx
  exact (mem_negOneLimit A).mpr ⟨hx1, fun U =>
    augSub_le_normKer A _ (F.augSubLayer_le_augSub (OrderDual.ofDual U) (hx2 U))⟩

/-- The `Submodule k` refinement of `F.negOneLimitOverSub`: the norm-kernel
sub-limit `varprojlim_U ({}_{N_{G/U}}A^U over A(U))` carrying its native
`k`-module structure (the transition maps `layerNormTransition` are `k`-linear).
Underlying set is defeq to `negOneLimitOverSub`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
noncomputable def negOneLimitOverSubMod :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := F.negOneLimitOverSub
  zero_mem' := (F.negOneLimitOverSub).zero_mem
  add_mem' hx hy := (F.negOneLimitOverSub).add_mem hx hy
  smul_mem' c x hx := by
    refine ⟨⟨?_, fun U => (normKer A _).smul_mem c (hx.1.2 U)⟩,
      fun U => (F.sub _).smul_mem c (hx.2 U)⟩
    intro i j h
    have hxij := (mem_AddInvLim.mp hx.1.1) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

theorem mem_negOneLimitOverSubMod {x} :
    x ∈ F.negOneLimitOverSubMod ↔ x ∈ F.negOneLimitOverSub := Iff.rfl

/-- A `negOneLimitOverSubMod` thread is coherent for the norm transitions (through the
`mem_` API, without unfolding the carriers). -/
theorem negOneLimitOverSubMod_mem_layerNormLimit (x : ↥(F.negOneLimitOverSubMod)) :
    x.val ∈ layerNormLimit A :=
  ((mem_negOneLimit A).mp (F.mem_negOneLimitOverSub.mp (F.mem_negOneLimitOverSubMod.mp
      x.property)).1).1

/-- The components of a `negOneLimitOverSubMod` thread lie in the ambient norm kernels. -/
theorem negOneLimitOverSubMod_mem_normKer (x : ↥(F.negOneLimitOverSubMod))
    (U : (OpenNormalSubgroup G)ᵒᵈ) : x.val U ∈ normKer A (OrderDual.ofDual U) :=
  ((mem_negOneLimit A).mp (F.mem_negOneLimitOverSub.mp (F.mem_negOneLimitOverSubMod.mp
      x.property)).1).2 U

/-- The components of a `negOneLimitOverSubMod` thread lie in `A(U) = F.sub U`. -/
theorem negOneLimitOverSubMod_mem_sub (x : ↥(F.negOneLimitOverSubMod))
    (U : (OpenNormalSubgroup G)ᵒᵈ) : x.val U ∈ F.sub (OrderDual.ofDual U) :=
  (F.mem_negOneLimitOverSub.mp (F.mem_negOneLimitOverSubMod.mp x.property)).2 U

/-- The `Submodule k` refinement of `F.augLimitSub`: the augmentation sub-limit
`varprojlim_U aug_{G/U} A(U)` carrying its native `k`-module structure.
Underlying set is defeq to `augLimitSub`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
noncomputable def augLimitSubMod :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := F.augLimitSub
  zero_mem' := (F.augLimitSub).zero_mem
  add_mem' hx hy := (F.augLimitSub).add_mem hx hy
  smul_mem' c x hx := by
    refine ⟨?_, fun U => (F.augSubLayer _).smul_mem c (hx.2 U)⟩
    intro i j h
    have hxij := (mem_AddInvLim.mp hx.1) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

theorem mem_augLimitSubMod {x} :
    x ∈ F.augLimitSubMod ↔ x ∈ F.augLimitSub := Iff.rfl

/-- **Deliverable 1, `Submodule k` form: `augLimitSubMod ≤ negOneLimitOverSubMod`.**
The `Submodule k` version of `augLimitSub_le_negOneLimitOverSub` (same carriers). -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
theorem augLimitSubMod_le_negOneLimitOverSubMod :
    F.augLimitSubMod ≤ F.negOneLimitOverSubMod :=
  fun _ hx => F.mem_negOneLimitOverSubMod.mpr
    (F.augLimitSub_le_negOneLimitOverSub (F.mem_augLimitSubMod.mp hx))

/-- The augmentation sub-limit as a `Submodule k` of the norm-kernel sub-limit
`↥(negOneLimitOverSubMod)`, via the sub-relation
`augLimitSubMod_le_negOneLimitOverSubMod`.  This is the denominator against which
the quotient of deliverable 2 is formed. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
-- `@[implicit_reducible]`: a transparent wrapper — `Submodule.comap` of the named `augLimitSubMod`
-- along the named subtype.
@[implicit_reducible]
noncomputable def augLimitSubModOver :
    Submodule k ↥(F.negOneLimitOverSubMod) :=
  F.augLimitSubMod.comap (F.negOneLimitOverSubMod).subtype

/-- Per-layer numerator membership: for a coherent norm-kernel thread `x`
whose components lie in `A(U) = F.sub U`, the component `x_U`, viewed as an
element of the residual representation `A(U)`, lies in the residual norm kernel
`{}_{N_{G/U}}A(U)`.  Reduces to the ambient membership `x_U ∈ {}_{N_{G/U}}A^U`
(`x.2.1.2`) through `mem_normKer_subrepresentation`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
theorem negOneQuot_mem (x : ↥(F.negOneLimitOverSubMod))
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (⟨x.val U, x.property.2 U⟩ : F.residualRep (OrderDual.ofDual U)) ∈
      ContinuousCohomology.normKer (F.residualRep (OrderDual.ofDual U)) :=
  (mem_normKer_subrepresentation (Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup)
    (F.sub (OrderDual.ofDual U)) (F.sub_le_comap (OrderDual.ofDual U))
    ⟨x.val U, F.negOneLimitOverSubMod_mem_sub x U⟩).mpr (F.negOneLimitOverSubMod_mem_normKer x U)

/-- The per-layer quotient representative of a thread component: the class of
`x_U ∈ {}_{N_{G/U}}A(U)` in `layerTateNegOneQuot U = {}_{N_{G/U}}A(U) / I_{G/U}A(U)`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
-- `@[implicit_reducible]`: a transparent wrapper — the class `Submodule.Quotient.mk` of the named
-- representative (the membership arguments are proofs).
@[implicit_reducible]
noncomputable def negOneQuotComp (x : ↥(F.negOneLimitOverSubMod))
    (U : (OpenNormalSubgroup G)ᵒᵈ) : F.layerTateNegOneQuot (OrderDual.ofDual U) :=
  Submodule.Quotient.mk ⟨⟨x.val U, x.property.2 U⟩, F.negOneQuot_mem x U⟩

/-- The per-layer representatives of a thread are coherent for the concrete
quotient inverse system `negOneSubTransition`: the underlying value of
`restrictedCoeffNormKer` on `x_V` is `N_{U/V}(x_V) = x_U` by the norm-limit
coherence of the thread, so the classes agree. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
theorem negOneQuotComp_mem (x : ↥(F.negOneLimitOverSubMod)) :
    (fun U => F.negOneQuotComp x U) ∈ F.flexTateNegOneLimitSub := by
  rw [mem_flexTateNegOneLimitSub, mem_flexTateNegOneLimit]
  intro i j h
  -- coherence of the norm-transition thread: `N_{U/V}(x_j) = x_i`
  have hcoh := (mem_layerNormLimit A).mp (F.negOneLimitOverSubMod_mem_layerNormLimit x) h
  rw [negOneSubTransition]
  simp only [ModuleCat.hom_ofHom]
  rw [negOneQuotComp, negOneQuotComp, Submodule.mapQ_apply]
  congr 1
  exact Subtype.ext (Subtype.ext hcoh)

/-- **The forward projection map**
`varprojlim_U ({}_{N}A^U over A(U)) → varprojlim_U Θ⁻¹(G/U,A(U))`:
send a coherent norm-kernel thread `(x_U)_U` to the coherent thread of its
per-layer classes `(⟦x_U⟧)_U`.  `k`-linear; its kernel is `augLimitSubModOver`
and (deferred) it is surjective, giving the `varprojlim`-commutes-with-quotient
equiv. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
noncomputable def negOneQuotProj :
    ↥(F.negOneLimitOverSubMod) →ₗ[k] ↥(F.flexTateNegOneLimitSub) where
  toFun x := ⟨fun U => F.negOneQuotComp x U, F.negOneQuotComp_mem x⟩
  map_add' x y := by
    apply Subtype.ext; funext U
    change F.negOneQuotComp (x + y) U = F.negOneQuotComp x U + F.negOneQuotComp y U
    rw [negOneQuotComp, negOneQuotComp, negOneQuotComp, ← Submodule.Quotient.mk_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext; funext U
    change F.negOneQuotComp (c • x) U = c • F.negOneQuotComp x U
    rw [negOneQuotComp, negOneQuotComp, ← Submodule.Quotient.mk_smul]
    rfl

@[simp]
theorem negOneQuotProj_apply_coe (x : ↥(F.negOneLimitOverSubMod))
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (F.negOneQuotProj x).val U = F.negOneQuotComp x U := rfl

/-- **Kernel of the forward projection is the augmentation sub-limit.**  A thread
maps to zero iff every component class `⟦x_U⟧` vanishes, i.e. every `x_U` lies in
the augmentation submodule `aug_{G/U}A(U) = augSubLayer U`; that is exactly
membership in `augLimitSubModOver`. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
theorem negOneQuotProj_ker :
    LinearMap.ker (F.negOneQuotProj) = F.augLimitSubModOver := by
  ext x
  rw [LinearMap.mem_ker, augLimitSubModOver, Submodule.mem_comap,
    Submodule.subtype_apply, mem_augLimitSubMod, F.mem_augLimitSub]
  constructor
  · intro hx
    refine ⟨F.negOneLimitOverSubMod_mem_layerNormLimit x, fun U => ?_⟩
    -- `⟦x_U⟧ = 0` gives `⟨x_U,_⟩ ∈ I_{G/U}A(U)`, hence `x_U ∈ augSubLayer U`
    have hU : F.negOneQuotComp x U = 0 := by
      have h0 := congrFun (congrArg Subtype.val hx) U
      rwa [negOneQuotProj_apply_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
    rw [negOneQuotComp, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply] at hU
    rw [augSubLayer, Submodule.mem_map]
    exact ⟨⟨x.val U, F.negOneLimitOverSubMod_mem_sub x U⟩, hU, F.layerIncl_apply _ _⟩
  · intro hx
    apply Subtype.ext; funext U
    rw [negOneQuotProj_apply_coe, ZeroMemClass.coe_zero, Pi.zero_apply, negOneQuotComp,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    -- `x_U ∈ augSubLayer U = (I_{G/U}A(U)).map layerIncl`, so `⟨x_U,_⟩ ∈ I_{G/U}A(U)`
    have hxU := hx.2 U
    rw [augSubLayer, Submodule.mem_map] at hxU
    obtain ⟨z, hz, hzeq⟩ := hxU
    rw [layerIncl_apply] at hzeq
    have hval : (⟨x.val U, F.negOneLimitOverSubMod_mem_sub x U⟩ :
        F.residualRep (OrderDual.ofDual U)) = z :=
      Subtype.ext hzeq.symm
    exact hval ▸ hz

/-- **Surjectivity of the forward projection: `varprojlim` commutes with the
per-layer quotient (the deep half).**  Every coherent thread of quotient classes
`(⟦x_U⟧)_U ∈ flexTateNegOneLimitSub` is the image of a *coherent* lift
`(x_U)_U ∈ negOneLimitOverSub`.  This is the inverse-limit-surjectivity content
(choosing coherent representatives modulo the augmentation sub-limit). -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
-- Long proof (≈49 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: one application of
--   `nonempty_sections_of_compact_t2_cofiltered_system` to the residual fibre system (five
--   hypotheses), then the section is read back as a thread:
--   components in `A(U)`, in the norm kernel, and coherent (`hlim`, the only non-trivial step).
-- * General lemma to extract, or a construction to fix?  The fibre-system facts are already
--   extracted in NegOneQuotFibreSystem; `hlim` is specific to this fibre functor.  Same shape as
--   `tateNegOneDiag_surjective` (NegOneSurjective).  No construction problem.
-- * Strategy suboptimal or circular?  Not circular; it is the blueprint's compactness argument.
theorem negOneQuotProj_surjective (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    Function.Surjective (F.negOneQuotProj) := by
  intro z
  -- the residual norm-kernel-quotient fibre system as a `Type u` cofiltered system
  set S := F.negOneQuotFibreFunctor hlc z ⋙ forget TopCat with hS
  have hsec : S.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system S
      (fun V => (F.negOneQuotFibreFunctor hlc z).obj V |>.str)
      (fun V => F.negOneQuotFibreFunctor_obj_compactSpace hlc z V hcl)
      (fun V => F.negOneQuotFibreFunctor_obj_t2Space hlc z V)
      (fun V => F.negOneQuotFibreFunctor_obj_nonempty hlc z V)
      (fun {V W} f => ((F.negOneQuotFibreFunctor hlc z).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- reindex the section to the ambient `A^U`-value thread
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => (s (OrderDual.ofDual i)).val.val.val with hx
  -- each component lies in `A(U) = F.sub U`
  have hsub : ∀ i, x i ∈ F.sub (OrderDual.ofDual i) :=
    fun i => (s (OrderDual.ofDual i)).val.val.property
  -- each component lies in the ambient norm kernel `{}_{N_{G/U}}A^U`
  have hnk : ∀ i, x i ∈ normKer A (OrderDual.ofDual i) := fun i =>
    (mem_normKer_subrepresentation (Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)
      (F.sub (OrderDual.ofDual i)) (F.sub_le_comap (OrderDual.ofDual i))
      (s (OrderDual.ofDual i)).val.val).mp
      (s (OrderDual.ofDual i)).val.property
  -- coherence of the thread under the ambient norm transition `layerNormTransition`
  have hlim : x ∈ layerNormLimit A := by
    rw [mem_layerNormLimit]
    intro i j h
    have hVU : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    have key : F.negOneQuotKerTransition hVU (s (OrderDual.ofDual j)).val
        = (s (OrderDual.ofDual i)).val := congrArg (fun w => w.val) hcoh
    have e1 : ((s (OrderDual.ofDual i)).val : F.residualRep (OrderDual.ofDual i))
        = F.residualNormTransitionMap hVU
            ((s (OrderDual.ofDual j)).val : F.residualRep (OrderDual.ofDual j)) := by
      rw [← key]; exact F.negOneQuotKerTransition_coe hVU _
    have e2 := congrArg (fun w : F.residualRep (OrderDual.ofDual i) => w.val) e1
    rw [F.residualNormTransitionMap_coe] at e2
    exact e2.symm
  refine ⟨⟨x, F.mem_negOneLimitOverSubMod.mpr
    (F.mem_negOneLimitOverSub.mpr ⟨(mem_negOneLimit A).mpr ⟨hlim, hnk⟩, hsub⟩)⟩, ?_⟩
  apply Subtype.ext
  funext U
  rw [negOneQuotProj_apply_coe]
  have hmem := F.mem_negOneQuotFibreSet.mp (s (OrderDual.ofDual U)).property
  rw [negOneQuotTargetComp] at hmem
  rw [negOneQuotComp]
  exact hmem

/-- **Deliverable 2: `varprojlim` commutes with the per-layer quotient.** The
`k`-linear equiv identifying the concrete inverse limit of the per-layer quotients
`normKer(A(U)) ⧸ augSub(A(U))` (assembled in `flexTateNegOneLimitSub` from the
per-layer iso `layerTateNegOneSub`) with the quotient of the two inverse limits
`negOneLimitOverSub ⧸ augLimitSub` (formed via the `Submodule k` refinements and
the sub-relation `augLimitSub ≤ negOneLimitOverSub`).  This is the `i = -1`
`A(U)`-side analogue of `tateZeroLinearQuotEquiv`.

The forward map sends a coherent quotient thread `(⟦x_U⟧)_U ∈ flexTateNegOneLimitSub`
to the class of any coherent lift `(x_U)_U ∈ negOneLimitOverSub`; well-definedness
(independence of lifts modulo `augLimitSub`) and bijectivity constitute the
"limit commutes with quotient" content, deferred to the follow-up proof task. -/
-- blueprint.tex cf:flexibility (i = -1 A(U)-side varprojlim-commutes-with-quotient)
-- `@[implicit_reducible]`: a transparent wrapper — a composite of named linear equivalences
-- (`quotKerEquivOfSurjective`, `quotEquivOfEq`).
@[implicit_reducible]
noncomputable def negOneLimitCommQuotEquiv (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    ↥(F.flexTateNegOneLimitSub) ≃ₗ[k]
      (↥(F.negOneLimitOverSubMod) ⧸ F.augLimitSubModOver) :=
  (LinearMap.quotKerEquivOfSurjective (F.negOneQuotProj)
      (F.negOneQuotProj_surjective hlc hcl)).symm.trans
    (Submodule.quotEquivOfEq _ _ (F.negOneQuotProj_ker))

end FlexibleFamily

end ClassFieldTheory
