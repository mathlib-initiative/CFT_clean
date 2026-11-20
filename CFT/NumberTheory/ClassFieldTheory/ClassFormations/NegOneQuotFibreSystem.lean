/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneQuotResidualCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFlexibilityLimit


/-!
# Part 9: the `i = -1` residual norm-kernel-quotient fibre inverse system

This module assembles, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`), a `FlexibleFamily A` (`F`) and a coherent target
family `z ∈ F.flexTateNegOneLimitSub`, the nonempty compact Hausdorff **fibre
inverse system** feeding the topological König lemma that discharges the
`i = -1` `A(U)`-side surjectivity `negOneQuotProj_surjective`
(`NegOneFlexibilityCompare.lean`, task `class-formations-5-3-3-1-2-2-1-1-2`).
Blueprint `\label{cf:flexibility}` (blueprint.tex ~7404–7427, the `i = -1`
augmentation/norm-kernel identification).

It is the degree-`(-1)`, residual-`A(U)`-side analogue of the `negOneFibreFunctor`
of `CFT/ClassFormations/NegOneFibreSystem.lean` (the universal `A^U`-side
norm-kernel fibre system) and of the `flexTateZeroFibreFunctor` of
`CFT/ClassFormations/DegreeZeroFlexibilityFibreSystem.lean` (the degree-`0`
residual-invariants fibre system), built verbatim on top of the residual
norm-kernel compact-Hausdorff layer API of
`CFT/ClassFormations/NegOneQuotResidualCompact.lean`
(`negOneQuotKerTopology`, `negOneQuotKer_compactSpace`, `negOneQuotKer_t2Space`,
`negOneQuotAugSub_isClosed`, `residualCoinvariantsKer_isClosed`).

Instead of a preimage of a *value* under `N_{G/U}`, the fibre here is a coset of
the augmentation submodule `I_{G/U}A(U)` inside the residual norm kernel
`{}_{N_{G/U}}A(U)` — the preimage of the target component `z_U` under the
finite-layer degree-`(-1)` quotient map
`mk : {}_{N_{G/U}}A(U) → Θ⁻¹(G/U, A(U)) = layerTateNegOneQuot U`.

## Index category

As in `negOneFibreFunctor`, the index category is `OpenNormalSubgroup G` with the
order category structure (`Preorder.smallCategory`): a morphism `V ⟶ U` is
`V ≤ U`, so the functor's action runs in the covariant norm direction `N_{U/V}`
(`negOneQuotKerTransition`) and sections are coherent norm families.

## Contents

* `negOneQuotKerTransition h` — the residual norm-kernel transition
  `{}_{N_{G/V}}A(V) → {}_{N_{G/U}}A(U)` (`restrictedCoeffNormKer` at `S_· = F.sub ·`),
  with `negOneQuotKerTransition_self` / `negOneQuotKerTransition_comp` and
  continuity `continuous_negOneQuotKerTransition`.
* `negOneQuotTargetComp z U`, `negOneQuotTargetComp_coherent`.
* `negOneQuotFibreSet z U := { y | mk y = z_U }`, its `nonempty`/`isClosed` facts.
* `negOneQuotFibreFunctor hlc F z : OpenNormalSubgroup G ⥤ TopCat`.
* Per-object König inputs: `negOneQuotFibreFunctor_obj_{nonempty,compactSpace,t2Space}`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)

/-! ## The residual norm-kernel transition -/

/-- The residual norm-kernel transition `N_{U/V} : {}_{N_{G/V}}A(V) → {}_{N_{G/U}}A(U)`
for `V ≤ U`: the restricted coefficient norm `restrictedCoeffNormKer` instantiated
at `S_· = F.sub ·`.  This is the numerator half of `negOneSubTransition` (whose
`mapQ` it induces).  Residual analogue of `normKerTransition`. -/
-- blueprint.tex cf:flexibility (i = -1 residual norm-kernel transition)
-- `@[implicit_reducible]`: `restrictedCoeffNormKer` instantiated at `S_· = F.sub ·`, a
-- transparent specialisation.
@[implicit_reducible]
noncomputable def negOneQuotKerTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ContinuousCohomology.normKer (F.residualRep V) →ₗ[k]
      ContinuousCohomology.normKer (F.residualRep U) :=
  restrictedCoeffNormKer h (F.sub V) (F.sub U) (F.sub_le_comap V) (F.sub_le_comap U)
    (F.transition_le h)

/-- **Underlying value of the residual norm-kernel transition**: `N_{U/V}` on the
`A(U)`-value is the residual coefficient norm transition `residualNormTransitionMap`. -/
theorem negOneQuotKerTransition_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (y : ContinuousCohomology.normKer (F.residualRep V)) :
    ((F.negOneQuotKerTransition h y : ContinuousCohomology.normKer (F.residualRep U))
        : F.residualRep U)
      = F.residualNormTransitionMap h (y : F.residualRep V) :=
  rfl

/-- **The transition on quotient classes**: `negOneSubTransition h` sends the class
of `y` to the class of `negOneQuotKerTransition h y` (it is `Submodule.mapQ` of the
restricted coefficient norm).  Residual analogue of `tateZeroSubTransition_mk`. -/
theorem negOneSubTransition_mk {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (y : ContinuousCohomology.normKer (F.residualRep V)) :
    (F.negOneSubTransition h).hom (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (F.negOneQuotKerTransition h y) := by
  rw [negOneSubTransition, ModuleCat.hom_ofHom, Submodule.mapQ_apply]
  rfl

/-- **Self law** for the residual norm-kernel transition: `N_{U/U} = id`. -/
theorem negOneQuotKerTransition_self (U : OpenNormalSubgroup G) :
    F.negOneQuotKerTransition (le_refl U) = LinearMap.id := by
  apply LinearMap.ext; intro y; apply Subtype.ext
  rw [negOneQuotKerTransition_coe, LinearMap.id_apply]
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe]
  exact layerNormTransition_self y.val.val

/-- **Composition law** for the residual norm-kernel transition. -/
theorem negOneQuotKerTransition_comp {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    (F.negOneQuotKerTransition h₂).comp (F.negOneQuotKerTransition h₁)
      = F.negOneQuotKerTransition (h₁.trans h₂) := by
  apply LinearMap.ext; intro y; apply Subtype.ext
  rw [LinearMap.comp_apply, negOneQuotKerTransition_coe, negOneQuotKerTransition_coe,
    negOneQuotKerTransition_coe]
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe, F.residualNormTransitionMap_coe,
    F.residualNormTransitionMap_coe]
  exact layerNormTransition_comp h₁ h₂ y.val.val

/-- **Continuity of the residual norm-kernel transition** for the norm-kernel
subspace topologies.  On `A(U)`-values it is the residual coefficient norm
transition `residualNormTransitionMap` (`negOneQuotKerTransition_coe`), continuous
by `continuous_residualNormTransitionMap`.  Residual analogue of the continuity
step inside `negOneFibreFunctor`. -/
-- blueprint.tex cf:flexibility (i = -1 residual norm-kernel transition continuous)
theorem continuous_negOneQuotKerTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (negOneQuotKerTopology hlc F V) (negOneQuotKerTopology hlc F U)
      ⇑(F.negOneQuotKerTransition h) := by
  let tKV : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep V)) :=
    negOneQuotKerTopology hlc F V
  let tCV : TopologicalSpace ↥(F.residualRep V) := flexCoeffTopology hlc F V
  let tCU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  refine continuous_induced_rng.mpr ?_
  have hcomp : (Subtype.val :
          ↥(ContinuousCohomology.normKer (F.residualRep U)) → ↥(F.residualRep U))
        ∘ ⇑(F.negOneQuotKerTransition h)
      = ⇑(F.residualNormTransitionMap h)
        ∘ (Subtype.val :
            ↥(ContinuousCohomology.normKer (F.residualRep V)) → ↥(F.residualRep V)) := by
    funext y
    exact F.negOneQuotKerTransition_coe h y
  change @Continuous _ _ tKV tCU
    ((Subtype.val : ↥(ContinuousCohomology.normKer (F.residualRep U)) → _)
      ∘ ⇑(F.negOneQuotKerTransition h))
  rw [hcomp]
  have hval : @Continuous _ _ tKV tCV
      (Subtype.val : ↥(ContinuousCohomology.normKer (F.residualRep V)) → ↥(F.residualRep V)) :=
    @continuous_induced_dom _ _ _ tCV
  exact (continuous_residualNormTransitionMap hlc F h).comp hval

/-! ## The target component and its coherence -/

/-- The target `U`-component `z_U ∈ layerTateNegOneQuot U =
{}_{N_{G/U}}A(U) / I_{G/U}A(U)` of a coherent family `z ∈ F.flexTateNegOneLimitSub`.
Residual-`A(U)` degree-`(-1)` analogue of `negOneTargetComp`. -/
-- blueprint.tex cf:flexibility (target component z_U, i = -1 residual)
@[implicit_reducible]
def negOneQuotTargetComp (z : ↥(F.flexTateNegOneLimitSub)) (U : OpenNormalSubgroup G) :
    F.layerTateNegOneQuot U :=
  z.val (OrderDual.toDual U)

/-- **Coherence of the target family `z`**: `N_{U/V}` (as the degree-`(-1)`
modified-deflation transition `negOneSubTransition`) carries `z_V` to `z_U` for
`V ≤ U`, read off the inverse-limit membership `z ∈ flexTateNegOneLimitSub`.
Residual-`A(U)` degree-`(-1)` analogue of `negOneTargetComp_coherent`. -/
-- blueprint.tex cf:flexibility (z coherent under the transition, i = -1 residual)
theorem negOneQuotTargetComp_coherent (z : ↥(F.flexTateNegOneLimitSub))
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (F.negOneSubTransition h).hom (F.negOneQuotTargetComp z V)
      = F.negOneQuotTargetComp z U := by
  have hh : OrderDual.toDual U ≤ OrderDual.toDual V := OrderDual.toDual_le_toDual.mpr h
  exact (F.mem_flexTateNegOneLimit.mp (F.mem_flexTateNegOneLimitSub.mp z.property)) hh

/-! ## The fibre set -/

/-- The fibre-defining set inside the residual norm kernel `{}_{N_{G/U}}A(U)`: the
set of `y` whose degree-`(-1)` class `mk y ∈ layerTateNegOneQuot U` equals `z_U`.
It is a coset of the augmentation submodule `I_{G/U}A(U)`.  Carried with the
subspace topology `negOneQuotKerTopology hlc F U`.  Residual-`A(U)` degree-`(-1)`
analogue of `negOneFibreSet`. -/
-- blueprint.tex cf:flexibility (fibre = mk⁻¹({z_U}) ⊆ {}_N A(U), i = -1 residual)
def negOneQuotFibreSet (z : ↥(F.flexTateNegOneLimitSub)) (U : OpenNormalSubgroup G) :
    Set ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
  {y | Submodule.Quotient.mk y = F.negOneQuotTargetComp z U}

/-- Membership in the fibre set (the unfolding point of `negOneQuotFibreSet`). -/
theorem mem_negOneQuotFibreSet {z : ↥(F.flexTateNegOneLimitSub)} {U : OpenNormalSubgroup G}
    {y : ↥(ContinuousCohomology.normKer (F.residualRep U))} :
    y ∈ F.negOneQuotFibreSet z U ↔
      (Submodule.Quotient.mk y : F.layerTateNegOneQuot U) = F.negOneQuotTargetComp z U :=
  Iff.rfl

/-- The fibre is **nonempty**: the finite-layer degree-`(-1)` quotient map
`mk : {}_{N_{G/U}}A(U) → layerTateNegOneQuot U` is surjective. -/
-- blueprint.tex cf:flexibility (fibre nonempty, i = -1 residual)
theorem negOneQuotFibreSet_nonempty (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G) :
    (F.negOneQuotFibreSet z U).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (F.negOneQuotTargetComp z U)
  exact ⟨y₀, F.mem_negOneQuotFibreSet.mpr hy₀⟩

/-- The fibre is **closed** in the residual norm kernel: fixing a representative
`y₀`, the fibre is the coset `y₀ + I_{G/U}A(U)`, i.e. the preimage of the closed
augmentation submodule `Coinvariants.ker (F.residualRep U).ρ`
(`residualCoinvariantsKer_isClosed`) under the continuous map
`y ↦ (y - y₀ : A(U))`.  Residual-`A(U)` degree-`(-1)` analogue of
`negOneFibreSet_isClosed`. -/
-- blueprint.tex cf:flexibility (fibre closed, i = -1 residual)
theorem negOneQuotFibreSet_isClosed (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (negOneQuotKerTopology hlc F U) (F.negOneQuotFibreSet z U) := by
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  let tK : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
    negOneQuotKerTopology hlc F U
  have : @IsTopologicalAddGroup _ tU _ := flexCoeffTopology_isTopologicalAddGroup hlc F U
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (F.negOneQuotTargetComp z U)
  have hcont : @Continuous _ _ tK tU
      (fun y : ContinuousCohomology.normKer (F.residualRep U) =>
        (y : F.residualRep U) - (y₀ : F.residualRep U)) :=
    (@continuous_induced_dom _ _ _ tU).sub continuous_const
  have hset : F.negOneQuotFibreSet z U
      = (fun y : ContinuousCohomology.normKer (F.residualRep U) =>
          (y : F.residualRep U) - (y₀ : F.residualRep U)) ⁻¹'
        (SetLike.coe (Coinvariants.ker (F.residualRep U).ρ)) := by
    ext y
    rw [mem_negOneQuotFibreSet, Set.mem_preimage, SetLike.mem_coe]
    rw [← hy₀, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      AddSubgroupClass.coe_sub]
  rw [hset]
  exact (residualCoinvariantsKer_isClosed hlc F U hcl).preimage hcont

/-! ## The fibre transition -/

/-- The transition `N_{U/V}` (`negOneQuotKerTransition`) takes the fibre over `V`
into the fibre over `U`, by coherence of `z` under `negOneSubTransition`
(`negOneQuotTargetComp_coherent`) together with `negOneSubTransition_mk`.
Residual-`A(U)` degree-`(-1)` analogue of `negOneFibreMap_mem`. -/
-- blueprint.tex cf:flexibility (transition into fibre, i = -1 residual)
theorem negOneQuotFibreMap_mem {z : ↥(F.flexTateNegOneLimitSub)}
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    {y : ContinuousCohomology.normKer (F.residualRep V)}
    (hy : y ∈ F.negOneQuotFibreSet z V) :
    F.negOneQuotKerTransition h y ∈ F.negOneQuotFibreSet z U := by
  rw [mem_negOneQuotFibreSet] at hy ⊢
  rw [← F.negOneSubTransition_mk h, hy, F.negOneQuotTargetComp_coherent z h]

/-! ## The fibre functor -/

/-- The fibre object as a bundled topological space: the subspace
`↥(negOneQuotFibreSet z U)` of the residual norm kernel `{}_{N_{G/U}}A(U)`, with
the induced level-compact topology. -/
-- blueprint.tex cf:flexibility (fibre object, i = -1 residual)
@[implicit_reducible]
noncomputable def negOneQuotFibreObj (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
    negOneQuotKerTopology hlc F U
  TopCat.of ↥(F.negOneQuotFibreSet z U)

/-- The **fibre functor** `OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(negOneQuotFibreSet z U)` (with the norm-kernel subspace topology) and a
morphism `V ⟶ U` (`V ≤ U`) to the norm transition `negOneQuotKerTransition N_{U/V}`
restricted to the fibres — well defined into `negOneQuotFibreSet z U` by
`negOneQuotFibreMap_mem`, continuous via `continuous_negOneQuotKerTransition`.
Functoriality (`map_id`, `map_comp`) reduces to `negOneQuotKerTransition_self` /
`negOneQuotKerTransition_comp`.  Residual-`A(U)` degree-`(-1)` analogue of
`negOneFibreFunctor`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1 residual)
@[implicit_reducible]
noncomputable def negOneQuotFibreFunctor (z : ↥(F.flexTateNegOneLimitSub)) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := F.negOneQuotFibreObj hlc z U
  map {V U} f :=
    letI tV : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep V)) :=
      negOneQuotKerTopology hlc F V
    letI tU : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
      negOneQuotKerTopology hlc F U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨F.negOneQuotKerTransition (leOfHom f) y.val,
            F.negOneQuotFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          have hfin : Continuous (fun y : ↥(F.negOneQuotFibreSet z V) =>
              (F.negOneQuotKerTransition (leOfHom f) y.val :
                ContinuousCohomology.normKer (F.residualRep U))) :=
            (continuous_negOneQuotKerTransition hlc F (leOfHom f)).comp
              continuous_induced_dom
          exact hfin.subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    refine Subtype.ext ?_
    exact LinearMap.congr_fun (F.negOneQuotKerTransition_self U) y.val
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    refine Subtype.ext ?_
    exact (LinearMap.congr_fun
      (F.negOneQuotKerTransition_comp (leOfHom f) (leOfHom g)) y.val).symm

/-! ## Per-object König inputs -/

/-- Each fibre object is **nonempty** (`negOneQuotFibreSet_nonempty`). -/
-- blueprint.tex cf:flexibility (fibre nonempty, i = -1 residual)
theorem negOneQuotFibreFunctor_obj_nonempty (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G) :
    Nonempty ((F.negOneQuotFibreFunctor hlc z).obj U) :=
  (F.negOneQuotFibreSet_nonempty z U).to_subtype

/-- Each fibre object is a **compact space**: a closed subset
(`negOneQuotFibreSet_isClosed`) of the compact residual norm kernel
(`negOneQuotKer_compactSpace`). -/
-- blueprint.tex cf:flexibility (fibre compact, i = -1 residual)
theorem negOneQuotFibreFunctor_obj_compactSpace (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    CompactSpace ((F.negOneQuotFibreFunctor hlc z).obj U) := by
  let tK : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
    negOneQuotKerTopology hlc F U
  have : @CompactSpace _ tK := negOneQuotKer_compactSpace hlc F U hcl
  have hcompact : @IsCompact _ tK (F.negOneQuotFibreSet z U) :=
    (F.negOneQuotFibreSet_isClosed hlc z U hcl).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff residual norm
kernel (`negOneQuotKer_t2Space`). -/
-- blueprint.tex cf:flexibility (fibre Hausdorff, i = -1 residual)
theorem negOneQuotFibreFunctor_obj_t2Space (z : ↥(F.flexTateNegOneLimitSub))
    (U : OpenNormalSubgroup G) :
    T2Space ((F.negOneQuotFibreFunctor hlc z).obj U) := by
  let tK : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
    negOneQuotKerTopology hlc F U
  have : @T2Space _ tK := negOneQuotKer_t2Space hlc F U
  exact inferInstanceAs (T2Space ↥(F.negOneQuotFibreSet z U))

end FlexibleFamily

end ClassFieldTheory
