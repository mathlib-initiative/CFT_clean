/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualInvariantsCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibilityLimit


/-!
# Part 9: the `\UN` degree-`0` residual-sub fibre inverse system

This module assembles, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`), a `UNFlexibleFamily A` (`F`), the closedness premise
`hcl` (see below) and a coherent target family `z ∈ F.flexTateZeroLimit`, the
nonempty compact Hausdorff **fibre inverse system** feeding the topological König
lemma that discharges the `\UN` degree-`0` residual-sub surjectivity for
`\label{cf:universal-norms-lc}` (degree-`0` column).

It is the `\UN` analogue of `FlexibleFamily.flexTateZeroFibreFunctor` of
`CFT/ClassFormations/DegreeZeroFlexibilityFibreSystem.lean` (and of the
`negOneFibreFunctor`/`unFibreFunctor` fibre systems), built verbatim on top of the
`\UN` residual-invariants compact-Hausdorff layer API of
`CFT/ClassFormations/UNResidualInvariantsCompact.lean`
(`unFlexResidualInvariantsTopology`, `unFlexResidualInvariants_compactSpace`,
`unFlexResidualInvariants_t2Space`, `continuous_unResidualInvariantsTransition`,
`unResidualNormSubmodule_isClosed`).

## The `hcl` closedness premise

Exactly as in `UNResidualInvariantsCompact.lean`, compactness of the residual
invariants genuinely needs topological closedness of `A(U) ⊆ A^U`, which the
bundled `UNFlexibleFamily` structure encodes only as `G/U`-invariance (`invt`),
not topological closedness.  So the compactness statements thread the explicit
premise

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`.

## Index category

As in `negOneFibreFunctor`, the index category is `OpenNormalSubgroup G` with the
order category structure (`Preorder.smallCategory`): a morphism `V ⟶ U` is `V ≤ U`,
so the functor's action runs in the covariant norm direction `N_{U/V}`
(`residualInvariantsTransition`) and sections are coherent norm families. We use
the NON-dual order so that `V ≤ U` maps `fibre_V → fibre_U`, exactly as
`negOneFibreFunctor`.

## Contents

* `flexTateZeroTargetComp z U` — the `U`-component `z_U ∈ layerTateZeroSub U`,
  with coherence lemma `flexTateZeroTargetComp_coherent` under
  `tateZeroSubTransition`.
* `flexTateZeroFibreSet z U := { y | Submodule.Quotient.mk y = z_U }`, a coset of
  `normSubmodule (F.residualRep U)` inside the residual invariants.
* `flexTateZeroFibreSet_nonempty`, `flexTateZeroFibreSet_isClosed`.
* `flexTateZeroFibreMap_mem` — the transition carries `fibre_V` into `fibre_U`.
* `flexTateZeroFibreFunctor hlc F hcl z : OpenNormalSubgroup G ⥤ TopCat`.
* Per-object König inputs: `flexTateZeroFibreFunctor_obj_nonempty`,
  `flexTateZeroFibreFunctor_obj_compactSpace`,
  `flexTateZeroFibreFunctor_obj_t2Space`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : UNFlexibleFamily A)

/-! ## The target component and its coherence -/

/-- The target `U`-component `z_U ∈ layerTateZeroSub U = (A(U))^{G/U} /
N_{G/U}(A(U))` of a coherent family `z ∈ F.flexTateZeroLimit`. `\UN` residual-sub
degree-`0` analogue of `negOneTargetComp` and of
`FlexibleFamily.flexTateZeroTargetComp`. -/
-- blueprint.tex cf:universal-norms-lc (target component z_U, UN degree-0 residual-sub)
-- `@[implicit_reducible]`: the evaluation `z.val (toDual U)`, a projection relabel.
@[implicit_reducible]
def flexTateZeroTargetComp (z : F.flexTateZeroLimit) (U : OpenNormalSubgroup G) :
    F.layerTateZeroSub U :=
  z.val (OrderDual.toDual U)

/-- **Coherence of the target family `z`**: `N_{U/V}` (as the degree-`0`
modified-deflation transition `tateZeroSubTransition`) carries `z_V` to `z_U` for
`V ≤ U`, read off the inverse-limit membership `z ∈ flexTateZeroLimit`.
`\UN` analogue of `FlexibleFamily.flexTateZeroTargetComp_coherent`. -/
-- blueprint.tex cf:universal-norms-lc (z coherent under the transition, UN degree-0 residual-sub)
theorem flexTateZeroTargetComp_coherent (z : F.flexTateZeroLimit)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (F.tateZeroSubTransition h).hom (F.flexTateZeroTargetComp z V)
      = F.flexTateZeroTargetComp z U := by
  exact (F.mem_flexTateZeroLimit.mp z.property) (OrderDual.toDual_le_toDual.mpr h)

/-- **The transition on quotient classes**: `tateZeroSubTransition h` sends the
class of `y` to the class of `residualInvariantsTransition h y` (it is
`Submodule.mapQ` of `residualInvariantsTransition`). `\UN` analogue of
`FlexibleFamily.tateZeroSubTransition_mk`. -/
-- blueprint.tex cf:universal-norms-lc (transition on quotient classes, UN degree-0 residual-sub)
theorem tateZeroSubTransition_mk {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (y : (F.residualRep V).ρ.invariants) :
    (F.tateZeroSubTransition h).hom (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (F.residualInvariantsTransition h y) := by
  rw [tateZeroSubTransition, ModuleCat.hom_ofHom, Submodule.mapQ_apply]

/-! ## The fibre set -/

/-- The fibre-defining set inside the residual invariants `(A(U))^{G/U}`: the set
of `y` whose degree-`0` residual class `mk y ∈ layerTateZeroSub U` equals `z_U`.
It is a coset of `normSubmodule (F.residualRep U)`. Carried with the subspace
topology `unFlexResidualInvariantsTopology F hlc U`. `\UN` analogue of
`FlexibleFamily.flexTateZeroFibreSet`. -/
-- blueprint.tex cf:universal-norms-lc (fibre = mk⁻¹({z_U}) ⊆ (A(U))^{G/U}, UN degree-0)
def flexTateZeroFibreSet (z : F.flexTateZeroLimit) (U : OpenNormalSubgroup G) :
    Set (F.residualRep U).ρ.invariants :=
  {y | Submodule.Quotient.mk y = F.flexTateZeroTargetComp z U}

/-- Membership in the fibre (the unfolding point of `flexTateZeroFibreSet`). -/
theorem mem_flexTateZeroFibreSet {z : F.flexTateZeroLimit} {U : OpenNormalSubgroup G}
    {y : (F.residualRep U).ρ.invariants} :
    y ∈ F.flexTateZeroFibreSet z U ↔
      (Submodule.Quotient.mk y : F.layerTateZeroSub U) = F.flexTateZeroTargetComp z U :=
  Iff.rfl

/-- The fibre is **nonempty**: the residual quotient map
`mk : (A(U))^{G/U} → layerTateZeroSub U` is surjective, so some `y₀ ↦ z_U`. -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty, UN degree-0 residual-sub)
theorem flexTateZeroFibreSet_nonempty (z : F.flexTateZeroLimit)
    (U : OpenNormalSubgroup G) :
    (F.flexTateZeroFibreSet z U).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (F.flexTateZeroTargetComp z U)
  exact ⟨y₀, (F.mem_flexTateZeroFibreSet).mpr hy₀⟩

/-- The fibre is **closed** in the residual invariants: fixing a representative
`y₀`, the fibre is the coset `y₀ + normSubmodule (F.residualRep U)`, i.e. the
preimage of the closed `normSubmodule` (`unResidualNormSubmodule_isClosed`) under
the continuous map `y ↦ y - y₀`. `\UN` analogue of
`FlexibleFamily.flexTateZeroFibreSet_isClosed`. -/
-- blueprint.tex cf:universal-norms-lc (fibre closed, UN degree-0 residual-sub)
theorem flexTateZeroFibreSet_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (z : F.flexTateZeroLimit) (U : OpenNormalSubgroup G) :
    @IsClosed _ (unFlexResidualInvariantsTopology F hlc U) (F.flexTateZeroFibreSet z U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    unFlexResidualInvariantsTopology F hlc U
  have : @IsTopologicalAddGroup _ tI _ :=
    unFlexResidualInvariants_isTopologicalAddGroup F hlc U
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (F.flexTateZeroTargetComp z U)
  have hcont : @Continuous _ _ tI tI (fun y : (F.residualRep U).ρ.invariants => y - y₀) :=
    continuous_id.sub continuous_const
  have hset : F.flexTateZeroFibreSet z U
      = (fun y : (F.residualRep U).ρ.invariants => y - y₀) ⁻¹'
        (SetLike.coe (normSubmodule (F.residualRep U))) := by
    ext y
    rw [mem_flexTateZeroFibreSet, Set.mem_preimage, SetLike.mem_coe]
    rw [← hy₀, Submodule.Quotient.eq]
  rw [hset]
  exact (unResidualNormSubmodule_isClosed F hlc U hcl).preimage hcont

/-! ## The fibre transition -/

/-- The transition `N_{U/V}` (`residualInvariantsTransition`) takes the fibre over
`V` into the fibre over `U`, by coherence of `z` under `tateZeroSubTransition`
(`flexTateZeroTargetComp_coherent`) together with `tateZeroSubTransition_mk`.
`\UN` analogue of `FlexibleFamily.flexTateZeroFibreMap_mem`. -/
-- blueprint.tex cf:universal-norms-lc (transition into fibre, UN degree-0 residual-sub)
theorem flexTateZeroFibreMap_mem {z : F.flexTateZeroLimit} {V U : OpenNormalSubgroup G}
    (h : V ≤ U) {y : (F.residualRep V).ρ.invariants} (hy : y ∈ F.flexTateZeroFibreSet z V) :
    F.residualInvariantsTransition h y ∈ F.flexTateZeroFibreSet z U := by
  rw [mem_flexTateZeroFibreSet] at hy ⊢
  rw [← F.tateZeroSubTransition_mk h, hy, F.flexTateZeroTargetComp_coherent z h]

/-! ## The fibre functor -/

/-- The fibre object as a bundled topological space: the subspace
`↥(flexTateZeroFibreSet z U)` of the residual invariants `(A(U))^{G/U}`, with the
induced level-compact topology. -/
-- blueprint.tex cf:universal-norms-lc (fibre object, UN degree-0 residual-sub)
-- `@[implicit_reducible]`: `TopCat.of` the known subspace `↥(flexTateZeroFibreSet z U)`.
@[implicit_reducible]
noncomputable def flexTateZeroFibreObj (z : F.flexTateZeroLimit)
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (F.residualRep U).ρ.invariants :=
    unFlexResidualInvariantsTopology F hlc U
  TopCat.of ↥(F.flexTateZeroFibreSet z U)

/-- The **fibre functor** `OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(flexTateZeroFibreSet z U)` (with the residual-invariants subspace
topology) and a morphism `V ⟶ U` (`V ≤ U`) to the transition
`residualInvariantsTransition N_{U/V}` restricted to the fibres — well defined into
`flexTateZeroFibreSet z U` by `flexTateZeroFibreMap_mem`, continuous via
`continuous_unResidualInvariantsTransition`. Functoriality (`map_id`, `map_comp`)
reduces on underlying values to `residualInvariantsTransition_self` /
`residualInvariantsTransition_comp`. `\UN` analogue of
`FlexibleFamily.flexTateZeroFibreFunctor`. -/
-- blueprint.tex cf:universal-norms-lc (fibre inverse system, UN degree-0 residual-sub)
-- `@[implicit_reducible]`: `Functor.mk` of the known objects `flexTateZeroFibreObj` and the
-- known restricted transitions `residualInvariantsTransition` (the laws are Props).
@[implicit_reducible]
noncomputable def flexTateZeroFibreFunctor (z : F.flexTateZeroLimit) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := F.flexTateZeroFibreObj hlc z U
  map {V U} f :=
    letI tV : TopologicalSpace (F.residualRep V).ρ.invariants :=
      unFlexResidualInvariantsTopology F hlc V
    letI tU : TopologicalSpace (F.residualRep U).ρ.invariants :=
      unFlexResidualInvariantsTopology F hlc U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨F.residualInvariantsTransition (leOfHom f) y.val,
            F.flexTateZeroFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          have hfin : Continuous (fun y : ↥(F.flexTateZeroFibreSet z V) =>
              (F.residualInvariantsTransition (leOfHom f) y.val :
                (F.residualRep U).ρ.invariants)) :=
            (continuous_unResidualInvariantsTransition F hlc (leOfHom f)).comp
              continuous_induced_dom
          exact hfin.subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    refine Subtype.ext ?_
    exact LinearMap.congr_fun (F.residualInvariantsTransition_self U) y.val
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    refine Subtype.ext ?_
    exact (LinearMap.congr_fun
      (F.residualInvariantsTransition_comp (leOfHom f) (leOfHom g)) y.val).symm

/-! ## Per-object König inputs -/

/-- Each fibre object is **nonempty** (`flexTateZeroFibreSet_nonempty`). -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty, UN degree-0 residual-sub)
theorem flexTateZeroFibreFunctor_obj_nonempty (z : F.flexTateZeroLimit)
    (U : OpenNormalSubgroup G) :
    Nonempty ((F.flexTateZeroFibreFunctor hlc z).obj U) :=
  (F.flexTateZeroFibreSet_nonempty z U).to_subtype

/-- Each fibre object is a **compact space**: a closed subset
(`flexTateZeroFibreSet_isClosed`) of the compact residual invariants
(`unFlexResidualInvariants_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (fibre compact, UN degree-0 residual-sub)
theorem flexTateZeroFibreFunctor_obj_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (z : F.flexTateZeroLimit) (U : OpenNormalSubgroup G) :
    CompactSpace ((F.flexTateZeroFibreFunctor hlc z).obj U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    unFlexResidualInvariantsTopology F hlc U
  have : @CompactSpace _ tI := unFlexResidualInvariants_compactSpace F hlc U hcl
  have hcompact : @IsCompact _ tI (F.flexTateZeroFibreSet z U) :=
    (F.flexTateZeroFibreSet_isClosed hlc hcl z U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff residual
invariants (`unFlexResidualInvariants_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (fibre Hausdorff, UN degree-0 residual-sub)
theorem flexTateZeroFibreFunctor_obj_t2Space (z : F.flexTateZeroLimit)
    (U : OpenNormalSubgroup G) :
    T2Space ((F.flexTateZeroFibreFunctor hlc z).obj U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    unFlexResidualInvariantsTopology F hlc U
  have : @T2Space _ tI := unFlexResidualInvariants_t2Space F hlc U
  exact inferInstanceAs (T2Space ↥(F.flexTateZeroFibreSet z U))

end UNFlexibleFamily

end ClassFieldTheory
