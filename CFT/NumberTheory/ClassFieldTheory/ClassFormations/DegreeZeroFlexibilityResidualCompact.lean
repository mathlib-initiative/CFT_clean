/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility


/-!
# Part 9: compact-Hausdorff topology on the residual invariants `(A(U))^{G/U}`

This module builds the residual-sub compact-Hausdorff **layer** API that the
degree-`0` residual-sub fibre inverse system needs (blueprint
`\label{cf:universal-norms-lc}`, degree-`0` column).  It is the residual-sub
analogue of `InvariantsCompact.lean` (`invariantsTopology`,
`invariants_compactSpace`, `tateZeroDenom_isClosed`) and of the whole-layer
compactness API in `NegOneFibreSystem.lean` / `FlexibilityProduct.lean`
(`layerNorm_continuous`, `continuous_layerNormTransition`), transported onto the
flexible sub-layers `A(U) = F.residualRep U` and their `G/U`-invariants
`(A(U))^{G/U} = (F.residualRep U).ρ.invariants`.

## Faithfulness note (closedness)

Exactly as in `FlexibilityLayerCompact.lean`, compactness of `A(U)` (hence of its
invariants) genuinely needs topological closedness of `A(U) ⊆ A^U`, which the
bundled `FlexibleFamily` structure encodes only as `G/U`-invariance (`invt`), not
topological closedness.  So the `CompactSpace`/`IsClosed` statements thread the
explicit premise

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`.

This is a faithful blueprint premise, not a strengthening of any conclusion; the
assembly task supplies it.

## Main definitions and results

* `flexResidualInvariantsTopology hlc F U` — the subspace topology on
  `(F.residualRep U).ρ.invariants`, induced through `Subtype.val` from
  `flexCoeffTopology hlc F U`.
* `flexResidualInvariants_compactSpace`, `flexResidualInvariants_t2Space`,
  `flexResidualInvariants_isTopologicalAddGroup`.
* `continuous_residualInvariantsTransition hlc F h` — continuity of the residual
  invariants norm transition `N_{U/V}`.
* `residualNormSubmodule_isClosed hlc F U` — `normSubmodule (F.residualRep U)` is
  closed in `(F.residualRep U).ρ.invariants`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G)

/-- **Subspace topology on the residual invariants** `(A(U))^{G/U}`
(`cf:universal-norms-lc`, degree-`0` column).  The carrier
`↥(F.residualRep U).ρ.invariants` is a subtype of the compact Hausdorff
coefficient module `A(U) = F.residualRep U` (topology `flexCoeffTopology`); we
give it the topology induced by `Subtype.val`.  Residual-sub analogue of
`invariantsTopology`. -/
-- blueprint.tex cf:universal-norms-lc (residual invariants topology, degree-0)
@[reducible] noncomputable def flexResidualInvariantsTopology :
    TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
  TopologicalSpace.induced
    (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U))
    (flexCoeffTopology hlc F U)

/-- **The residual invariants `(A(U))^{G/U}` form a closed subset** of the compact
Hausdorff `A(U)` (`cf:universal-norms-lc`, degree-`0` column).  As a set it is the
intersection over `g ∈ G/U` of the equalizers `{x | (F.residualRep U).ρ g x = x}`,
each closed as the equalizer of the continuous map `(F.residualRep U).ρ g`
(`flexCoeffTopology_continuous_rho`) and the identity into the Hausdorff `A(U)`
(`flexCoeffTopology_t2Space`).  Residual-sub analogue of the `A^G` closedness. -/
-- blueprint.tex cf:universal-norms-lc (residual invariants closed in A(U), degree-0)
theorem flexResidualInvariants_isClosed :
    @IsClosed _ (flexCoeffTopology hlc F U)
      (SetLike.coe (F.residualRep U).ρ.invariants) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tC := flexCoeffTopology_t2Space hlc F U
  have hset : (SetLike.coe (F.residualRep U).ρ.invariants : Set ↥(F.residualRep U))
      = ⋂ g : G ⧸ U.toSubgroup, {x : ↥(F.residualRep U) | (F.residualRep U).ρ g x = x} := by
    ext x
    simp only [SetLike.mem_coe, Representation.mem_invariants, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine isClosed_iInter (fun g => ?_)
  exact @isClosed_eq _ _ tC tC _ _ _
    (flexCoeffTopology_continuous_rho hlc F U g) (@continuous_id _ tC)

/-- **The residual invariants `(A(U))^{G/U}` are Hausdorff** for
`flexResidualInvariantsTopology`: a subspace of the Hausdorff `A(U)`. -/
-- blueprint.tex cf:universal-norms-lc (residual invariants Hausdorff, degree-0)
theorem flexResidualInvariants_t2Space :
    @T2Space _ (flexResidualInvariantsTopology hlc F U) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tC := flexCoeffTopology_t2Space hlc F U
  exact @T2Space.of_injective_continuous _ _ (flexResidualInvariantsTopology hlc F U) tC _
    (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tC)

/-- **The residual invariants form a topological additive group** for
`flexResidualInvariantsTopology`: a submodule of the topological additive group
`A(U)` (`flexCoeffTopology_isTopologicalAddGroup`, `Submodule.topologicalAddGroup`). -/
-- blueprint.tex cf:universal-norms-lc (residual invariants topological add group, degree-0)
theorem flexResidualInvariants_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (flexResidualInvariantsTopology hlc F U) _ := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @IsTopologicalAddGroup _ tC _ := flexCoeffTopology_isTopologicalAddGroup hlc F U
  exact Submodule.isTopologicalAddGroup (F.residualRep U).ρ.invariants

/-- **The residual invariants `(A(U))^{G/U}` are compact** for
`flexResidualInvariantsTopology` (threading `hcl`): a closed subset
(`flexResidualInvariants_isClosed`) of the compact `A(U)`
(`flexCoeffTopology_compactSpace`).  Residual-sub analogue of
`invariants_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (residual invariants compact, degree-0)
theorem flexResidualInvariants_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (flexResidualInvariantsTopology hlc F U) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @CompactSpace _ tC := flexCoeffTopology_compactSpace hlc F hcl U
  have hcl' : @IsClosed _ tC (SetLike.coe (F.residualRep U).ρ.invariants) :=
    flexResidualInvariants_isClosed hlc F U
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

section Transition

variable {V U : OpenNormalSubgroup G}

/-- **Continuity of the residual coefficient norm transition** `N_{U/V} : A(V) → A(U)`
for the coefficient topologies (`cf:universal-norms-lc`, degree-`0` column).  On
underlying values `N_{U/V}` is the restriction of `layerNormTransition`
(`residualNormTransitionMap_coe`), continuous by `continuous_layerNormTransition`.
Residual-sub analogue of `continuous_layerNormTransition`. -/
-- blueprint.tex cf:universal-norms-lc (residual coeff norm transition continuous, degree-0)
theorem continuous_residualNormTransitionMap (h : V ≤ U) :
    @Continuous _ _ (flexCoeffTopology hlc F V) (flexCoeffTopology hlc F U)
      ⇑(F.residualNormTransitionMap h) := by
  let tCV : TopologicalSpace ↥(F.residualRep V) := flexCoeffTopology hlc F V
  let tAmbV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
    hlc.topology V.toOpenSubgroup
  let tAmbU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ residualNormTransitionMap = layerNormTransition ∘ Subtype.val`
  have hcomp : (Subtype.val : ↥(F.residualRep U) → ↥(Rep.quotientToInvariants A U.toSubgroup))
        ∘ ⇑(F.residualNormTransitionMap h)
      = layerNormTransition (A := A) h
        ∘ (Subtype.val : ↥(F.residualRep V) → ↥(Rep.quotientToInvariants A V.toSubgroup)) := by
    funext x
    exact F.residualNormTransitionMap_coe h x
  change @Continuous _ _ tCV tAmbU
    ((Subtype.val : ↥(F.residualRep U) → _) ∘ ⇑(F.residualNormTransitionMap h))
  rw [hcomp]
  have hval : @Continuous _ _ tCV tAmbV
      (Subtype.val : ↥(F.residualRep V) → ↥(Rep.quotientToInvariants A V.toSubgroup)) :=
    @continuous_induced_dom _ _ _ tAmbV
  exact (continuous_layerNormTransition hlc h).comp hval

/-- **Continuity of the residual invariants norm transition** `N_{U/V}`
(`residualInvariantsTransition`, `DegreeZeroFlexibility.lean`) for the layer
topologies (`cf:universal-norms-lc`, degree-`0` column).  Reduces to continuity of
the coefficient norm transition `residualNormTransitionMap` on `A(U)`
(`continuous_residualNormTransitionMap`) via
`residualInvariantsTransition_coe`.  Residual-sub analogue of
`continuous_layerNormTransition`. -/
-- blueprint.tex cf:universal-norms-lc (residual invariants norm transition continuous, degree-0)
theorem continuous_residualInvariantsTransition (h : V ≤ U) :
    @Continuous _ _ (flexResidualInvariantsTopology hlc F V)
      (flexResidualInvariantsTopology hlc F U)
      ⇑(F.residualInvariantsTransition h) := by
  let tIV : TopologicalSpace ↥(F.residualRep V).ρ.invariants :=
    flexResidualInvariantsTopology hlc F V
  let tCV : TopologicalSpace ↥(F.residualRep V) := flexCoeffTopology hlc F V
  let tCU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ residualInvariantsTransition = residualNormTransitionMap ∘ Subtype.val`
  have hcomp : (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U))
        ∘ ⇑(F.residualInvariantsTransition h)
      = ⇑(F.residualNormTransitionMap h)
        ∘ (Subtype.val : ↥(F.residualRep V).ρ.invariants → ↥(F.residualRep V)) := by
    funext x
    exact F.residualInvariantsTransition_coe h x
  change @Continuous _ _ tIV tCU
    ((Subtype.val : ↥(F.residualRep U).ρ.invariants → _) ∘ ⇑(F.residualInvariantsTransition h))
  rw [hcomp]
  have hval : @Continuous _ _ tIV tCV
      (Subtype.val : ↥(F.residualRep V).ρ.invariants → ↥(F.residualRep V)) :=
    @continuous_induced_dom _ _ _ tCV
  exact (continuous_residualNormTransitionMap hlc F h).comp hval

end Transition

/-- **Continuity of the residual norm endomorphism** `N_{G/U} = ∑_{g} ρ g` on
`A(U)` for `flexCoeffTopology`: a finite sum of the continuous residual actions
`(F.residualRep U).ρ g` (`flexCoeffTopology_continuous_rho`), continuous by
`continuous_finsetSum`.  (Local mirror of the `hnorm` step inside
`flexTermTopology_continuous_tateNorm`.) -/
-- blueprint.tex cf:universal-norms-lc (residual norm continuous, degree-0)
theorem flexCoeffTopology_continuous_norm :
    @Continuous _ _ (flexCoeffTopology hlc F U) (flexCoeffTopology hlc F U)
      ⇑((F.residualRep U).ρ.norm) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @IsTopologicalAddGroup _ tC _ := flexCoeffTopology_isTopologicalAddGroup hlc F U
  have hval : ⇑((F.residualRep U).ρ.norm)
      = fun x => ∑ g : G ⧸ U.toSubgroup, (F.residualRep U).ρ g x := by
    funext x
    change (∑ g : G ⧸ U.toSubgroup, (F.residualRep U).ρ g) x = _
    rw [LinearMap.sum_apply]
  rw [hval]
  exact continuous_finsetSum Finset.univ
    (fun g _ => flexCoeffTopology_continuous_rho hlc F U g)

/-- **Continuity of the residual `tateNormToInvariants`** `A(U) → (A(U))^{G/U}`
for the layer topologies (`cf:universal-norms-lc`, degree-`0` column).  On
underlying values it is the residual norm (`residualTateNormToInvariants_coe`),
continuous by `flexCoeffTopology_continuous_norm`. -/
-- blueprint.tex cf:universal-norms-lc (tateNormToInvariants continuous, degree-0)
theorem flexCoeffTopology_continuous_tateNormToInvariants :
    @Continuous _ _ (flexCoeffTopology hlc F U) (flexResidualInvariantsTopology hlc F U)
      ⇑(tateNormToInvariants (F.residualRep U)) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ tateNormToInvariants = norm`
  have hcomp : (Subtype.val : ↥(F.residualRep U).ρ.invariants → ↥(F.residualRep U))
        ∘ ⇑(tateNormToInvariants (F.residualRep U))
      = ⇑((F.residualRep U).ρ.norm) := by
    funext y
    simpa only [Function.comp_apply] using F.residualTateNormToInvariants_coe U y
  change @Continuous _ _ tC tC
    ((Subtype.val : ↥(F.residualRep U).ρ.invariants → _)
      ∘ ⇑(tateNormToInvariants (F.residualRep U)))
  rw [hcomp]
  exact flexCoeffTopology_continuous_norm hlc F U

/-- **`normSubmodule (F.residualRep U)` is closed** in `(A(U))^{G/U}`
(`cf:universal-norms-lc`, degree-`0` column).  It is
`range (tateNormToInvariants (F.residualRep U))`, the continuous image
(`flexCoeffTopology_continuous_tateNormToInvariants`) of the compact `A(U)`
(`flexCoeffTopology_compactSpace`, using `hcl`), hence compact, hence closed in
the Hausdorff residual invariants (`flexResidualInvariants_t2Space`).  Residual-sub
analogue of `tateZeroDenom_isClosed`. -/
-- blueprint.tex cf:universal-norms-lc (normSubmodule closed in residual invariants, degree-0)
theorem residualNormSubmodule_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (flexResidualInvariantsTopology hlc F U)
      (SetLike.coe (normSubmodule (F.residualRep U))) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @CompactSpace _ tC := flexCoeffTopology_compactSpace hlc F hcl U
  have : @T2Space _ tI := flexResidualInvariants_t2Space hlc F U
  have hcont := flexCoeffTopology_continuous_tateNormToInvariants hlc F U
  have hrange : SetLike.coe (normSubmodule (F.residualRep U))
      = Set.range ⇑(tateNormToInvariants (F.residualRep U)) := by
    rw [normSubmodule, LinearMap.coe_range]
  rw [hrange]
  exact (@isCompact_range _ _ tC tI _ _ hcont).isClosed

end FlexibleFamily

end ClassFieldTheory
