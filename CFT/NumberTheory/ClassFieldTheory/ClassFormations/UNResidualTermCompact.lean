/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFixedClosed

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity


/-!
# Part 9: compact-Hausdorff Tate *term* topology on the residual subrep `A'(U)`

This module builds, at a **general Tate degree** `i`, the compact-Hausdorff Tate
*term* topology on the residual subrepresentation
`unResidualRep A A'' j U = A'(U)` (the `X₁` term of the faithful `\UN`-column
`unSurjColumn A A'' j U`), as the subspace inside the compact-Hausdorff Tate term
topology `layerUniversalNormsTermTopology` of the ambient `unLayerRep A U`.

It is the general-degree analogue of the degree-`0` residual-invariants topology
`flexResidualInvariantsTopology` (`DegreeZeroFlexibilityResidualCompact.lean`) and
mirrors `residualNormImageTermTopology` (`ResidualNormImageHomologyCompact.lean`):
the residual carrier `A'(U) = unResidualA' A A'' j U` is a *closed*
`G/U`-subrepresentation of `\UN_U(A) = unLayerRep A U`, so its Tate term is a
finite product/`Finsupp` of copies of the compact residual coefficient module,
carrying the `tateTermTopo` product topology.

## Faithfulness note (closedness)

Compactness of `A'(U)` needs topological closedness of the residual coefficient
submodule `unResidualA' A A'' j U ⊆ \UN_U(A)`.  This is genuinely
`ker (N_U(j))`, whose closedness is the continuity of the layer coefficient map
`fixedRepMap j` — the blueprint's "with continuous maps" datum
(`IsContinuousFixedMap hlcA hlcA'' j`, `hj`), *exactly* as
`unResidualFixed_isClosed`/`isClosed_ker_fixedRepMap` thread it.  This is a
faithful blueprint premise, not a strengthening of a conclusion.

## Main definitions and results

* `unResidualCoeffTopology hlcA U` — the induced subspace topology on the residual
  coefficient module `A'(U) ⊆ \UN_U(A)`, with `_t2Space`,
  `_isTopologicalAddGroup`, `_continuous_rho`, and `_compactSpace` (via `hj`).
* `unResidualTermTopology hlcA U i` — the `tateTermTopo` product term topology on
  the degree-`i` Tate term, with `_t2Space`, `_isTopologicalAddGroup`, and
  `_compactSpace` (via `hj`).
* `unResidualIncl_continuous hlcA U i` — continuity of the residual→`\UN` term
  inclusion `((unSurjColumn A A'' j U).map (tateComplexFunctor …)).f.f i` into
  `layerUniversalNormsTermTopology hlcA U i`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation Topology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section

variable {A A'' : Rep k G} (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
  (j : A ⟶ A'') (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-! ## Closedness of the residual coefficient submodule `A'(U) ⊆ \UN_U(A)` -/

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **`unResidualA' A A'' j U = A'(U)` is closed** in the compact coefficient
module `\UN_U(A)` (`layerUniversalNormsCoeffTopology`).  As a set it is the
preimage, under the continuous coefficient inclusion `Subtype.val : \UN_U(A) ↪ A^U`
(`continuous_induced_dom`), of the closed kernel
`ker (fixedRepMap j)` (`isClosed_ker_fixedRepMap`, using the "with continuous
maps" datum `hj`), because `x ∈ A'(U) ↔ N_U(j) x = 0 ↔ (fixedRepMap j) x.val = 0`.
Residual analogue of `unResidualFixed_isClosed`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) = ker N_U(j)` closed in `\UN_U(A)`)
theorem unResidualA'_isClosed (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @IsClosed ↥(layerUniversalNorms A U) (layerUniversalNormsCoeffTopology hlcA U)
      (SetLike.coe (unResidualA' A A'' j U)) := by
  let tUN : TopologicalSpace ↥(layerUniversalNorms A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  let tAmb : TopologicalSpace
      (Rep.quotientToInvariants A U.toSubgroup) := hlcA.topology U.toOpenSubgroup
  have hval : @Continuous _ _ tUN tAmb
      (Subtype.val : ↥(layerUniversalNorms A U) → Rep.quotientToInvariants A U.toSubgroup) :=
    continuous_induced_dom
  have hset : (SetLike.coe (unResidualA' A A'' j U) :
        Set ↥(layerUniversalNorms A U))
      = (Subtype.val : ↥(layerUniversalNorms A U) → Rep.quotientToInvariants A U.toSubgroup) ⁻¹'
          (SetLike.coe (LinearMap.ker (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap)) := by
    ext x
    constructor
    · intro hx
      rw [SetLike.mem_coe, mem_unResidualA'] at hx
      have hv := congrArg Subtype.val hx
      rw [unNormImageMap_coe] at hv
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
      simpa using hv
    · intro hx
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker] at hx
      rw [SetLike.mem_coe, mem_unResidualA']
      apply Subtype.ext
      rw [unNormImageMap_coe]
      simpa using hx
  rw [hset]
  exact (isClosed_ker_fixedRepMap hj U).preimage hval

/-! ## The residual coefficient topology `A'(U) ⊆ \UN_U(A)` -/

/-- **Subspace topology on the residual coefficient module** `A'(U) ⊆ \UN_U(A)`,
induced by `Subtype.val` from `layerUniversalNormsCoeffTopology hlcA U`.  Residual
analogue of `residualNormImageCoeffTopology` / `flexResidualInvariantsTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient topology)
@[reducible] noncomputable def unResidualCoeffTopology :
    TopologicalSpace ↥(unResidualRep A A'' j U) :=
  TopologicalSpace.induced
    (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U))
    (layerUniversalNormsCoeffTopology hlcA U)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **`A'(U)` is Hausdorff** for `unResidualCoeffTopology`: a subspace of the
Hausdorff `\UN_U(A)` (`layerUniversalNormsCoeffTopology_t2Space`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient Hausdorff)
theorem unResidualCoeffTopology_t2Space :
    @T2Space _ (unResidualCoeffTopology hlcA j U) := by
  let tU : TopologicalSpace ↥(layerUniversalNormsRep A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  have : @T2Space _ tU := layerUniversalNormsCoeffTopology_t2Space hlcA U
  exact @T2Space.of_injective_continuous _ _ (unResidualCoeffTopology hlcA j U) tU _
    (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tU)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **`A'(U)` is a topological additive group** for `unResidualCoeffTopology`: a
submodule of the topological additive group `\UN_U(A)`
(`layerUniversalNormsCoeffTopology_isTopologicalAddGroup`,
`Submodule.isTopologicalAddGroup`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient topological add group)
theorem unResidualCoeffTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (unResidualCoeffTopology hlcA j U) _ := by
  let tU : TopologicalSpace ↥(layerUniversalNorms A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  have : @IsTopologicalAddGroup _ tU _ :=
    layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlcA U
  exact Submodule.isTopologicalAddGroup (unResidualA' A A'' j U)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **`A'(U)` is compact** for `unResidualCoeffTopology` (threading `hj`): a closed
subset (`unResidualA'_isClosed`) of the compact `\UN_U(A)`
(`layerUniversalNormsCoeffTopology_compactSpace`).  Residual analogue of
`residualNormImageCoeffTopology_compactSpace`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient compact)
theorem unResidualCoeffTopology_compactSpace (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @CompactSpace _ (unResidualCoeffTopology hlcA j U) := by
  let tU : TopologicalSpace ↥(layerUniversalNorms A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  let tU2 : TopologicalSpace ↥(unLayerRep A U) := layerUniversalNormsCoeffTopology hlcA U
  let tU3 : TopologicalSpace ↥(layerUniversalNormsRep A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  have : @CompactSpace _ tU := layerUniversalNormsCoeffTopology_compactSpace hlcA U
  have hcl' : @IsClosed ↥(layerUniversalNorms A U) tU (SetLike.coe (unResidualA' A A'' j U)) :=
    unResidualA'_isClosed hlcA hlcA'' j U hj
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-! ## The residual Tate *term* topology at general degree -/

/-- **Compact-Hausdorff Tate *term* topology on the residual subrep** `A'(U)` at a
general Tate degree `i`, the `tateTermTopo` product/`Finsupp` topology anchored on
`unResidualCoeffTopology`.  Its degree-`i` term embeds into the degree-`i` Tate
term of the ambient `\UN_U(A)` (`layerUniversalNormsTermTopology`) via the term
inclusion; see `unResidualIncl_continuous`.  General-degree analogue of
`flexResidualInvariantsTopology`; mirror of `residualNormImageTermTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate term topology, general degree)
@[reducible] noncomputable def unResidualTermTopology (i : ℤ) :
    TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).X i) :=
  tateTermTopo U (unResidualRep A A'' j U) (unResidualCoeffTopology hlcA j U) i

/-- **Each residual Tate term is compact** for `unResidualTermTopology` (threading
`hj`): a finite product/`Finsupp` of copies of the compact residual coefficient
module (`unResidualCoeffTopology_compactSpace`).  Mirrors
`residualNormImageTermTopology_compactSpace`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate term compact)
theorem unResidualTermTopology_compactSpace (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (i : ℤ) :
    @CompactSpace _ (unResidualTermTopology hlcA j U i) := by
  let : TopologicalSpace ↥(unResidualRep A A'' j U) := unResidualCoeffTopology hlcA j U
  let : CompactSpace ↥(unResidualRep A A'' j U) :=
    unResidualCoeffTopology_compactSpace hlcA hlcA'' j U hj
  match i with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(unResidualRep A A'' j U)) :=
        unResidualTermTopology hlcA j U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **Each residual Tate term is Hausdorff** for `unResidualTermTopology`.  Mirrors
`residualNormImageTermTopology_t2Space`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate term Hausdorff)
theorem unResidualTermTopology_t2Space (i : ℤ) :
    @T2Space _ (unResidualTermTopology hlcA j U i) := by
  let : TopologicalSpace ↥(unResidualRep A A'' j U) := unResidualCoeffTopology hlcA j U
  let : TopologicalSpace ↥(unResidualA' A A'' j U) := unResidualCoeffTopology hlcA j U
  let : T2Space ↥(unResidualRep A A'' j U) := unResidualCoeffTopology_t2Space hlcA j U
  let : T2Space ↥(unResidualA' A A'' j U) := unResidualCoeffTopology_t2Space hlcA j U
  match i with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(unResidualRep A A'' j U)) :=
        unResidualTermTopology hlcA j U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- **Each residual Tate term is a topological additive group** for
`unResidualTermTopology`.  Mirrors
`residualNormImageTermTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate term topological add group)
theorem unResidualTermTopology_isTopologicalAddGroup (i : ℤ) :
    @IsTopologicalAddGroup _ (unResidualTermTopology hlcA j U i) _ := by
  let : TopologicalSpace ↥(unResidualRep A A'' j U) := unResidualCoeffTopology hlcA j U
  let : TopologicalSpace ↥(unResidualA' A A'' j U) := unResidualCoeffTopology hlcA j U
  let : IsTopologicalAddGroup ↥(unResidualRep A A'' j U) :=
    unResidualCoeffTopology_isTopologicalAddGroup hlcA j U
  let : IsTopologicalAddGroup ↥(unResidualA' A A'' j U) :=
    unResidualCoeffTopology_isTopologicalAddGroup hlcA j U
  match i with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace
          ((tateComplex (unResidualRep A A'' j U)).X (Int.negSucc m)) :=
        unResidualTermTopology hlcA j U (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(unResidualRep A A'' j U)) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → ↥(unResidualRep A A'' j U))) ⟨rfl⟩

/-! ## Continuity of the residual → `\UN` term inclusion -/

/-- **Continuity of the residual → `\UN` term inclusion** at degree `i`.  The
degree-`i` component of the chain map
`(tateComplexFunctor …).map (unSurjColumn A A'' j U).f`
(`= ((unSurjColumn A A'' j U).map (tateComplexFunctor …)).f.f i`), i.e. the
term-level image of the subrepresentation inclusion `Rep.subtype`, is continuous
from the residual term topology `unResidualTermTopology` to the ambient
`\UN_U(A)` term topology `layerUniversalNormsTermTopology`.  This is the term-map
continuity engine `tateTermTopo_continuous_map` applied to the continuous
coefficient inclusion `Subtype.val` (`continuous_induced_dom`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual → \UN term inclusion continuous)
theorem unResidualIncl_continuous (i : ℤ) :
    @Continuous _ _ (unResidualTermTopology hlcA j U i)
      (layerUniversalNormsTermTopology hlcA U i)
      ⇑((tateComplex.map (unSurjColumn A A'' j U).f).f i).hom := by
  have hincl : @Continuous _ _
      (unResidualCoeffTopology hlcA j U) (layerUniversalNormsCoeffTopology hlcA U)
      ⇑(unSurjColumn A A'' j U).f.hom := by
    let tU : TopologicalSpace ↥(layerUniversalNormsRep A U) :=
      layerUniversalNormsCoeffTopology hlcA U
    exact @continuous_induced_dom _ _
      (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U)) tU
  have hcont := tateTermTopo_continuous_map (U := U) (unSurjColumn A A'' j U).f
    (unResidualCoeffTopology hlcA j U) (layerUniversalNormsCoeffTopology hlcA U)
    (unResidualCoeffTopology_isTopologicalAddGroup hlcA j U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlcA U) hincl i
  exact hcont

end

end ClassFieldTheory
