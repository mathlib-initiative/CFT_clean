/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualTermCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact


/-!
# Part 9: residual Tate differential continuity + residual Tate *layer* topology

Follow-up to `CFT/ClassFormations/UNResidualTermCompact.lean`, which built the
compact-Hausdorff Tate *term* topology `unResidualTermTopology hlcA j U i` on the
residual subrepresentation `unResidualRep A A'' j U = A'(U)` (the `X₁` term of the
faithful `\UN`-column `unSurjColumn A A'' j U`), at a general Tate degree `i`.

This module adds:

* **Deliverable 1 — residual Tate differential continuity.** Continuity of every
  Tate differential of `unResidualRep A A'' j U` for `unResidualTermTopology`, in
  all three degree regimes (cochain `d n (n+1)`, chain `d (-(m+2)) (-(m+1))`, and
  the norm seam `d (-1) 0`), assembled into `unResidualTermTopology_continuous_d`.
  These mirror `residualNormImageTermTopology_continuous_cochain_d` /
  `_continuous_chain_d` / `_continuous_tateNorm`
  (`ResidualNormImageHomologyCompact.lean`), anchored on the residual coefficient
  action continuity `unResidualCoeffTopology_continuous_rho`.

* **Deliverable 2 — residual Tate *layer* topology.**
  `unResidualLayerTopology hlcA j U i` on
  `(tateCohomologyFunctor i).obj (unResidualRep A A'' j U)`, defined via the
  reusable `scLayerTopology` engine (`WholeLayerCompact.lean`) on the degree-`i`
  Tate short complex, with `_t2Space` (via `scLayerTopology_t2Space`) and
  `_compactSpace` (cocycles closed → compact, quotient compact, transported).
  Mirrors `unLayerLayerTopology` (`UNCarrierHomologyCompact.lean`).

This layer topology lets the engine-application/assembly task identify the
`scLayer_continuous_tateδ` engine's `scLayerTopology (…X₁…)` output (target term
`unResidualRep`, degree `i+1`) with a named compact/T2 residual layer topology.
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

/-! ## Deliverable 1: residual Tate differential continuity -/

/-- **Continuity of the residual `G/U`-action on `A'(U)`** for
`unResidualCoeffTopology`.  The subrepresentation action
`(unResidualRep A A'' j U).ρ h` is the restriction of the ambient residual action
`(layerUniversalNormsRep A U).ρ h = (unLayerRep A U).ρ h` on `\UN_U(A)`
(`Subtype.val` intertwines the two by `rfl`), which is continuous for
`layerUniversalNormsCoeffTopology` by
`layerUniversalNormsCoeffTopology_continuous_rho`; since `A'(U)` carries the
induced subspace topology, restrict via `continuous_induced_rng` /
`continuous_induced_dom`.  Residual analogue of
`residualNormImageCoeffTopology_continuous_rho`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient action continuous)
theorem unResidualCoeffTopology_continuous_rho (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (unResidualCoeffTopology hlcA j U) (unResidualCoeffTopology hlcA j U)
      ⇑((unResidualRep A A'' j U).ρ h) := by
  let tU : TopologicalSpace ↥(layerUniversalNormsRep A U) :=
    layerUniversalNormsCoeffTopology hlcA U
  let tR : TopologicalSpace ↥(unResidualRep A A'' j U) := unResidualCoeffTopology hlcA j U
  have h1 : @Continuous _ _ (unResidualCoeffTopology hlcA j U) tU
      (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U)) :=
    continuous_induced_dom
  have hcont : @Continuous _ _ (unResidualCoeffTopology hlcA j U) tU
      (fun x => (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U))
        ((unResidualRep A A'' j U).ρ h x)) :=
    ((layerUniversalNormsCoeffTopology_continuous_rho hlcA U h).comp h1).congr (fun _ => rfl)
  exact (continuous_induced_rng
    (f := (Subtype.val : ↥(unResidualRep A A'' j U) → ↥(layerUniversalNormsRep A U)))
    (t₂ := tU) (t₁ := unResidualCoeffTopology hlcA j U)).mpr hcont

omit [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`; the instance of `tateComplex.neg_one_pow_smul_eq_zsmul`.  Residual
analogue of `residualNormImage_neg_one_pow_smul_eq_zsmul`. -/
private theorem unResidual_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(unResidualRep A A'' j U)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y :=
  tateComplex.neg_one_pow_smul_eq_zsmul _ n y

/-- **Continuity of the nonnegative-degree residual Tate differential** (cochain
coboundary), mirroring `residualNormImageTermTopology_continuous_cochain_d`; the instance of
`tateComplex.termTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:tate-les-lc(i) (nonnegative-degree residual Tate differential continuous)
theorem unResidualTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (unResidualTermTopology hlcA j U (n : ℤ))
      (unResidualTermTopology hlcA j U ((n : ℤ) + 1))
      ⇑((tateComplex (unResidualRep A A'' j U)).d (n : ℤ) ((n : ℤ) + 1)).hom :=
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  tateComplex.termTopology_continuous_cochain_d
    (unResidualCoeffTopology_isTopologicalAddGroup hlcA j U)
    (unResidualCoeffTopology_continuous_rho hlcA j U) n

/-- **Continuity of the strictly-negative-degree residual Tate differential**
(chain boundary), mirroring `residualNormImageTermTopology_continuous_chain_d`; the instance of
`tateComplex.termTopology_continuous_chain_d`. -/
-- blueprint.tex cf:tate-les-lc(i) (strictly-negative-degree residual Tate differential continuous)
theorem unResidualTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (unResidualTermTopology hlcA j U (-(m + 2 : ℤ)))
      (unResidualTermTopology hlcA j U (-(m + 1 : ℤ)))
      ⇑((tateComplex (unResidualRep A A'' j U)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom :=
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  tateComplex.termTopology_continuous_chain_d
    (unResidualCoeffTopology_isTopologicalAddGroup hlcA j U)
    (unResidualCoeffTopology_continuous_rho hlcA j U) m

/-- **Continuity of the norm-seam residual Tate differential** `d (-1) 0`, the Tate
norm, mirroring `residualNormImageTermTopology_continuous_tateNorm`; the instance of
`tateComplex.termTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:tate-les-lc(i) (norm-seam residual Tate differential continuous)
theorem unResidualTermTopology_continuous_tateNorm :
    @Continuous _ _ (unResidualTermTopology hlcA j U (-1))
      (unResidualTermTopology hlcA j U 0)
      ⇑((tateComplex (unResidualRep A A'' j U)).d (-1) 0).hom :=
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  tateComplex.termTopology_continuous_tateNorm
    (unResidualCoeffTopology_isTopologicalAddGroup hlcA j U)
    (unResidualCoeffTopology_continuous_rho hlcA j U)

/-- **Continuity of every residual Tate-complex differential**: the cochain coboundary,
the chain boundary and the Tate norm on the successor relation, zero off it.  Residual analogue
of `residualNormImageTermTopology_continuous_d`; the instance of
`tateComplex.termTopology_continuous_d`. -/
-- blueprint.tex cf:tate-les-lc(i) (every residual Tate differential continuous)
theorem unResidualTermTopology_continuous_d (a b : ℤ) :
    @Continuous _ _ (unResidualTermTopology hlcA j U a)
      (unResidualTermTopology hlcA j U b)
      ⇑((tateComplex (unResidualRep A A'' j U)).d a b).hom :=
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  tateComplex.termTopology_continuous_d
    (unResidualCoeffTopology_isTopologicalAddGroup hlcA j U)
    (unResidualCoeffTopology_continuous_rho hlcA j U) a b

/-! ## Deliverable 2: residual Tate *layer* topology -/

/-- **Compact-Hausdorff Tate *layer* topology on the residual subrep** `A'(U)` at a
general Tate degree `i`, on `(tateCohomologyFunctor i).obj (unResidualRep A A'' j U)`.
Defined via the reusable `scLayerTopology` engine (`WholeLayerCompact.lean`) on the
degree-`i` Tate short complex `(tateComplex (unResidualRep A A'' j U)).sc i`, whose
homology is (defeq) the abstract Tate layer.  Mirrors `unLayerLayerTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate layer topology, general degree)
@[reducible] noncomputable def unResidualLayerTopology (i : ℤ) :
    TopologicalSpace ((tateCohomologyFunctor i).obj (unResidualRep A A'' j U)) :=
  scLayerTopology ((tateComplex (unResidualRep A A'' j U)).sc i)
    (unResidualTermTopology hlcA j U i)

/-- **The residual Tate layer is Hausdorff** for `unResidualLayerTopology` (threading
`hj`).  Via the generic `scLayerTopology_t2Space`: needs continuity of
`sc.f = d (prev i) i` (Deliverable 1), compactness of `X₁` and Hausdorffness /
topological-group of `X₂` (residual term topology).  Mirrors
`unLayerLayerTopology_t2Space`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate layer Hausdorff)
theorem unResidualLayerTopology_t2Space (hj : IsContinuousFixedMap hlcA hlcA'' j) (i : ℤ) :
    @T2Space _ (unResidualLayerTopology hlcA j U i) := by
  let tX₁ : TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).sc i).X₁ :=
    unResidualTermTopology hlcA j U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).sc i).X₂ :=
    unResidualTermTopology hlcA j U i
  have : @CompactSpace _ tX₁ :=
    unResidualTermTopology_compactSpace hlcA hlcA'' j U hj ((ComplexShape.up ℤ).prev i)
  have : @T2Space _ tX₂ := unResidualTermTopology_t2Space hlcA j U i
  have : @IsTopologicalAddGroup _ tX₂ _ :=
    unResidualTermTopology_isTopologicalAddGroup hlcA j U i
  have hf : @Continuous _ _ tX₁ tX₂
      ⇑((tateComplex (unResidualRep A A'' j U)).sc i).f.hom :=
    unResidualTermTopology_continuous_d hlcA j U ((ComplexShape.up ℤ).prev i) i
  exact scLayerTopology_t2Space ((tateComplex (unResidualRep A A'' j U)).sc i) hf

/-- **The residual Tate layer is compact** for `unResidualLayerTopology` (threading
`hj`).  The cocycles `Zⁱ = ker (sc.g = d i (next i))` are closed
(preimage of `{0}` under the continuous `sc.g` into the Hausdorff `X₃`,
Deliverable 1), hence compact (closed subset of the compact `X₂`); the quotient
`Zⁱ/Bⁱ` is then compact; transport across the homology-model `AddEquiv`
`scHomologyEquiv` (inducing by `rfl`).  Mirrors `unLayerLayerTopology_compactSpace`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate layer compact)
theorem unResidualLayerTopology_compactSpace (hj : IsContinuousFixedMap hlcA hlcA'' j) (i : ℤ) :
    @CompactSpace _ (unResidualLayerTopology hlcA j U i) := by
  let tX₂ : TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).sc i).X₂ :=
    unResidualTermTopology hlcA j U i
  let tX₃ : TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).sc i).X₃ :=
    unResidualTermTopology hlcA j U ((ComplexShape.up ℤ).next i)
  have hcompX₂ : @CompactSpace _ tX₂ :=
    unResidualTermTopology_compactSpace hlcA hlcA'' j U hj i
  have hT2X₃ : @T2Space _ tX₃ := unResidualTermTopology_t2Space hlcA j U _
  have hgcont : @Continuous _ _ tX₂ tX₃
      ⇑((tateComplex (unResidualRep A A'' j U)).sc i).g.hom :=
    unResidualTermTopology_continuous_d hlcA j U i ((ComplexShape.up ℤ).next i)
  have hcl : @IsClosed _ tX₂
      (SetLike.coe (scCycles ((tateComplex (unResidualRep A A'' j U)).sc i))) := by
    have hset : (SetLike.coe (scCycles ((tateComplex (unResidualRep A A'' j U)).sc i)) :
          Set ((tateComplex (unResidualRep A A'' j U)).sc i).X₂)
        = ⇑((tateComplex (unResidualRep A A'' j U)).sc i).g.hom ⁻¹' {0} := by
      ext x
      simp only [scCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset]
    exact @IsClosed.preimage _ _ tX₂ tX₃ _ hgcont _
      (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2X₃) 0)
  let tCyc : TopologicalSpace ↥(scCycles ((tateComplex (unResidualRep A A'' j U)).sc i)) :=
    scCyclesTopology ((tateComplex (unResidualRep A A'' j U)).sc i) tX₂
  have hcompCyc : @CompactSpace _ tCyc := isCompact_iff_compactSpace.mp hcl.isCompact
  let tQ : TopologicalSpace
      ↑((tateComplex (unResidualRep A A'' j U)).sc i).moduleCatLeftHomologyData.H :=
    scQuotTopology ((tateComplex (unResidualRep A A'' j U)).sc i) tX₂
  have hcompQ : @CompactSpace _ tQ := @Quotient.compactSpace _ tCyc _ _
  let : TopologicalSpace ((tateComplex (unResidualRep A A'' j U)).sc i).homology :=
    scLayerTopology ((tateComplex (unResidualRep A A'' j U)).sc i) tX₂
  exact (Equiv.toHomeomorphOfIsInducing
    (scHomologyEquiv ((tateComplex (unResidualRep A A'' j U)).sc i)).toEquiv
      ⟨rfl⟩).symm.compactSpace

end

end ClassFieldTheory
