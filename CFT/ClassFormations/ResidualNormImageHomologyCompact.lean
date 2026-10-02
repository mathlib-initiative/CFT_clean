/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FlexibilityUNCarrierBridge
import CFT.ClassFormations.DegreeZeroFlexibilityResidualCompact
import CFT.ClassFormations.ResidualHomologyCompact
import CFT.ClassFormations.FlexibilityResidualNormImageFibreSystem
import CFT.ClassFormations.TransportTermContinuity

/-!
# Compact topology on the residual norm-image coefficient module `N_{U/V} A(V)`

This module builds the coefficient-level compact-Hausdorff topological-additive-
group structure on the **residual norm-image** coefficient module
`residualNormImageRep F hVU`
(`= Rep.subrepresentation (F.residualRep U) (range (F.residualNormTransitionMap hVU)) …`,
`FlexibilityResidualNormImageFactor.lean`), i.e. the range submodule
`N_{U/V} A(V) = LinearMap.range (F.residualNormTransitionMap hVU) ⊆ A(U)`.

It is the **residual analogue** of the `layerNormImage`-side coefficient chain in
`CoeffFiltrationHomologyCompact.lean`
(`layerNormImageCoeffTopology*` / `coeffFiltCoeffTopology*`), but anchored on the
flexibility coefficient topology `flexCoeffTopology hlc F U` of
`A(U) = F.residualRep U` (`FlexibilityLayerCompact.lean`) rather than on the whole
fixed-layer topology `hlc.topology U` of `A^U = fixedRep A U`, because the residual
norm image is a submodule of `A(U)`, not of `A^U`.

## Faithfulness note (closedness)

As documented in `FlexibilityLayerCompact.lean` / `ResidualHomologyCompact.lean`,
the blueprint (`cf:flexibility`) requires each `A(V) ⊆ A^V` to be a **closed**
`G`-submodule, but the bundled `FlexibleFamily` structure encodes only
`G/V`-invariance and carries no topology.  Compactness of `A(V)` (and hence
closedness of its continuous norm-image `N_{U/V} A(V)` in `A(U)`) genuinely needs
topological closedness, so the `_compactSpace` deliverables here take the same
explicit closedness premise

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`

as `residualHomologyCarrierTopology_compactSpace` and
`flexCoeffTopology_compactSpace`.  This is a faithful blueprint premise, not a
strengthening of any conclusion; the topology, Hausdorff and topological-group
deliverables need only `hlc`.

## Main definitions

* `residualNormImage_isClosed` — `N_{U/V} A(V)` is closed in `A(U)`
  (continuous image of the compact `A(V)`, hence compact, hence closed in the
  Hausdorff `A(U)`);
* `residualNormImageCoeffTopology` — subspace topology on `N_{U/V} A(V)` induced
  from `flexCoeffTopology hlc F U`, with `_compactSpace` / `_t2Space` /
  `_isTopologicalAddGroup` and `_continuous_rho`.
* `residualNormImageTermTopology` — product/`Finsupp` term topology on
  `tateComplex (residualNormImageRep F hVU)`, with `_compactSpace` / `_t2Space` /
  `_isTopologicalAddGroup` and `_continuous_d` (continuity of every Tate
  differential), mirroring `flexTermTopology*` / `coeffFiltTermTopology*` /
  `layerNormImageTermTopology*`.

The abstract-Tate-layer-topology chain is deferred to the child tasks documented
in the parent task's decomposition.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations


universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

section CoefficientTopology

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm image `N_{U/V} A(V)` is closed in `A(U)`.**  It is the
continuous (`continuous_residualNormTransitionMap`) image of the compact
coefficient module `A(V)` (`flexCoeffTopology_compactSpace`, using the closedness
premise `hcl`), hence compact, hence closed in the Hausdorff
(`flexCoeffTopology_t2Space`) coefficient module `A(U)`.  Residual analogue of
`layerNormImage_isClosed` (`CoeffFiltrationHomologyCompact.lean`), which proves
the same for `N_{U/V} A^V ⊆ A^U` with the whole-layer topologies. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImage_isClosed (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsClosed _ (flexCoeffTopology hlc F U)
      (SetLike.coe (LinearMap.range (F.residualNormTransitionMap hVU))) := by
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tU := flexCoeffTopology_t2Space hlc F U
  let tV : TopologicalSpace ↥(F.residualRep V) := flexCoeffTopology hlc F V
  have : @CompactSpace _ tV := flexCoeffTopology_compactSpace hlc F hcl V
  have hcont : @Continuous _ _ tV tU (F.residualNormTransitionMap hVU) :=
    FlexibleFamily.continuous_residualNormTransitionMap hlc F hVU
  have hr : (SetLike.coe (LinearMap.range (F.residualNormTransitionMap hVU))
        : Set ↥(F.residualRep U))
      = Set.range (F.residualNormTransitionMap hVU) := by
    ext x; exact LinearMap.mem_range
  rw [hr]
  exact (@isCompact_range _ _ tV tU _ _ hcont).isClosed

/-- **Subspace topology on the residual norm-image coefficient module**
`N_{U/V} A(V)` (`= residualNormImageRep F hVU`), the topology induced by
`Subtype.val` from the flexibility coefficient topology `flexCoeffTopology hlc F U`
on `A(U) = F.residualRep U`.  Residual analogue of `layerNormImageCoeffTopology` /
`coeffFiltCoeffTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageCoeffTopology
    (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    TopologicalSpace ↥(residualNormImageRep F hVU) :=
  TopologicalSpace.induced
    (Subtype.val : ↥(residualNormImageRep F hVU) → ↥(F.residualRep U))
    (flexCoeffTopology hlc F U)

omit [TotallyDisconnectedSpace G] in
/-- **`N_{U/V} A(V)` is compact** for `residualNormImageCoeffTopology`: it is the
`residualNormImage_isClosed`-closed subset of the compact coefficient module
`A(U)` (`flexCoeffTopology_compactSpace`, using `hcl`); a closed subset of a
compact space is compact.  Residual analogue of
`layerNormImageCoeffTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCoeffTopology_compactSpace (hlc : IsLevelCompact A)
    (F : FlexibleFamily A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @CompactSpace _ (residualNormImageCoeffTopology hlc F hVU) := by
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @CompactSpace _ tU := flexCoeffTopology_compactSpace hlc F hcl U
  have hcl' : @IsClosed _ tU
      (SetLike.coe (LinearMap.range (F.residualNormTransitionMap hVU))) :=
    residualNormImage_isClosed hlc F hcl hVU
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

omit [TotallyDisconnectedSpace G] in
/-- **`N_{U/V} A(V)` is Hausdorff** for `residualNormImageCoeffTopology`: a
subspace of the Hausdorff coefficient module `A(U)` (`flexCoeffTopology_t2Space`).
Residual analogue of `layerNormImageCoeffTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCoeffTopology_t2Space (hlc : IsLevelCompact A)
    (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @T2Space _ (residualNormImageCoeffTopology hlc F hVU) := by
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tU := flexCoeffTopology_t2Space hlc F U
  exact @T2Space.of_injective_continuous _ _
    (residualNormImageCoeffTopology hlc F hVU) tU _
    (Subtype.val : ↥(residualNormImageRep F hVU) → ↥(F.residualRep U))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tU)

omit [TotallyDisconnectedSpace G] in
/-- **`N_{U/V} A(V)` is a topological additive group** for
`residualNormImageCoeffTopology`: a submodule (hence additive subgroup) of the
topological additive group coefficient module `A(U)`
(`flexCoeffTopology_isTopologicalAddGroup`, `Submodule.isTopologicalAddGroup`).
Residual analogue of `layerNormImageCoeffTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCoeffTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsTopologicalAddGroup _ (residualNormImageCoeffTopology hlc F hVU) _ := by
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @IsTopologicalAddGroup _ tU _ :=
    flexCoeffTopology_isTopologicalAddGroup hlc F U
  exact Submodule.isTopologicalAddGroup (LinearMap.range (F.residualNormTransitionMap hVU))

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the residual `G/U`-action on `N_{U/V} A(V)`** for
`residualNormImageCoeffTopology`.  The subrepresentation action
`(residualNormImageRep F hVU).ρ h` is the restriction of the residual action
`(F.residualRep U).ρ h` on `A(U)` (`Subtype.val` intertwines the two by `rfl`),
which is continuous for `flexCoeffTopology` by `flexCoeffTopology_continuous_rho`;
since `N_{U/V} A(V)` carries the induced subspace topology, restrict via
`continuous_induced_rng` / `continuous_induced_dom`.  Residual analogue of
`layerNormImageCoeffTopology_continuous_rho` / `coeffFiltCoeffTopology_continuous_rho`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCoeffTopology_continuous_rho (hlc : IsLevelCompact A)
    (F : FlexibleFamily A) {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (residualNormImageCoeffTopology hlc F hVU)
      (residualNormImageCoeffTopology hlc F hVU)
      ⇑((residualNormImageRep F hVU).ρ h) := by
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let tU : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  refine continuous_induced_rng.mpr ?_
  have hcont := (flexCoeffTopology_continuous_rho hlc F U h).comp
    (@continuous_induced_dom _ _
      (Subtype.val : ↥(residualNormImageRep F hVU) → ↥(F.residualRep U)) tU)
  exact hcont.congr (fun _ => rfl)

end CoefficientTopology

section TermTopology

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

private abbrev residualNormImageMod := ↥(residualNormImageRep F hVU)

/-- **Product topology on the terms of `tateComplex (residualNormImageRep F hVU)`**
(`cf:flexibility`, blueprint.tex ~7353).  Every term is a finite index set of copies
of the compact residual norm-image coefficient module `N_{U/V} A(V)` (topology
`residualNormImageCoeffTopology`):
* nonnegative degree `(m : ℕ)`: a genuine `Pi` with the product topology;
* strictly negative degree `.negSucc m`: the `Finsupp`, whose topology is
  transported through `Finsupp.addEquivFunOnFinite` from the product topology.

Residual analogue of `flexTermTopology` / `layerNormImageTermTopology`, but
anchored on `residualNormImageCoeffTopology hlc F hVU`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageTermTopology :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (residualNormImageRep F hVU)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => residualNormImageMod F hVU)
        (fun _ => residualNormImageCoeffTopology hlc F hVU)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageMod F hVU) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → residualNormImageMod F hVU))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => residualNormImageMod F hVU)
          (fun _ => residualNormImageCoeffTopology hlc F hVU))

omit [TotallyDisconnectedSpace G] in
/-- Each residual norm-image Tate term is compact for
`residualNormImageTermTopology` (via the closedness premise `hcl`, threaded
through `residualNormImageCoeffTopology_compactSpace`). -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    (j : ℤ) :
    @CompactSpace _ (residualNormImageTermTopology hlc F hVU j) := by
  let : TopologicalSpace (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  let : CompactSpace (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology_compactSpace hlc F hcl hVU
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageMod F hVU) :=
        residualNormImageTermTopology hlc F hVU (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

omit [TotallyDisconnectedSpace G] in
/-- Each residual norm-image Tate term is Hausdorff for
`residualNormImageTermTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_t2Space (j : ℤ) :
    @T2Space _ (residualNormImageTermTopology hlc F hVU j) := by
  let : TopologicalSpace (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  let : T2Space (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology_t2Space hlc F hVU
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageMod F hVU) :=
        residualNormImageTermTopology hlc F hVU (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

omit [TotallyDisconnectedSpace G] in
/-- Each residual norm-image Tate term is a topological additive group for
`residualNormImageTermTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (residualNormImageTermTopology hlc F hVU j) _ := by
  let : TopologicalSpace (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  let : IsTopologicalAddGroup (residualNormImageMod F hVU) :=
    residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace
          ((tateComplex (residualNormImageRep F hVU)).X (Int.negSucc m)) :=
        residualNormImageTermTopology hlc F hVU (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageMod F hVU) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → residualNormImageMod F hVU)) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

private abbrev residualNormImageCM := ↥(residualNormImageRep F hVU)

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`.  Copy of `flex_neg_one_pow_smul_eq_zsmul`. -/
private theorem residualNormImage_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(residualNormImageRep F hVU)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the nonnegative-degree residual norm-image Tate differential**
(cochain coboundary), mirroring `flexTermTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU (n : ℤ))
      (residualNormImageTermTopology hlc F hVU ((n : ℤ) + 1))
      ⇑((tateComplex (residualNormImageRep F hVU)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  let : IsTopologicalAddGroup (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU)
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (residualNormImageRep F hVU) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (residualNormImageCoeffTopology_continuous_rho hlc F hVU (g 0)).comp
      (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact residualNormImage_neg_one_pow_smul_eq_zsmul F hVU _
      (a (Fin.contractNth j (· * ·) g))

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the strictly-negative-degree residual norm-image Tate
differential** (chain boundary), mirroring `flexTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ)))
      (residualNormImageTermTopology hlc F hVU (-(m + 1 : ℤ)))
      ⇑((tateComplex (residualNormImageRep F hVU)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  have : IsTopologicalAddGroup (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU
  let tDomX : TopologicalSpace
      ((tateComplex (residualNormImageRep F hVU)).X (-(m + 2 : ℤ))) :=
    residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace
      ((tateComplex (residualNormImageRep F hVU)).X (-(m + 1 : ℤ))) :=
    residualNormImageTermTopology hlc F hVU (-(m + 1 : ℤ))
  let tDom : TopologicalSpace
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) :=
    residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ))
  let tCod : TopologicalSpace
      ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) :=
    residualNormImageTermTopology hlc F hVU (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (residualNormImageRep F hVU)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d (residualNormImageRep F hVU) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : residualNormImageTermTopology hlc F hVU (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU => x g) := by
    intro g
    have he : @Continuous _ _ (residualNormImageTermTopology hlc F hVU (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  dsimp only
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU =>
        (eC ((groupHomology.inhomogeneousChains.d (residualNormImageRep F hVU) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d (residualNormImageRep F hVU) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d (residualNormImageRep F hVU) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d (residualNormImageRep F hVU) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (residualNormImageCoeffTopology_continuous_rho hlc F hVU (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr
        (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) => ?_)
      -- BUMP (bump-final-green-16): `simp only [Function.comp_apply]` no longer fires on the
      -- `(tateComplex …).X (-(m+2)) ≡ (Fin (m+1) → G⧸U) →₀ …` carrier seam (A.1); the `comp`
      -- unfolds definitionally, so close by `exact` at `default`.
      exact (residualNormImage_neg_one_pow_smul_eq_zsmul F hVU _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Continuity of the norm-seam residual norm-image Tate differential** `d (-1) 0`,
the Tate norm, mirroring `flexTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_continuous_tateNorm :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU (-1))
      (residualNormImageTermTopology hlc F hVU 0)
      ⇑((tateComplex (residualNormImageRep F hVU)).d (-1) 0).hom := by
  let : TopologicalSpace (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology hlc F hVU
  let : IsTopologicalAddGroup (residualNormImageCM F hVU) :=
    residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU
  have hnorm : @Continuous _ _ (residualNormImageCoeffTopology hlc F hVU)
      (residualNormImageCoeffTopology hlc F hVU)
      ⇑((residualNormImageRep F hVU).ρ.norm) := by
    have hval : ⇑((residualNormImageRep F hVU).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup, (residualNormImageRep F hVU).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, (residualNormImageRep F hVU).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => residualNormImageCoeffTopology_continuous_rho hlc F hVU h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) :=
    residualNormImageTermTopology hlc F hVU (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((residualNormImageRep F hVU).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU)) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ residualNormImageCM F hVU,
      ⇑((residualNormImageRep F hVU).tateNorm.hom) f = fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (residualNormImageRep F hVU).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
          (residualNormImageRep F hVU).ρ.norm (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → residualNormImageCM F hVU =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (residualNormImageRep F hVU).ρ.norm (F' default)) (⇑e f)
    = ⇑((residualNormImageRep F hVU).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of every residual norm-image Tate-complex differential**
(`cf:flexibility`, blueprint.tex ~7353).  Dispatches on the successor relation to
`residualNormImageTermTopology_continuous_cochain_d`,
`residualNormImageTermTopology_continuous_chain_d`, and
`residualNormImageTermTopology_continuous_tateNorm`; off-relation differentials
vanish.  Residual analogue of `flexTermTopology_continuous_d` /
`layerNormImageTermTopology_continuous_d`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU i)
      (residualNormImageTermTopology hlc F hVU j)
      ⇑((tateComplex (residualNormImageRep F hVU)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact residualNormImageTermTopology_continuous_cochain_d hlc F hVU n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact residualNormImageTermTopology_continuous_tateNorm hlc F hVU
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact residualNormImageTermTopology_continuous_chain_d hlc F hVU m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (residualNormImageTermTopology hlc F hVU i)
      (residualNormImageTermTopology hlc F hVU j) 0

end DifferentialContinuity

section InclusionContinuity

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Continuity of the residual norm-image coefficient inclusion**
`N_{U/V} A(V) ↪ A(U)` (`residualNormImageSubtype F hVU`), for the coefficient
subspace topologies: the source `residualNormImageCoeffTopology` is by definition
the `Subtype.val`-induced topology from `flexCoeffTopology hlc F U`, and the map
is that very `Subtype.val`; so it is `continuous_induced_dom`.  Residual analogue
of `layerNormImageCoeff_continuous_subtype`. -/
theorem residualNormImageCoeff_continuous_subtype {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @Continuous _ _ (residualNormImageCoeffTopology hlc F hVU) (flexCoeffTopology hlc F U)
      ⇑(residualNormImageSubtype F hVU).hom :=
  continuous_induced_dom

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Continuity of the residual norm-image tower coefficient inclusion**
`N_{U/W} A(W) ↪ N_{U/V} A(V)` (`residualNormImageTowerIncl F hWV hVU`): both
coefficient topologies are `Subtype.val`-induced from the ambient
`flexCoeffTopology hlc F U`, and the inclusion composed with the target
`Subtype.val` is the source `Subtype.val`; so
`continuous_induced_rng.mpr continuous_induced_dom`.  Residual analogue of
`layerNormImageCoeff_continuous_towerIncl`. -/
theorem residualNormImageCoeff_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @Continuous _ _ (residualNormImageCoeffTopology hlc F (hWV.trans hVU))
      (residualNormImageCoeffTopology hlc F hVU)
      ⇑(residualNormImageTowerIncl F hWV hVU).hom := by
  refine continuous_induced_rng.mpr ?_
  exact @continuous_induced_dom _ _
    (Subtype.val : ↥(residualNormImageRep F (hWV.trans hVU)) → ↥(F.residualRep U))
    (flexCoeffTopology hlc F U)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Term-level continuity of the residual norm-image inclusion Tate chain map.**
Instance of `tateTermTopo_continuous_map` on the continuous coefficient inclusion
`residualNormImageCoeff_continuous_subtype`.  Residual analogue of
`layerNormImageTerm_continuous_subtype`. -/
theorem residualNormImageTerm_continuous_subtype {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU i) (flexTermTopology hlc F U i)
      ⇑((tateComplex.map (residualNormImageSubtype F hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (residualNormImageSubtype F hVU)
    (residualNormImageCoeffTopology hlc F hVU) (flexCoeffTopology hlc F U)
    (residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU)
    (flexCoeffTopology_isTopologicalAddGroup hlc F U)
    (residualNormImageCoeff_continuous_subtype hlc F hVU) i

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Term-level continuity of the residual norm-image tower inclusion Tate chain
map.**  Instance of `tateTermTopo_continuous_map` on the continuous coefficient
inclusion `residualNormImageCoeff_continuous_towerIncl`.  Residual analogue of
`layerNormImageTerm_continuous_towerIncl`. -/
theorem residualNormImageTerm_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F (hWV.trans hVU) i)
      (residualNormImageTermTopology hlc F hVU i)
      ⇑((tateComplex.map (residualNormImageTowerIncl F hWV hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (residualNormImageTowerIncl F hWV hVU)
    (residualNormImageCoeffTopology hlc F (hWV.trans hVU))
    (residualNormImageCoeffTopology hlc F hVU)
    (residualNormImageCoeffTopology_isTopologicalAddGroup hlc F (hWV.trans hVU))
    (residualNormImageCoeffTopology_isTopologicalAddGroup hlc F hVU)
    (residualNormImageCoeff_continuous_towerIncl hlc F hWV hVU) i

end InclusionContinuity

section LayerTopology

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

/-- **Short complex of the residual norm-image Tate complex at degree `i`**, for
the coefficient module `residualNormImageRep F hVU`.  Residual analogue of
`coeffFiltSc`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev residualNormImageSc (i : ℤ) : ShortComplex (ModuleCat k) :=
  (tateComplex (residualNormImageRep F hVU)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the residual norm-image Tate group.
Residual analogue of `coeffFiltCycles`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev residualNormImageCycles (i : ℤ) :
    Submodule k ((residualNormImageSc F hVU i).X₂) :=
  LinearMap.ker (residualNormImageSc F hVU i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the residual norm-image Tate
group, the Mathlib explicit homology model `ker sc.g ⧸ range sc.moduleCatToCycles`.
Residual analogue of `coeffFiltQuot`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev residualNormImageQuot (i : ℤ) : Type u :=
  ↑(residualNormImageSc F hVU i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract residual norm-image Tate layer to the concrete
model**.  The layer `(tateCohomologyFunctor i).obj M` is (defeq) `sc.homology`,
and `ShortComplex.moduleCatHomologyIso` identifies it linearly with `Zⁱ/Bⁱ`.
Residual analogue of `coeffFiltHomologyEquiv`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualNormImageHomologyEquiv (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU) ≃+
      residualNormImageQuot F hVU i :=
  (ShortComplex.moduleCatHomologyIso (residualNormImageSc F hVU i)).toLinearEquiv.toAddEquiv

omit [TotallyDisconnectedSpace G] in
/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term: for
`residualNormImageTermTopology`, `Zⁱ = ker (sc.g)` is the preimage of `{0}` under
the continuous additive map `sc.g` (`residualNormImageTermTopology_continuous_d`)
into the Hausdorff term `X₃` (`residualNormImageTermTopology_t2Space`).  Residual
analogue of `coeffFiltTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_isClosed_cycles (i : ℤ) :
    @IsClosed _ (residualNormImageTermTopology hlc F hVU i)
      (residualNormImageCycles F hVU i : Set ((residualNormImageSc F hVU i).X₂)) := by
  let tX₂ : TopologicalSpace ((residualNormImageSc F hVU i).X₂) :=
    residualNormImageTermTopology hlc F hVU i
  let tX₃ : TopologicalSpace ((residualNormImageSc F hVU i).X₃) :=
    residualNormImageTermTopology hlc F hVU ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := residualNormImageTermTopology_t2Space hlc F hVU _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(residualNormImageSc F hVU i).g.hom :=
    residualNormImageTermTopology_continuous_d hlc F hVU i ((ComplexShape.up ℤ).next i)
  have hset : (residualNormImageCycles F hVU i : Set ((residualNormImageSc F hVU i).X₂)) =
      ⇑(residualNormImageSc F hVU i).g.hom ⁻¹' {0} := by
    ext x
    simp only [residualNormImageCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (residualNormImageSc F hVU i).X₃))

/-- Subspace topology on the cocycles `Zⁱ = residualNormImageCycles`, induced
from `residualNormImageTermTopology` on the degree-`i` term.  Residual analogue
of `coeffFiltCyclesTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageCyclesTopology (i : ℤ) :
    TopologicalSpace ↥(residualNormImageCycles F hVU i) :=
  TopologicalSpace.induced Subtype.val (residualNormImageTermTopology hlc F hVU i)

omit [TotallyDisconnectedSpace G] in
/-- **`Zⁱ` is compact** for `residualNormImageCyclesTopology`: a closed subset
(`residualNormImageTermTopology_isClosed_cycles`) of the compact term `X₂`
(`residualNormImageTermTopology_compactSpace`, needing the closedness premise
`hcl`).  Residual analogue of `coeffFiltCyclesTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @CompactSpace _ (residualNormImageCyclesTopology hlc F hVU i) := by
  let tX₂ : TopologicalSpace ((residualNormImageSc F hVU i).X₂) :=
    residualNormImageTermTopology hlc F hVU i
  have : @CompactSpace _ tX₂ := residualNormImageTermTopology_compactSpace hlc F hVU hcl i
  have hcl' : @IsClosed _ tX₂ (residualNormImageCycles F hVU i : Set _) :=
    residualNormImageTermTopology_isClosed_cycles hlc F hVU i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

omit [TotallyDisconnectedSpace G] in
/-- **`Zⁱ` is Hausdorff** for `residualNormImageCyclesTopology`: a subspace of the
Hausdorff term `X₂` (`residualNormImageTermTopology_t2Space`).  Residual analogue
of `coeffFiltCyclesTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesTopology_t2Space (i : ℤ) :
    @T2Space _ (residualNormImageCyclesTopology hlc F hVU i) := by
  let tX₂ : TopologicalSpace ((residualNormImageSc F hVU i).X₂) :=
    residualNormImageTermTopology hlc F hVU i
  have : @T2Space _ tX₂ := residualNormImageTermTopology_t2Space hlc F hVU i
  exact inferInstance

omit [TotallyDisconnectedSpace G] in
/-- **`Zⁱ` is a topological additive group** for `residualNormImageCyclesTopology`:
a submodule of the topological additive group term `X₂`
(`residualNormImageTermTopology_isTopologicalAddGroup`).  Residual analogue of
`coeffFiltCyclesTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesTopology_isTopologicalAddGroup (i : ℤ) :
    @IsTopologicalAddGroup _ (residualNormImageCyclesTopology hlc F hVU i) _ := by
  let tX₂ : TopologicalSpace ((residualNormImageSc F hVU i).X₂) :=
    residualNormImageTermTopology hlc F hVU i
  have : @IsTopologicalAddGroup _ tX₂ _ :=
    residualNormImageTermTopology_isTopologicalAddGroup hlc F hVU i
  exact Submodule.isTopologicalAddGroup (residualNormImageCycles F hVU i)

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the boundary corestriction `moduleCatToCycles`**: the
`Bⁱ`-generator `sc.moduleCatToCycles` into the cocycles `Zⁱ` is continuous; its
composite with `Subtype.val` is (defeq) `sc.f.hom = d (prev i) i`, continuous by
`residualNormImageTermTopology_continuous_d`.  Residual analogue of
`coeffFiltTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_continuous_moduleCatToCycles (i : ℤ) :
    @Continuous _ _ (residualNormImageTermTopology hlc F hVU ((ComplexShape.up ℤ).prev i))
      (residualNormImageCyclesTopology hlc F hVU i)
      ⇑(residualNormImageSc F hVU i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((residualNormImageSc F hVU i).X₁) :=
    residualNormImageTermTopology hlc F hVU ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((residualNormImageSc F hVU i).X₂) :=
    residualNormImageTermTopology hlc F hVU i
  refine continuous_induced_rng.mpr ?_
  exact residualNormImageTermTopology_continuous_d hlc F hVU ((ComplexShape.up ℤ).prev i) i

/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = ker g`, matching the `moduleCatLeftHomologyData.H = Zⁱ/Bⁱ` model.  Residual
analogue of `coeffFiltBoundaries`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev residualNormImageBoundaries (i : ℤ) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (residualNormImageSc F hVU i).g.hom).module (RingHom.id k) _
    (residualNormImageSc F hVU i).moduleCatToCycles

omit [TotallyDisconnectedSpace G] in
/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**:
`Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`residualNormImageTermTopology_continuous_moduleCatToCycles`) of the compact
degree-`(i-1)` term `X₁` (`residualNormImageTermTopology_compactSpace`, needing
`hcl`), hence compact; a compact subset of the Hausdorff cocycles
(`residualNormImageCyclesTopology_t2Space`) is closed.  Residual analogue of
`coeffFiltTermTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageTermTopology_isClosed_boundaries
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @IsClosed _ (residualNormImageCyclesTopology hlc F hVU i)
      (SetLike.coe (residualNormImageBoundaries F hVU i)) := by
  let tCyc : TopologicalSpace ↥(residualNormImageCycles F hVU i) :=
    residualNormImageCyclesTopology hlc F hVU i
  let tX₁ : TopologicalSpace ((residualNormImageSc F hVU i).X₁) :=
    residualNormImageTermTopology hlc F hVU ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    residualNormImageTermTopology_compactSpace hlc F hVU hcl ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := residualNormImageCyclesTopology_t2Space hlc F hVU i
  have hcont := residualNormImageTermTopology_continuous_moduleCatToCycles hlc F hVU i
  have hset : SetLike.coe (residualNormImageBoundaries F hVU i)
      = Set.range ⇑(residualNormImageSc F hVU i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (residualNormImageSc F hVU i).g.hom).module (RingHom.id k) _
      (residualNormImageSc F hVU i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **Quotient topology on the concrete residual norm-image `Zⁱ/Bⁱ`**.
`residualNormImageQuot` is defeq to the `Submodule` quotient
`↥(residualNormImageCycles F hVU i) ⧸ Bⁱ`; we give it the quotient topology of
`residualNormImageCyclesTopology`.  Residual analogue of `coeffFiltQuotTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageQuotTopology (i : ℤ) :
    TopologicalSpace (residualNormImageQuot F hVU i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(residualNormImageCycles F hVU i) _ _
    (LinearMap.ker (residualNormImageSc F hVU i).g.hom).module
    (residualNormImageCyclesTopology hlc F hVU i) (residualNormImageBoundaries F hVU i)

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image `Zⁱ/Bⁱ` is compact** for
`residualNormImageQuotTopology`: the quotient of the compact cocycles `Zⁱ`
(`residualNormImageCyclesTopology_compactSpace`) by `Bⁱ`.  Residual analogue of
`coeffFiltQuotTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageQuotTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @CompactSpace _ (residualNormImageQuotTopology hlc F hVU i) := by
  let tCyc : TopologicalSpace ↥(residualNormImageCycles F hVU i) :=
    residualNormImageCyclesTopology hlc F hVU i
  have : @CompactSpace _ tCyc := residualNormImageCyclesTopology_compactSpace hlc F hVU hcl i
  exact @Quotient.compactSpace _ tCyc _ _

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image `Zⁱ/Bⁱ` is a topological additive group** for
`residualNormImageQuotTopology`: the quotient of the topological additive group
`Zⁱ` (`residualNormImageCyclesTopology_isTopologicalAddGroup`) by the submodule
`Bⁱ`.  Residual analogue of `coeffFiltQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageQuotTopology_isTopologicalAddGroup (i : ℤ) :
    @IsTopologicalAddGroup (residualNormImageQuot F hVU i)
      (residualNormImageQuotTopology hlc F hVU i) _ := by
  let tCyc : TopologicalSpace ↥(residualNormImageCycles F hVU i) :=
    residualNormImageCyclesTopology hlc F hVU i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    residualNormImageCyclesTopology_isTopologicalAddGroup hlc F hVU i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(residualNormImageCycles F hVU i) _ _
      (LinearMap.ker (residualNormImageSc F hVU i).g.hom).module tCyc
      (residualNormImageBoundaries F hVU i) _

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image `Zⁱ/Bⁱ` is Hausdorff** for
`residualNormImageQuotTopology`: the quotient of the Hausdorff topological
additive group `Zⁱ` by the **closed** submodule `Bⁱ`
(`residualNormImageTermTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`.  Residual analogue of
`coeffFiltQuotTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageQuotTopology_t2Space
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @T2Space (residualNormImageQuot F hVU i) (residualNormImageQuotTopology hlc F hVU i) := by
  let tCyc : TopologicalSpace ↥(residualNormImageCycles F hVU i) :=
    residualNormImageCyclesTopology hlc F hVU i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    residualNormImageCyclesTopology_isTopologicalAddGroup hlc F hVU i
  have hcl' : IsClosed (SetLike.coe (residualNormImageBoundaries F hVU i)) :=
    residualNormImageTermTopology_isClosed_boundaries hlc F hVU hcl i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(residualNormImageCycles F hVU i) _ _
      (LinearMap.ker (residualNormImageSc F hVU i).g.hom).module tCyc
      (residualNormImageBoundaries F hVU i) _ hcl'
  exact @T25Space.t2Space (residualNormImageQuot F hVU i)
    (residualNormImageQuotTopology hlc F hVU i)
    (@T3Space.t25Space (residualNormImageQuot F hVU i)
      (residualNormImageQuotTopology hlc F hVU i) h3)

/-- **Topology on the abstract residual norm-image Tate layer**
`(_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU)`.  Transported from
the concrete compact-Hausdorff topological-group model `Zⁱ/Bⁱ`
(`residualNormImageQuotTopology`) across the additive equivalence
`residualNormImageHomologyEquiv`, as the induced topology.  Residual analogue of
`coeffFiltLayerTopology` / `layerNormImageLayerTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageLayerTopology (i : ℤ) :
    TopologicalSpace ((_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU)) :=
  TopologicalSpace.induced ⇑(residualNormImageHomologyEquiv F hVU i)
    (residualNormImageQuotTopology hlc F hVU i)

omit [TotallyDisconnectedSpace G] in
/-- **The abstract residual norm-image Tate layer is compact** for
`residualNormImageLayerTopology`.  Transported across the homeomorphism
`residualNormImageHomologyEquiv` (inducing by `rfl`) from the compact concrete
model.  Residual analogue of `coeffFiltLayerTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageLayerTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @CompactSpace _ (residualNormImageLayerTopology hlc F hVU i) := by
  let tQ : TopologicalSpace (residualNormImageQuot F hVU i) :=
    residualNormImageQuotTopology hlc F hVU i
  have : @CompactSpace _ tQ := residualNormImageQuotTopology_compactSpace hlc F hVU hcl i
  let : TopologicalSpace
      ((_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU i
  exact (Equiv.toHomeomorphOfIsInducing
    (residualNormImageHomologyEquiv F hVU i).toEquiv ⟨rfl⟩).symm.compactSpace

omit [TotallyDisconnectedSpace G] in
/-- **The abstract residual norm-image Tate layer is Hausdorff** for
`residualNormImageLayerTopology`.  Transported across
`residualNormImageHomologyEquiv` (inducing by `rfl`) from the Hausdorff concrete
model.  Residual analogue of `coeffFiltLayerTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageLayerTopology_t2Space
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) (i : ℤ) :
    @T2Space _ (residualNormImageLayerTopology hlc F hVU i) := by
  let tQ : TopologicalSpace (residualNormImageQuot F hVU i) :=
    residualNormImageQuotTopology hlc F hVU i
  have : @T2Space _ tQ := residualNormImageQuotTopology_t2Space hlc F hVU hcl i
  let : TopologicalSpace
      ((_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU i
  exact (Equiv.toHomeomorphOfIsInducing
    (residualNormImageHomologyEquiv F hVU i).toEquiv ⟨rfl⟩).symm.t2Space

omit [TotallyDisconnectedSpace G] in
/-- **The abstract residual norm-image Tate layer is a topological additive
group** for `residualNormImageLayerTopology`.  Transported across
`residualNormImageHomologyEquiv` (inducing by `rfl`) from the topological
additive group concrete model.  Residual analogue of
`coeffFiltLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageLayerTopology_isTopologicalAddGroup (i : ℤ) :
    @IsTopologicalAddGroup _ (residualNormImageLayerTopology hlc F hVU i) _ := by
  let tQ : TopologicalSpace (residualNormImageQuot F hVU i) :=
    residualNormImageQuotTopology hlc F hVU i
  have : @IsTopologicalAddGroup _ tQ _ :=
    residualNormImageQuotTopology_isTopologicalAddGroup hlc F hVU i
  let : TopologicalSpace
      ((_root_.tateCohomologyFunctor i).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU i
  exact Topology.IsInducing.isTopologicalAddGroup (residualNormImageHomologyEquiv F hVU i) ⟨rfl⟩

end LayerTopology

section LayerContinuity

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Tate-layer continuity of the residual norm-image inclusion-induced map**
`(tateCohomologyFunctor i).map (residualNormImageSubtype F hVU)`, from
`residualNormImageLayerTopology hlc F hVU i` to `flexLayerTopology hlc F U i`.
The functorial map is `ShortComplex.homologyMap` of the degree-`i` short-complex
morphism of `tateComplex.map (residualNormImageSubtype F hVU)`, and both layer
topologies are (defeq) `scLayerTopology`; apply the reusable engine
`scLayer_continuous_homologyMap` with the term-map continuity
`residualNormImageTerm_continuous_subtype`.  Residual analogue of
`layerNormImageLayer_continuous_subtype`. -/
theorem residualNormImageLayer_continuous_subtype {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @Continuous _ _ (residualNormImageLayerTopology hlc F hVU i) (flexLayerTopology hlc F U i)
      ⇑((_root_.tateCohomologyFunctor i).map (residualNormImageSubtype F hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (residualNormImageSubtype F hVU)))
    (residualNormImageTerm_continuous_subtype hlc F hVU i)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Tate-layer continuity of the residual norm-image tower inclusion-induced
map** `(tateCohomologyFunctor i).map (residualNormImageTowerIncl F hWV hVU)`, from
`residualNormImageLayerTopology hlc F (hWV.trans hVU) i` to
`residualNormImageLayerTopology hlc F hVU i`, via the SAME engine
`scLayer_continuous_homologyMap` fed with
`residualNormImageTerm_continuous_towerIncl`.  Residual analogue of
`layerNormImageLayer_continuous_towerIncl`. -/
theorem residualNormImageLayer_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    @Continuous _ _ (residualNormImageLayerTopology hlc F (hWV.trans hVU) i)
      (residualNormImageLayerTopology hlc F hVU i)
      ⇑((_root_.tateCohomologyFunctor i).map (residualNormImageTowerIncl F hWV hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (residualNormImageTowerIncl F hWV hVU)))
    (residualNormImageTerm_continuous_towerIncl hlc F hWV hVU i)

end LayerContinuity

section HomologyCarrier

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n]

/-- **The presentation `AddEquiv`** from the abstract residual norm-image Tate
layer at `i = -(n+1)` to the group-homology carrier
`Hₙ(G/U, residualNormImageRep F hVU) = homology (residualNormImageRep F hVU) n`,
extracted from the presentation iso `tateNegIsoHomology (residualNormImageRep F hVU)`.
Residual analogue of `normImageHomologyCarrierEquiv` /
`residualHomologyCarrierEquiv`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualNormImageHomologyCarrierEquiv :
    (_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU) ≃+
      groupHomology (residualNormImageRep F hVU) n :=
  (tateNegIsoHomology (residualNormImageRep F hVU) (-((n : ℤ) + 1)) n
    rfl).toLinearEquiv.toAddEquiv

/-- **Compact-Hausdorff topological-group topology on the residual norm-image
homology carrier** `Hₙ(G/U, residualNormImageRep F hVU)`.  Transport of the
abstract residual norm-image Tate-layer topology `residualNormImageLayerTopology`
at `i = -(n+1)` along the presentation `AddEquiv`
`residualNormImageHomologyCarrierEquiv` (induced along its inverse).  With this
topology `residualNormImageHomologyCarrierEquiv.symm` is inducing by `rfl`.
Residual analogue of `normImageHomologyCarrierTopology` /
`residualHomologyCarrierTopology`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageHomologyCarrierTopology :
    TopologicalSpace (groupHomology (residualNormImageRep F hVU) n) :=
  TopologicalSpace.induced ⇑(residualNormImageHomologyCarrierEquiv F hVU n).symm
    (residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1)))

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image homology carrier is compact** for
`residualNormImageHomologyCarrierTopology`.  Transported across the homeomorphism
`residualNormImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the compact
abstract residual norm-image Tate layer
(`residualNormImageLayerTopology_compactSpace`, using the closedness premise).
Residual analogue of `layerNormImageHomologyCarrierTopology_compactSpace` /
`residualHomologyCarrierTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageHomologyCarrierTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    @CompactSpace _ (residualNormImageHomologyCarrierTopology hlc F hVU n) := by
  let tL : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1))
  have : @CompactSpace _ tL :=
    residualNormImageLayerTopology_compactSpace hlc F hVU hcl (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (residualNormImageRep F hVU) n) :=
    residualNormImageHomologyCarrierTopology hlc F hVU n
  exact (Equiv.toHomeomorphOfIsInducing
    (residualNormImageHomologyCarrierEquiv F hVU n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image homology carrier is Hausdorff** for
`residualNormImageHomologyCarrierTopology`.  Transported across
`residualNormImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the
Hausdorff abstract residual norm-image Tate layer
(`residualNormImageLayerTopology_t2Space`, using the closedness premise).
Residual analogue of `layerNormImageHomologyCarrierTopology_t2Space` /
`residualHomologyCarrierTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageHomologyCarrierTopology_t2Space
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    @T2Space _ (residualNormImageHomologyCarrierTopology hlc F hVU n) := by
  let tL : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1))
  have : @T2Space _ tL :=
    residualNormImageLayerTopology_t2Space hlc F hVU hcl (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (residualNormImageRep F hVU) n) :=
    residualNormImageHomologyCarrierTopology hlc F hVU n
  exact (Equiv.toHomeomorphOfIsInducing
    (residualNormImageHomologyCarrierEquiv F hVU n).symm.toEquiv ⟨rfl⟩).symm.t2Space

omit [TotallyDisconnectedSpace G] in
/-- **The residual norm-image homology carrier is a topological additive group**
for `residualNormImageHomologyCarrierTopology`.  Transported across
`residualNormImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the
topological additive group abstract residual norm-image Tate layer
(`residualNormImageLayerTopology_isTopologicalAddGroup`).  Residual analogue of
`residualHomologyCarrierTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageHomologyCarrierTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (residualNormImageHomologyCarrierTopology hlc F hVU n) _ := by
  let tL : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    residualNormImageLayerTopology_isTopologicalAddGroup hlc F hVU (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (residualNormImageRep F hVU) n) :=
    residualNormImageHomologyCarrierTopology hlc F hVU n
  exact Topology.IsInducing.isTopologicalAddGroup
    (residualNormImageHomologyCarrierEquiv F hVU n).symm ⟨rfl⟩

end HomologyCarrier

section HomologyContinuity

variable (hlc : IsLevelCompact A) (F : FlexibleFamily A)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Continuity of the residual norm-image tower inclusion homology map**
`Hₙ(𝟙, N_{U/W} A(W) ↪ N_{U/V} A(V))` (`cf:flexibility`, coefficient level, `n ≥ 1`),
for `W ≤ V ≤ U`. The residual tower inclusion `residualNormImageTowerIncl F hWV hVU`
induces `groupHomology.map (𝟙 (G ⧸ U)) (residualNormImageTowerIncl F hWV hVU) n :
Hₙ(G/U, N_{U/W} A(W)) ⟶ Hₙ(G/U, N_{U/V} A(V))`, continuous for the coefficient-level
`residualNormImageHomologyCarrierTopology` on source and target.  Both carriers are
coefficient-level here, so the transport uses `residualNormImageHomologyCarrierEquiv`
on both sides, fed with the Tate-layer continuity
`residualNormImageLayer_continuous_towerIncl` and the presentation naturality square
`tateNegIsoHomology_hom_naturality (residualNormImageTowerIncl F hWV hVU)`.  Residual
analogue of `layerNormImageTowerIncl_homology_continuous`. -/
theorem residualNormImageTowerIncl_homology_continuous
    {W V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @Continuous _ _ (residualNormImageHomologyCarrierTopology hlc F (hWV.trans hVU) n)
      (residualNormImageHomologyCarrierTopology hlc F hVU n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualNormImageTowerIncl F hWV hVU) n).hom := by
  let tLW : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (residualNormImageRep F (hWV.trans hVU))) :=
    residualNormImageLayerTopology hlc F (hWV.trans hVU) (-((n : ℤ) + 1))
  let tLV : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1))
  let tCW : TopologicalSpace
      (groupHomology (residualNormImageRep F (hWV.trans hVU)) n) :=
    residualNormImageHomologyCarrierTopology hlc F (hWV.trans hVU) n
  let tCV : TopologicalSpace
      (groupHomology (residualNormImageRep F hVU) n) :=
    residualNormImageHomologyCarrierTopology hlc F hVU n
  have heW : @Continuous _ _ tCW tLW
      ⇑(residualNormImageHomologyCarrierEquiv F (hWV.trans hVU) n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (residualNormImageHomologyCarrierEquiv F (hWV.trans hVU) n).symm.toEquiv ⟨rfl⟩).continuous
  have heV : @Continuous _ _ tLV tCV ⇑(residualNormImageHomologyCarrierEquiv F hVU n) :=
    (Equiv.toHomeomorphOfIsInducing
      (residualNormImageHomologyCarrierEquiv F hVU n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLW tLV
      ⇑((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).map
          (residualNormImageTowerIncl F hWV hVU)).hom :=
    residualNormImageLayer_continuous_towerIncl hlc F hWV hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCW tCV
      (fun x => (residualNormImageHomologyCarrierEquiv F hVU n)
        (((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).map
            (residualNormImageTowerIncl F hWV hVU)).hom
          ((residualNormImageHomologyCarrierEquiv F (hWV.trans hVU) n).symm x))) :=
    (heV.comp hmid).comp heW
  have hconj := tateNegIsoHomology_hom_naturality (residualNormImageTowerIncl F hWV hVU)
    (-((n : ℤ) + 1)) n rfl
  have coeV : ∀ z, (residualNormImageHomologyCarrierEquiv F hVU n) z
      = (tateNegIsoHomology (residualNormImageRep F hVU)
          (-((n : ℤ) + 1)) n rfl).hom.hom z := fun _ => rfl
  have coeWsymm : ∀ x, (residualNormImageHomologyCarrierEquiv F (hWV.trans hVU) n).symm x
      = (tateNegIsoHomology (residualNormImageRep F (hWV.trans hVU))
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeV, coeWsymm]
  have happ := congrArg
    (fun m : (_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj
          (residualNormImageRep F (hWV.trans hVU)) ⟶
        groupHomology (residualNormImageRep F hVU) n =>
      m.hom ((tateNegIsoHomology (residualNormImageRep F (hWV.trans hVU))
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Continuity of the residual norm-image inclusion-induced homology map**
`Hₙ(𝟙, N_{U/V} A(V) ↪ A(U))` (`cf:flexibility`, residual coefficient level,
`n ≥ 1`).  The `G/U`-representation inclusion `residualNormImageSubtype F hVU :
residualNormImageRep F hVU ↪ F.residualRep U` induces
`groupHomology.map (𝟙 (G ⧸ U)) (residualNormImageSubtype F hVU) n :
Hₙ(G/U, residualNormImageRep F hVU) ⟶ Hₙ(G/U, F.residualRep U)`, continuous from
the residual-norm-image carrier topology `residualNormImageHomologyCarrierTopology`
on the source to the residual carrier topology `residualHomologyCarrierTopology`
on the target.  Residual analogue of `layerNormImageSubtype_homology_continuous`:
the map is the transport, across the presentation homeomorphisms
`residualNormImageHomologyCarrierEquiv` (source) and `residualHomologyCarrierEquiv`
(target, both inducing by `rfl`), of the Tate-layer inclusion-induced map
`(tateCohomologyFunctor (-(n+1))).map (residualNormImageSubtype F hVU)`, via the
presentation naturality square `tateNegIsoHomology_hom_naturality`; the Tate-layer
continuity is `residualNormImageLayer_continuous_subtype`. -/
theorem residualNormImageSubtype_homology_continuous
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @Continuous _ _ (residualNormImageHomologyCarrierTopology hlc F hVU n)
      (residualHomologyCarrierTopology hlc F U n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualNormImageSubtype F hVU) n).hom := by
  let tLV : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU)) :=
    residualNormImageLayerTopology hlc F hVU (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace
      (groupHomology (residualNormImageRep F hVU) n) :=
    residualNormImageHomologyCarrierTopology hlc F hVU n
  let tCU : TopologicalSpace (groupHomology (F.residualRep U) n) :=
    residualHomologyCarrierTopology hlc F U n
  have heV : @Continuous _ _ tCV tLV
      ⇑(residualNormImageHomologyCarrierEquiv F hVU n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (residualNormImageHomologyCarrierEquiv F hVU n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(residualHomologyCarrierEquiv F U n) :=
    (Equiv.toHomeomorphOfIsInducing
      (residualHomologyCarrierEquiv F U n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLV tLU
      ⇑((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).map
          (residualNormImageSubtype F hVU)).hom :=
    residualNormImageLayer_continuous_subtype hlc F hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (residualHomologyCarrierEquiv F U n)
        (((_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).map
            (residualNormImageSubtype F hVU)).hom
          ((residualNormImageHomologyCarrierEquiv F hVU n).symm x))) :=
    (heU.comp hmid).comp heV
  have hconj := tateNegIsoHomology_hom_naturality (residualNormImageSubtype F hVU)
    (-((n : ℤ) + 1)) n rfl
  have coeU : ∀ z, (residualHomologyCarrierEquiv F U n) z
      = (tateNegIsoHomology (F.residualRep U) (-((n : ℤ) + 1)) n rfl).hom.hom z :=
    fun _ => rfl
  have coeVsymm : ∀ x, (residualNormImageHomologyCarrierEquiv F hVU n).symm x
      = (tateNegIsoHomology (residualNormImageRep F hVU)
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (_root_.tateCohomologyFunctor (-((n : ℤ) + 1))).obj (residualNormImageRep F hVU) ⟶
        groupHomology (F.residualRep U) n =>
      m.hom ((tateNegIsoHomology (residualNormImageRep F hVU)
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end HomologyContinuity

end CFT.ClassFormations
