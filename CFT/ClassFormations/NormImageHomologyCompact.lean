/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FlexibilityProduct
import CFT.ClassFormations.GeneralDegreeNormImageFactor

/-!
# Norm-image homology König system, part 2/4, sub-step 1/4: coefficient topology

This module builds the coefficient-level compact Hausdorff topological-group
structure on the **norm-image coefficient**
`N_{U/V} A^V = LinearMap.range (layerNormTransition hVU)`, viewed as a
`G ⧸ U`-subrepresentation of the compact layer `A^U`
(`layerNormImageRep (A := A) hVU`, `GeneralDegreeNormImageFactor.lean`).

It mirrors the `CoefficientTopology` section of
`CFT/ClassFormations/FlexibilityLayerCompact.lean`: the norm-image coefficient is
a *closed submodule of the compact layer `A^U`*, exactly the
flexibility-coefficient situation, so we copy the `flexCoeffTopology*` proof
structure with the closed submodule `range (layerNormTransition hVU)` in place of
`F.sub U`.

## Closedness (the fresh ingredient)

Unlike the flexibility case, closedness here is *not* an extra hypothesis: the
range `N_{U/V} A^V` is the image of the **compact** layer `A^V`
(`hlc.compactSpace V`) under the **continuous** `layerNormTransition`
(`continuous_layerNormTransition hlc hVU`, with
`flexFactorTopology hlc _ = hlc.topology _` definitionally), hence compact, hence
closed in the Hausdorff `A^U` (`hlc.t2Space U`).

## Main definitions

* `normImageCoeffTopology hlc hVU` — the subspace topology on
  `N_{U/V} A^V = ↥(layerNormImageRep hVU)` induced from `hlc.topology U` on `A^U`.

with the accompanying `IsClosed`, `CompactSpace`, `T2Space`,
`IsTopologicalAddGroup` results.
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section CoefficientTopology

variable {A : Rep k G}

/-- **Closedness of the norm-image coefficient** `N_{U/V} A^V ⊆ A^U`
(`cf:universal-norms-lc`, `cf:flexibility`). The range of `layerNormTransition`
is the image of the compact layer `A^V` (`hlc.compactSpace V`) under the
continuous `layerNormTransition` (`continuous_layerNormTransition hlc hVU`, using
`flexFactorTopology hlc _ = hlc.topology _` definitionally), hence compact, hence
closed in the Hausdorff ambient layer `A^U` (`hlc.t2Space U`). -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageCoeff_isClosed [TotallyDisconnectedSpace G]
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsClosed _ (hlc.topology U.toOpenSubgroup)
      (SetLike.coe (LinearMap.range (layerNormTransition (A := A) hVU))) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
    hlc.topology V.toOpenSubgroup
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tV := hlc.compactSpace V.toOpenSubgroup
  have : @T2Space _ tU := hlc.t2Space U.toOpenSubgroup
  have hcont : @Continuous _ _ tV tU (layerNormTransition (A := A) hVU) :=
    continuous_layerNormTransition hlc hVU
  have hcpt : @IsCompact _ tU
      (Set.range (layerNormTransition (A := A) hVU)) :=
    @isCompact_range _ _ tV tU _ _ hcont
  have hset : SetLike.coe (LinearMap.range (layerNormTransition (A := A) hVU))
      = Set.range (layerNormTransition (A := A) hVU) := LinearMap.coe_range _
  rw [hset]
  exact @IsCompact.isClosed _ tU _ _ hcpt

/-- **Subspace topology on the norm-image coefficient module**
`N_{U/V} A^V = ↥(layerNormImageRep hVU)` (`cf:flexibility`). The carrier
`↥(layerNormImageRep hVU)` is defeq to `↥(LinearMap.range (layerNormTransition
hVU))`, a subtype of the ambient compact layer `A^U = Rep.quotientToInvariants A U.toSubgroup`.
We give it the topology induced by `Subtype.val` from the level-compact topology
`hlc.topology U.toOpenSubgroup` on `A^U`. Mirror of `flexCoeffTopology`. -/
-- blueprint.tex cf:flexibility (compact coefficient topology, i ≤ -2)
@[reducible] noncomputable def normImageCoeffTopology
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    TopologicalSpace ↥(layerNormImageRep (A := A) hVU) :=
  TopologicalSpace.induced
    (Subtype.val : ↥(layerNormImageRep (A := A) hVU) → ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

/-- **`N_{U/V} A^V` is compact** for `normImageCoeffTopology`: it is the closed
subset `N_{U/V} A^V ⊆ A^U` (`normImageCoeff_isClosed`) of the compact ambient
layer `A^U` (`hlc.compactSpace`); a closed subset of a compact space is compact.
Mirror of `flexCoeffTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (closed submodule ⇒ compact coefficient)
theorem normImageCoeffTopology_compactSpace [TotallyDisconnectedSpace G]
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @CompactSpace _ (normImageCoeffTopology hlc hVU) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tX := hlc.compactSpace U.toOpenSubgroup
  have hcl' : @IsClosed _ tX
      (SetLike.coe (LinearMap.range (layerNormTransition (A := A) hVU))) :=
    normImageCoeff_isClosed hlc hVU
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`N_{U/V} A^V` is Hausdorff** for `normImageCoeffTopology`: a subspace of the
Hausdorff ambient layer `A^U` (`hlc.t2Space`). Mirror of
`flexCoeffTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (compact coefficient Hausdorff)
theorem normImageCoeffTopology_t2Space
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @T2Space _ (normImageCoeffTopology hlc hVU) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  have : @T2Space _ tX := hlc.t2Space U.toOpenSubgroup
  exact @T2Space.of_injective_continuous _ _ (normImageCoeffTopology hlc hVU) tX _
    (Subtype.val : ↥(layerNormImageRep (A := A) hVU) → ↥(Rep.quotientToInvariants A U.toSubgroup))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tX)

/-- **`N_{U/V} A^V` is a topological additive group** for `normImageCoeffTopology`:
a submodule (hence additive subgroup) of the topological additive group ambient
layer `A^U` (`hlc.topologicalAddGroup`, `Submodule.isTopologicalAddGroup`). Mirror
of `flexCoeffTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (compact coefficient topological add group)
theorem normImageCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsTopologicalAddGroup _ (normImageCoeffTopology hlc hVU) _ := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tX _ := hlc.topologicalAddGroup U.toOpenSubgroup
  exact Submodule.isTopologicalAddGroup (LinearMap.range (layerNormTransition (A := A) hVU))

end CoefficientTopology

section TermTopology

variable {A : Rep k G}

/-- **Product topology on the terms of `tateComplex (layerNormImageRep hVU)`**
(`cf:universal-norms-lc`, `cf:flexibility`). Every term is a finite index set of
copies of the compact norm-image coefficient module `N_{U/V} A^V`
(`↥(layerNormImageRep hVU)`, topology `normImageCoeffTopology`):
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `((Fin m → G ⧸ U) → M)`, a genuine `Pi`, with the product topology;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `((Fin m → G ⧸ U) →₀ M)`, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology.

Mirror of `flexTermTopology` (and `wholeLayerTermTopology`) with factor topology
`normImageCoeffTopology`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[reducible] noncomputable def normImageTermTopology
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (layerNormImageRep (A := A) hVU)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => ↥(layerNormImageRep (A := A) hVU))
        (fun _ => normImageCoeffTopology hlc hVU)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(layerNormImageRep (A := A) hVU)) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → ↥(layerNormImageRep (A := A) hVU)))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => ↥(layerNormImageRep (A := A) hVU))
          (fun _ => normImageCoeffTopology hlc hVU))

/-- Each norm-image Tate term is compact for `normImageTermTopology`: a product
of copies of the compact norm-image coefficient group (nonneg), or its
homeomorphic `Finsupp` image (neg). Uses
`normImageCoeffTopology_compactSpace` from sub-step 1. Mirror of
`flexTermTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (norm-image Tate terms compact, i ≤ -2)
theorem normImageTermTopology_compactSpace [TotallyDisconnectedSpace G]
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)]
    (j : ℤ) :
    @CompactSpace _ (normImageTermTopology hlc hVU j) := by
  let : TopologicalSpace ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology hlc hVU
  let : CompactSpace ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology_compactSpace hlc hVU
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(layerNormImageRep (A := A) hVU)) :=
        normImageTermTopology hlc hVU (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each norm-image Tate term is Hausdorff for `normImageTermTopology`. Mirror of
`flexTermTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (norm-image Tate terms Hausdorff, i ≤ -2)
theorem normImageTermTopology_t2Space
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)]
    (j : ℤ) :
    @T2Space _ (normImageTermTopology hlc hVU j) := by
  let : TopologicalSpace ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology hlc hVU
  let : T2Space ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology_t2Space hlc hVU
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(layerNormImageRep (A := A) hVU)) :=
        normImageTermTopology hlc hVU (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each norm-image Tate term is a topological additive group for
`normImageTermTopology`. Mirror of
`flexTermTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (norm-image Tate terms topological add group, i ≤ -2)
theorem normImageTermTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)]
    (j : ℤ) :
    @IsTopologicalAddGroup _ (normImageTermTopology hlc hVU j) _ := by
  let : TopologicalSpace ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology hlc hVU
  let : IsTopologicalAddGroup ↥(layerNormImageRep (A := A) hVU) :=
    normImageCoeffTopology_isTopologicalAddGroup hlc hVU
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace
          ((tateComplex (layerNormImageRep (A := A) hVU)).X (Int.negSucc m)) :=
        normImageTermTopology hlc hVU (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(layerNormImageRep (A := A) hVU)) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → ↥(layerNormImageRep (A := A) hVU))) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)]

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Continuity of the `G/U`-action on the norm-image coefficient module**
`N_{U/V} A^V ⊆ A^U` (`cf:flexibility`). For each `h : G ⧸ U`, the action
`(layerNormImageRep hVU).ρ h` is continuous for `normImageCoeffTopology`.

The norm-image action is the restriction of the ambient `G/U`-action on
`A^U = Rep.quotientToInvariants A U` (definitionally, `layerNormImageRep` is a
`Rep.subrepresentation`), which is continuous by `continuous_layerAction` for
`hlc.topology U`; since `N_{U/V} A^V` carries the induced subspace topology,
restrict via `continuous_induced_rng`/`continuous_induced_dom`. Mirror of
`flexCoeffTopology_continuous_rho`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageCoeffTopology_continuous_rho (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (normImageCoeffTopology hlc hVU) (normImageCoeffTopology hlc hVU)
      ⇑((layerNormImageRep (A := A) hVU).ρ h) := by
  let tAmb : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ ρ h = (ambient ρ h) ∘ Subtype.val` (subrepresentation action is
  -- the restriction of the ambient action, definitionally).
  have hcont := (continuous_layerAction hlc U h).comp
    (@continuous_induced_dom _ _
      (Subtype.val : ↥(layerNormImageRep (A := A) hVU) →
        ↥(Rep.quotientToInvariants A U.toSubgroup)) tAmb)
  exact hcont.congr (fun _ => rfl)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`. -/
private theorem normImage_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(layerNormImageRep (A := A) hVU)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree norm-image Tate differential**
(cochain coboundary), mirroring `wholeLayerTermTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (normImageTermTopology hlc hVU (n : ℤ))
      (normImageTermTopology hlc hVU ((n : ℤ) + 1))
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace ((↥(layerNormImageRep (A := A) hVU))) := normImageCoeffTopology hlc hVU
  let : IsTopologicalAddGroup ((↥(layerNormImageRep (A := A) hVU))) :=
    normImageCoeffTopology_isTopologicalAddGroup hlc hVU
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)))
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)))
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (layerNormImageRep (A := A) hVU) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (normImageCoeffTopology_continuous_rho hlc hVU (g 0)).comp (continuous_apply _)
  · have hev : Continuous
        (fun a : (Fin n → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)) =>
          a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact normImage_neg_one_pow_smul_eq_zsmul hVU _ (a (Fin.contractNth j (· * ·) g))

-- Upstream seam: the `Finsupp.single`/`ite` coordinates of the chain boundary only match the
-- `Finsupp.addEquivFunOnFinite` model of `CochainComplex.ConnectData.X` at default transparency.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the strictly-negative-degree norm-image Tate differential**
(chain boundary), mirroring `wholeLayerTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- Long proof (≈73 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly bookkeeping: the topology `let`s pin the term topologies on
--   both spellings of the carriers (`tateComplex.X` vs the `Finsupp` model), then the chain
--   boundary is written coordinatewise and each summand is shown continuous.
-- * General lemma to extract, or a construction to fix?  Yes, across modules: this is the
--   fourth copy of one argument (`termTopology_`, `flexTermTopology_`,
--   `wholeTermTopology_continuous_chain_d`); all four are instances of "the inhomogeneous chain
--   boundary is continuous for the `Finsupp`-product topology of a coefficient with continuous
--   action".  That generic lemma spans three already-landed modules, so it is filed as task
--   `port-classformations-l13-2-1`; the module-local pieces
--   (`normImageCoeffTopology_continuous_rho`, the `zsmul` bridge) are extracted.
-- * Strategy suboptimal or circular?  Not circular (only earlier continuity lemmas are used).
theorem normImageTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (normImageTermTopology hlc hVU (-(m + 2 : ℤ)))
      (normImageTermTopology hlc hVU (-(m + 1 : ℤ)))
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace ((↥(layerNormImageRep (A := A) hVU))) := normImageCoeffTopology hlc hVU
  have : IsTopologicalAddGroup ((↥(layerNormImageRep (A := A) hVU))) :=
    normImageCoeffTopology_isTopologicalAddGroup hlc hVU
  let tDomX : TopologicalSpace
      ((tateComplex (layerNormImageRep (A := A) hVU)).X (-(m + 2 : ℤ))) :=
    normImageTermTopology hlc hVU (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace
      ((tateComplex (layerNormImageRep (A := A) hVU)).X (-(m + 1 : ℤ))) :=
    normImageTermTopology hlc hVU (-(m + 1 : ℤ))
  let tDom : TopologicalSpace
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) :=
    normImageTermTopology hlc hVU (-(m + 2 : ℤ))
  let tCod :
      TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) :=
    normImageTermTopology hlc hVU (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d (layerNormImageRep (A := A) hVU) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU))) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU))) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : normImageTermTopology hlc hVU (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : normImageTermTopology hlc hVU (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (normImageTermTopology hlc hVU (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU)) =>
          x g) := by
    intro g
    have he : @Continuous _ _ (normImageTermTopology hlc hVU (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  simp only [Function.comp_apply]
  have hcoord :
      (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU)) =>
        (eC ((groupHomology.inhomogeneousChains.d (layerNormImageRep (A := A) hVU) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d (layerNormImageRep (A := A) hVU) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d (layerNormImageRep (A := A) hVU) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d (layerNormImageRep (A := A) hVU) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (normImageCoeffTopology_continuous_rho hlc hVU (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr
        (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) => ?_)
      simp only [Function.comp_apply]
      exact (normImage_neg_one_pow_smul_eq_zsmul hVU _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam norm-image Tate differential** `d (-1) 0`,
the Tate norm, mirroring `wholeLayerTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the Tate norm is a finite sum of continuous `ρ g`; the length
--   is the carrier/topology identification at the norm seam (`d (-1) 0`) on both sides.
-- * General lemma to extract, or a construction to fix?  The same cross-module generic lemma as
--   `normImageTermTopology_continuous_chain_d` (task `port-classformations-l13-2-1`); locally
--   nothing beyond `normImageCoeffTopology_continuous_rho`, already extracted.
-- * Strategy suboptimal or circular?  Neither; mirrors `flexTermTopology_continuous_tateNorm`.
theorem normImageTermTopology_continuous_tateNorm :
    @Continuous _ _ (normImageTermTopology hlc hVU (-1)) (normImageTermTopology hlc hVU 0)
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d (-1) 0).hom := by
  let : TopologicalSpace ((↥(layerNormImageRep (A := A) hVU))) := normImageCoeffTopology hlc hVU
  let : IsTopologicalAddGroup ((↥(layerNormImageRep (A := A) hVU))) :=
    normImageCoeffTopology_isTopologicalAddGroup hlc hVU
  have hnorm : @Continuous _ _ (normImageCoeffTopology hlc hVU) (normImageCoeffTopology hlc hVU)
      ⇑((layerNormImageRep (A := A) hVU).ρ.norm) := by
    have hval : ⇑((layerNormImageRep (A := A) hVU).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup, (layerNormImageRep (A := A) hVU).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, (layerNormImageRep (A := A) hVU).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => normImageCoeffTopology_continuous_rho hlc hVU h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) :=
    normImageTermTopology hlc hVU (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((layerNormImageRep (A := A) hVU).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU))) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)))) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ (↥(layerNormImageRep (A := A) hVU)),
      ⇑((layerNormImageRep (A := A) hVU).tateNorm.hom) f =
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (layerNormImageRep (A := A) hVU).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)) =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
          (layerNormImageRep (A := A) hVU).ρ.norm (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → (↥(layerNormImageRep (A := A) hVU)) =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (layerNormImageRep (A := A) hVU).ρ.norm (F' default)) (⇑e f)
    = ⇑((layerNormImageRep (A := A) hVU).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every norm-image Tate-complex differential.** For all
`i j : ℤ`, the differential `(tateComplex (layerNormImageRep hVU)).d i j` is
continuous for the `normImageTermTopology` term topologies. Dispatches on the
successor relation to `normImageTermTopology_continuous_cochain_d`,
`normImageTermTopology_continuous_chain_d`, and
`normImageTermTopology_continuous_tateNorm`; off-relation differentials vanish.
Mirror of `wholeLayerTermTopology_continuous_d`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (normImageTermTopology hlc hVU i) (normImageTermTopology hlc hVU j)
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact normImageTermTopology_continuous_cochain_d hlc hVU n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact normImageTermTopology_continuous_tateNorm hlc hVU
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact normImageTermTopology_continuous_chain_d hlc hVU m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (normImageTermTopology hlc hVU i)
      (normImageTermTopology hlc hVU j) 0

end DifferentialContinuity

section HomologyModel

variable {A : Rep k G} (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short complex of the norm-image Tate complex at degree `i`**
(`cf:universal-norms-lc`, `cf:flexibility`). The degree-`i` short complex
`(tateComplex (layerNormImageRep hVU)).sc i`, whose homology *is* (defeq) the
norm-image Tate group `(tateCohomologyFunctor i).obj (layerNormImageRep hVU)`.
Mirror of `wholeLayerSc` with the norm-image coefficient. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable abbrev normImageSc {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    ShortComplex (ModuleCat k) :=
  (tateComplex (layerNormImageRep (A := A) hVU)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the norm-image Tate group, a submodule of
the degree-`i` term. Mirror of `wholeLayerCycles`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev normImageCycles {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    Submodule k ((normImageSc (A := A) hVU i).X₂) :=
  LinearMap.ker (normImageSc (A := A) hVU i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the norm-image Tate group
(`cf:universal-norms-lc`): the Mathlib explicit homology model
`ker sc.g ⧸ range sc.moduleCatToCycles` (`ShortComplex.moduleCatHomologyIso`).
Mirror of `wholeLayerQuot`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable abbrev normImageQuot {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    Type u :=
  ↑(normImageSc (A := A) hVU i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract norm-image Tate group to the concrete model**
(`cf:universal-norms-lc`). The norm-image Tate group
`(tateCohomologyFunctor i).obj (layerNormImageRep hVU)` is (defeq) the homology
`sc.homology`, identified linearly with the concrete quotient `Zⁱ/Bⁱ` via
`ShortComplex.moduleCatHomologyIso`. Mirror of `wholeLayerHomologyEquiv`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def normImageHomologyEquiv {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    (tateCohomologyFunctor i).obj (layerNormImageRep (A := A) hVU) ≃+
      normImageQuot (A := A) hVU i :=
  (ShortComplex.moduleCatHomologyIso (normImageSc (A := A) hVU i)).toLinearEquiv.toAddEquiv

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term. For
`normImageTermTopology`, `Zⁱ = ker (sc.g)` is the preimage of `{0}` under the
continuous additive map `sc.g = (tateComplex M).d i (i+1)`
(`normImageTermTopology_continuous_d`) into the Hausdorff term `X₃`
(`normImageTermTopology_t2Space`), hence closed. Mirror of
`wholeLayerTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles Zⁱ closed)
theorem normImageTermTopology_isClosed_cycles [TotallyDisconnectedSpace G] :
    @IsClosed _ (normImageTermTopology hlc hVU i)
      (normImageCycles (A := A) hVU i : Set ((normImageSc (A := A) hVU i).X₂)) := by
  let tX₂ : TopologicalSpace ((normImageSc (A := A) hVU i).X₂) :=
    normImageTermTopology hlc hVU i
  let tX₃ : TopologicalSpace ((normImageSc (A := A) hVU i).X₃) :=
    normImageTermTopology hlc hVU ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := normImageTermTopology_t2Space hlc hVU _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(normImageSc (A := A) hVU i).g.hom :=
    normImageTermTopology_continuous_d hlc hVU i ((ComplexShape.up ℤ).next i)
  have hset : (normImageCycles (A := A) hVU i : Set ((normImageSc (A := A) hVU i).X₂)) =
      ⇑(normImageSc (A := A) hVU i).g.hom ⁻¹' {0} := by
    ext x
    simp only [normImageCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (normImageSc (A := A) hVU i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = normImageCycles`, induced from
`normImageTermTopology` on the degree-`i` term. Mirror of
`wholeLayerCyclesTopology`. -/
-- blueprint.tex cf:universal-norms-lc (subspace topology on Zⁱ)
@[reducible] noncomputable def normImageCyclesTopology :
    TopologicalSpace ↥(normImageCycles (A := A) hVU i) :=
  TopologicalSpace.induced Subtype.val (normImageTermTopology hlc hVU i)

/-- **`Zⁱ` is compact** for `normImageCyclesTopology`: a closed subset
(`normImageTermTopology_isClosed_cycles`) of the compact term `X₂`
(`normImageTermTopology_compactSpace`). Mirror of
`wholeLayerCyclesTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles Zⁱ compact)
theorem normImageCyclesTopology_compactSpace [TotallyDisconnectedSpace G] :
    @CompactSpace _ (normImageCyclesTopology hlc hVU i) := by
  let tX₂ : TopologicalSpace ((normImageSc (A := A) hVU i).X₂) :=
    normImageTermTopology hlc hVU i
  have : @CompactSpace _ tX₂ := normImageTermTopology_compactSpace hlc hVU i
  have hcl' : @IsClosed _ tX₂ (normImageCycles (A := A) hVU i : Set _) :=
    normImageTermTopology_isClosed_cycles hlc hVU i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `normImageCyclesTopology`: a subspace of the
Hausdorff term `X₂` (`normImageTermTopology_t2Space`). Mirror of
`wholeLayerCyclesTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles Zⁱ Hausdorff)
theorem normImageCyclesTopology_t2Space :
    @T2Space _ (normImageCyclesTopology hlc hVU i) := by
  let tX₂ : TopologicalSpace ((normImageSc (A := A) hVU i).X₂) :=
    normImageTermTopology hlc hVU i
  have : @T2Space _ tX₂ := normImageTermTopology_t2Space hlc hVU i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `normImageCyclesTopology`: a
submodule of the topological additive group term `X₂`
(`normImageTermTopology_isTopologicalAddGroup`, `Submodule.isTopologicalAddGroup`).
Mirror of `wholeLayerCyclesTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles Zⁱ topological add group)
theorem normImageCyclesTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (normImageCyclesTopology hlc hVU i) _ := by
  let tX₂ : TopologicalSpace ((normImageSc (A := A) hVU i).X₂) :=
    normImageTermTopology hlc hVU i
  have : @IsTopologicalAddGroup _ tX₂ _ := normImageTermTopology_isTopologicalAddGroup hlc hVU i
  exact Submodule.isTopologicalAddGroup (normImageCycles (A := A) hVU i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**. The
`Bⁱ`-generator `sc.moduleCatToCycles` from the degree-`(i-1)` term `X₁` into the
cocycles `Zⁱ` is continuous; the composite with `Subtype.val` is (defeq)
`sc.f.hom = d (prev i) i`, continuous by `normImageTermTopology_continuous_d`.
Mirror of `wholeLayerTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:universal-norms-lc (moduleCatToCycles continuous)
theorem normImageTermTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (normImageTermTopology hlc hVU ((ComplexShape.up ℤ).prev i))
      (normImageCyclesTopology hlc hVU i)
      ⇑(normImageSc (A := A) hVU i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((normImageSc (A := A) hVU i).X₁) :=
    normImageTermTopology hlc hVU ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((normImageSc (A := A) hVU i).X₂) :=
    normImageTermTopology hlc hVU i
  refine continuous_induced_rng.mpr ?_
  exact normImageTermTopology_continuous_d hlc hVU ((ComplexShape.up ℤ).prev i) i

-- blueprint.tex cf:universal-norms-lc
/-- **The coboundaries `Bⁱ`.** `Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ`, the
submodule of `Zⁱ` generated by the boundary corestriction. Mirror of
`wholeLayerBoundaries`. -/
noncomputable abbrev normImageBoundaries {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (normImageSc (A := A) hVU i).g.hom).module (RingHom.id k) _
    (normImageSc (A := A) hVU i).moduleCatToCycles

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**.
`Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`normImageTermTopology_continuous_moduleCatToCycles`) of the compact
degree-`(i-1)` term `X₁` (`normImageTermTopology_compactSpace`), hence compact
(`isCompact_range`); a compact subset of the Hausdorff cocycles
(`normImageCyclesTopology_t2Space`) is closed. Mirror of
`wholeLayerTermTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:universal-norms-lc (coboundaries Bⁱ closed in Zⁱ)
theorem normImageTermTopology_isClosed_boundaries [TotallyDisconnectedSpace G] :
    @IsClosed _ (normImageCyclesTopology hlc hVU i)
      (SetLike.coe (normImageBoundaries (A := A) hVU i)) := by
  let tCyc : TopologicalSpace ↥(normImageCycles (A := A) hVU i) :=
    normImageCyclesTopology hlc hVU i
  let tX₁ : TopologicalSpace ((normImageSc (A := A) hVU i).X₁) :=
    normImageTermTopology hlc hVU ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    normImageTermTopology_compactSpace hlc hVU ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := normImageCyclesTopology_t2Space hlc hVU i
  have hcont := normImageTermTopology_continuous_moduleCatToCycles hlc hVU i
  have hset : SetLike.coe (normImageBoundaries (A := A) hVU i)
      = Set.range ⇑(normImageSc (A := A) hVU i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (normImageSc (A := A) hVU i).g.hom).module (RingHom.id k) _
      (normImageSc (A := A) hVU i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:universal-norms-lc (quotient topology on Zⁱ/Bⁱ)
/-- **Quotient topology on the concrete norm-image `Zⁱ/Bⁱ`**. `normImageQuot`
is defeq to the `Submodule` quotient `↥(normImageCycles hVU i) ⧸ Bⁱ`; we give it
the quotient topology of `normImageCyclesTopology`. Mirror of
`wholeLayerQuotTopology`. -/
@[reducible] noncomputable def normImageQuotTopology :
    TopologicalSpace (normImageQuot (A := A) hVU i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(normImageCycles (A := A) hVU i) _ _
    (LinearMap.ker (normImageSc (A := A) hVU i).g.hom).module
    (normImageCyclesTopology hlc hVU i) (normImageBoundaries (A := A) hVU i)

/-- **The norm-image `Zⁱ/Bⁱ` is compact** for `normImageQuotTopology`: the
quotient of the compact cocycles `Zⁱ` (`normImageCyclesTopology_compactSpace`)
by `Bⁱ`. Mirror of `wholeLayerQuotTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (layer Zⁱ/Bⁱ compact)
theorem normImageQuotTopology_compactSpace [TotallyDisconnectedSpace G] :
    @CompactSpace _ (normImageQuotTopology hlc hVU i) := by
  let tCyc : TopologicalSpace ↥(normImageCycles (A := A) hVU i) :=
    normImageCyclesTopology hlc hVU i
  have : @CompactSpace _ tCyc := normImageCyclesTopology_compactSpace hlc hVU i
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The norm-image `Zⁱ/Bⁱ` is a topological additive group** for
`normImageQuotTopology`: the quotient of the topological additive group `Zⁱ`
(`normImageCyclesTopology_isTopologicalAddGroup`) by the submodule `Bⁱ`. Mirror
of `wholeLayerQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (layer Zⁱ/Bⁱ topological add group)
theorem normImageQuotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (normImageQuot (A := A) hVU i) (normImageQuotTopology hlc hVU i) _ := by
  let tCyc : TopologicalSpace ↥(normImageCycles (A := A) hVU i) :=
    normImageCyclesTopology hlc hVU i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    normImageCyclesTopology_isTopologicalAddGroup hlc hVU i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(normImageCycles (A := A) hVU i) _ _
      (LinearMap.ker (normImageSc (A := A) hVU i).g.hom).module tCyc
      (normImageBoundaries (A := A) hVU i) _

/-- **The norm-image `Zⁱ/Bⁱ` is Hausdorff** for `normImageQuotTopology`: the
quotient of the Hausdorff topological additive group `Zⁱ` by the **closed**
submodule `Bⁱ` (`normImageTermTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`. Mirror of
`wholeLayerQuotTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (layer Zⁱ/Bⁱ Hausdorff)
theorem normImageQuotTopology_t2Space [TotallyDisconnectedSpace G] :
    @T2Space (normImageQuot (A := A) hVU i) (normImageQuotTopology hlc hVU i) := by
  let tCyc : TopologicalSpace ↥(normImageCycles (A := A) hVU i) :=
    normImageCyclesTopology hlc hVU i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    normImageCyclesTopology_isTopologicalAddGroup hlc hVU i
  have hcl' : IsClosed (SetLike.coe (normImageBoundaries (A := A) hVU i)) :=
    normImageTermTopology_isClosed_boundaries hlc hVU i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(normImageCycles (A := A) hVU i) _ _
      (LinearMap.ker (normImageSc (A := A) hVU i).g.hom).module tCyc
      (normImageBoundaries (A := A) hVU i) _ hcl'
  exact @T25Space.t2Space (normImageQuot (A := A) hVU i) (normImageQuotTopology hlc hVU i)
    (@T3Space.t25Space (normImageQuot (A := A) hVU i) (normImageQuotTopology hlc hVU i) h3)

/-- **Topology on the abstract norm-image Tate layer**
`(tateCohomologyFunctor i).obj (layerNormImageRep hVU)`. Transported from the
concrete compact-Hausdorff topological-group model `Zⁱ/Bⁱ`
(`normImageQuotTopology`) across `normImageHomologyEquiv`, as the induced
topology. Mirror of `wholeLayerLayerTopology`. -/
-- blueprint.tex cf:universal-norms-lc (abstract norm-image layer topology)
@[reducible] noncomputable def normImageLayerTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj
      (layerNormImageRep (A := A) hVU)) :=
  TopologicalSpace.induced ⇑(normImageHomologyEquiv (A := A) hVU i)
    (normImageQuotTopology hlc hVU i)

/-- **The abstract norm-image Tate layer is compact** for `normImageLayerTopology`.
Transported across `normImageHomologyEquiv` (inducing by `rfl`) from the compact
concrete model. Mirror of `wholeLayerLayerTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (abstract norm-image layer compact)
theorem normImageLayerTopology_compactSpace [TotallyDisconnectedSpace G] :
    @CompactSpace _ (normImageLayerTopology hlc hVU i) := by
  let tQ : TopologicalSpace (normImageQuot (A := A) hVU i) := normImageQuotTopology hlc hVU i
  have : @CompactSpace _ tQ := normImageQuotTopology_compactSpace hlc hVU i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (layerNormImageRep (A := A) hVU)) := normImageLayerTopology hlc hVU i
  exact (Equiv.toHomeomorphOfIsInducing
    (normImageHomologyEquiv (A := A) hVU i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract norm-image Tate layer is Hausdorff** for
`normImageLayerTopology`. Transported across `normImageHomologyEquiv` (inducing
by `rfl`) from the Hausdorff concrete model. Mirror of
`wholeLayerLayerTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (abstract norm-image layer Hausdorff)
theorem normImageLayerTopology_t2Space [TotallyDisconnectedSpace G] :
    @T2Space _ (normImageLayerTopology hlc hVU i) := by
  let tQ : TopologicalSpace (normImageQuot (A := A) hVU i) := normImageQuotTopology hlc hVU i
  have : @T2Space _ tQ := normImageQuotTopology_t2Space hlc hVU i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (layerNormImageRep (A := A) hVU)) := normImageLayerTopology hlc hVU i
  exact (Equiv.toHomeomorphOfIsInducing
    (normImageHomologyEquiv (A := A) hVU i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract norm-image Tate layer is a topological additive group** for
`normImageLayerTopology`. Transported across `normImageHomologyEquiv` (inducing
by `rfl`) from the topological additive group concrete model. Mirror of
`wholeLayerLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (abstract norm-image layer topological add group)
theorem normImageLayerTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (normImageLayerTopology hlc hVU i) _ := by
  let tQ : TopologicalSpace (normImageQuot (A := A) hVU i) := normImageQuotTopology hlc hVU i
  have : @IsTopologicalAddGroup _ tQ _ := normImageQuotTopology_isTopologicalAddGroup hlc hVU i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (layerNormImageRep (A := A) hVU)) := normImageLayerTopology hlc hVU i
  exact Topology.IsInducing.isTopologicalAddGroup (normImageHomologyEquiv (A := A) hVU i) ⟨rfl⟩

end HomologyModel

section HomologyCarrier

variable {A : Rep k G} (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) [Finite (G ⧸ U.toSubgroup)]
  (n : ℕ) [NeZero n]

/-- **The presentation `AddEquiv`** from the norm-image Tate layer at
`i = -(n+1)` to the group-homology carrier `Hₙ(G/U, N_{U/V}A^V)`, extracted from
`tateNegIsoHomology` on the norm-image coefficient. (Unlike the whole-layer case,
`tateNegLayerPresentation` is hard-wired to `Rep.quotientToInvariants A U`, so we use
`tateNegIsoHomology (layerNormImageRep hVU)` directly.) -/
-- blueprint.tex cf:universal-norms-lc (general-degree presentation identification)
noncomputable def normImageHomologyCarrierEquiv :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) hVU) ≃+
      groupHomology (layerNormImageRep (A := A) hVU) n :=
  (tateNegIsoHomology (layerNormImageRep (A := A) hVU) (-((n : ℤ) + 1)) n
    rfl).toLinearEquiv.toAddEquiv

/-- **Compact-Hausdorff topological-group topology on the norm-image homology
carrier** `Hₙ(G/U, N_{U/V}A^V)`. Transport of the abstract norm-image Tate-layer
topology `normImageLayerTopology` at `i = -(n+1)` along the presentation
`AddEquiv` `normImageHomologyCarrierEquiv` (induced along its inverse). With this
topology `normImageHomologyCarrierEquiv.symm` is inducing by `rfl`. Mirror of
`homologyCarrierTopology`. -/
-- blueprint.tex cf:universal-norms-lc (homology carrier topology via presentation transport)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[reducible] noncomputable def normImageHomologyCarrierTopology :
    TopologicalSpace (groupHomology (layerNormImageRep (A := A) hVU) n) :=
  TopologicalSpace.induced ⇑(normImageHomologyCarrierEquiv (A := A) hVU n).symm
    (normImageLayerTopology hlc hVU (-((n : ℤ) + 1)))

/-- **The norm-image homology carrier is compact** for
`normImageHomologyCarrierTopology`. Transported across the homeomorphism
`normImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the compact
norm-image Tate layer (`normImageLayerTopology_compactSpace`). Mirror of
`homologyCarrierTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (homology carrier compact)
theorem normImageHomologyCarrierTopology_compactSpace [TotallyDisconnectedSpace G] :
    @CompactSpace _ (normImageHomologyCarrierTopology hlc hVU n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) hVU)) :=
    normImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  have : @CompactSpace _ tL := normImageLayerTopology_compactSpace hlc hVU (-((n : ℤ) + 1))
  let : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    normImageHomologyCarrierTopology hlc hVU n
  exact (Equiv.toHomeomorphOfIsInducing
    (normImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The norm-image homology carrier is Hausdorff** for
`normImageHomologyCarrierTopology`. Transported across
`normImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the Hausdorff
norm-image Tate layer (`normImageLayerTopology_t2Space`). Mirror of
`homologyCarrierTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (homology carrier Hausdorff)
theorem normImageHomologyCarrierTopology_t2Space [TotallyDisconnectedSpace G] :
    @T2Space _ (normImageHomologyCarrierTopology hlc hVU n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) hVU)) :=
    normImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  have : @T2Space _ tL := normImageLayerTopology_t2Space hlc hVU (-((n : ℤ) + 1))
  let : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    normImageHomologyCarrierTopology hlc hVU n
  exact (Equiv.toHomeomorphOfIsInducing
    (normImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).symm.t2Space

/-- **The norm-image homology carrier is a topological additive group** for
`normImageHomologyCarrierTopology`. Transported across
`normImageHomologyCarrierEquiv.symm` (inducing by `rfl`) from the topological
additive group norm-image Tate layer
(`normImageLayerTopology_isTopologicalAddGroup`). Mirror of
`homologyCarrierTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (homology carrier topological add group)
theorem normImageHomologyCarrierTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (normImageHomologyCarrierTopology hlc hVU n) _ := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) hVU)) :=
    normImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    normImageLayerTopology_isTopologicalAddGroup hlc hVU (-((n : ℤ) + 1))
  let : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    normImageHomologyCarrierTopology hlc hVU n
  exact Topology.IsInducing.isTopologicalAddGroup
    (normImageHomologyCarrierEquiv (A := A) hVU n).symm ⟨rfl⟩

end HomologyCarrier

end CFT.ClassFormations
