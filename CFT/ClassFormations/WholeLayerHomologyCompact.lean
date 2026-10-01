/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FlexibilityLayerCompact
import CFT.ClassFormations.GeneralDegreePresentation
import CFT.ClassFormations.WholeLayerCompact
import CFT.ClassFormations.DeflationChainsTerm
import CFT.ClassFormations.TateTransitionContinuity

/-!
# Whole-layer compact topology on the Tate layers `Θⁱ(G/U, A^U)`

This module builds the coefficient-level and cochain-term-level compact Hausdorff
topological-group structure on the *whole* level-compact layer
`A^U = Rep.quotientToInvariants A U.toSubgroup` of a level-compact representation
`A : Rep k G` with `[IsLevelCompact A]`.

It is the whole-layer analogue of the `CoefficientTopology` and `TermTopology`
sections of `CFT/ClassFormations/FlexibilityLayerCompact.lean`
(`flexCoeffTopology*`, `flexTermTopology*`), with the flexibility coefficient
`A(U) = F.residualRep U` replaced everywhere by the whole compact layer
`A^U = Rep.quotientToInvariants A U.toSubgroup`.

## Faithfulness note (no closedness premise)

Because the coefficient here is the *whole* compact layer `A^U`, rather than a
closed submodule `A(U) ⊆ A^U`, the closedness premises `hcl` threaded through the
flexibility versions are **not** needed: compactness of the coefficient follows
directly from `hlc.compactSpace`, Hausdorffness from `hlc.t2Space`, and the
topological-group structure from `hlc.topologicalAddGroup`. No hypothesis on `A`
is strengthened.

## Main definitions

* `wholeLayerCoeffTopology hlc U` — the level-compact topology
  `hlc.topology U.toOpenSubgroup` on the whole layer
  `A^U = Rep.quotientToInvariants A U.toSubgroup`.
* `wholeLayerTermTopology hlc U j` — the product/`Finsupp` topology on the
  degree-`j` term of `tateComplex (Rep.quotientToInvariants A U.toSubgroup)`.

with the accompanying `CompactSpace` / `T2Space` / `IsTopologicalAddGroup` facts.
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations

universe u

/-- `Fintype` from `Finite`, local to this module: the presentation isos, finite sums and norm
maps need an enumeration of the finite (quotient) groups the statements carry as `[Finite _]`. -/
private noncomputable local instance instFintypeOfFiniteWholeLayerHomologyCompact (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- Local copy of the (private) `homComplex_f_mem_ker` helper of
-- `FlexibilityLayerCompact.lean`: a chain map's degree-`i` component carries
-- `d`-cocycles to `d`-cocycles.
private lemma homComplex_f_mem_ker' {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat k) c} (η : C ⟶ D) (i j : ι)
    {x : C.X i} (hx : (C.d i j).hom x = 0) :
    (D.d i j).hom ((η.f i).hom x) = 0 := by
  have happ := congrArg (fun f => f.hom x) (η.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ, hx, map_zero]

-- BUMP: A.1 — `moduleCatHomologyIso`/`eqToHom` seams in the homology-model rewrites need the
-- pre-v4.35 defeq check on implicit-argument types; Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
-- Local copy of the (private) `moduleCatHomologyIso_hom_homologyMap_mkQ` helper
-- of `RestrictedDeflationNeg.lean` / `WholeLayerCompact.lean`: transporting a
-- cocycle class `mk z` through `moduleCatHomologyIso.inv`, applying
-- `homologyMap γ`, and re-identifying with the target model via
-- `moduleCatHomologyIso.hom` yields the class of the term map `γ.τ₂` on cocycles.
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ''
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

-- Local copy of the (private) `chainsMap_f_mem_ker_sc_g` helper of
-- `FlexibilityLayerCompact.lean`: a chain map's degree-`n` component carries
-- `.sc n`-cocycles to `.sc n`-cocycles.
private lemma chainsMap_f_mem_ker_sc_g' {ι : Type*} {c : ComplexShape ι}
    {X Y : HomologicalComplex (ModuleCat.{u} k) c}
    (φ : X ⟶ Y) (n : ι) (z : X.X n)
    (hz : ((X.sc n).g).hom z = 0) :
    ((Y.sc n).g).hom ((φ.f n).hom z) = 0 := by
  have hzd : (X.d n (c.next n)).hom z = 0 := by
    have := hz; simp only [HomologicalComplex.shortComplexFunctor_obj_g] at this; exact this
  have hcomm := φ.comm n (c.next n)
  have h2 := congrArg (fun m : X.X n ⟶ Y.X (c.next n) => m.hom z) hcomm
  simp only [ModuleCat.comp_apply] at h2
  have hgoal : (Y.d n (c.next n)).hom ((φ.f n).hom z) = 0 := by
    rw [h2, hzd, map_zero]
  simp only [HomologicalComplex.shortComplexFunctor_obj_g]
  exact hgoal

/-- **Seam (norm-boundary) cocycle compatibility of the plain deflation chains
term at chain degree `0`** (`cf:flexibility`, whole layer).  Plain-coefficient
analogue of `restrictedDeflationChainsTerm_zero_tateNorm_ker`: the degree-`0`
deflation chains map `deflationChainsTerm A' U' 0` carries the Tate seam cocycles
`ker (Rep.tateNorm A')` into `ker (Rep.tateNorm (Rep.quotientToInvariants A' U'))`.  Via
`tateNorm_eq'` the seam differential factors as `chainsIso₀ ≫ norm ≫ cochainsIso₀.inv`,
so (the injective `cochainsIso₀.inv` stripped) the statement reduces to the
`Representation.norm` kernels; `chainsMap_f_0_comp_chainsIso₀` identifies
`chainsIso₀ ∘ deflationChainsTerm 0` with the coefficient norm `normToInvariants`,
and the norm transitivity `normToInvariants_mem_normKer` closes it. -/
-- blueprint.tex profinite-cohom:deflation (iii) (plain deg-0 chains term seam norm-compat)
lemma deflationChainsTerm_zero_tateNorm_ker {G' : Type u} [Group G'] [Finite G']
    (A' : Rep k G') (U' : Subgroup G') [U'.Normal] [Finite U']
    (z : (groupHomology.inhomogeneousChains A').X 0)
    (hz : (Rep.tateNorm A').hom z = 0) :
    (Rep.tateNorm (Rep.quotientToInvariants A' U')).hom
      ((deflationChainsTerm A' U' 0).hom z) = 0 := by
  -- Strip the injective `cochainsIso₀.inv` on the source, extracting the `norm`-kernel.
  have hnormV : A'.ρ.norm ((groupHomology.chainsIso₀ A').hom.hom z) = 0 := by
    have h2 := hz
    rw [CFT.Foundations.tateNorm_eq'] at h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
    have hinj := (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₀ A').inv).1
        inferInstance
    exact hinj (h2.trans (map_zero _).symm)
  -- Reduce the target to the `norm`-kernel via the same factorisation.
  rw [CFT.Foundations.tateNorm_eq']
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  have hstep : (Rep.quotientToInvariants A' U').ρ.norm
      ((groupHomology.chainsIso₀ (Rep.quotientToInvariants A' U')).hom.hom
        ((deflationChainsTerm A' U' 0).hom z)) = 0 := by
    have hnat : (groupHomology.chainsIso₀ (Rep.quotientToInvariants A' U')).hom.hom
          ((deflationChainsTerm A' U' 0).hom z)
        = normToInvariants A' U' ((groupHomology.chainsIso₀ A').hom.hom z) := by
      unfold deflationChainsTerm
      rw [groupHomology.chainsMap_f_0_comp_chainsIso₀_apply]
      apply Subtype.ext
      rw [normToInvariants_coe]
      exact deflCoeff_hom_apply A' U' _
    rw [hnat]
    have hmem := normToInvariants_mem_normKer A' U'
      ⟨(groupHomology.chainsIso₀ A').hom.hom z, LinearMap.mem_ker.2 hnormV⟩
    rwa [CFT.ProfiniteCohomology.normKer, LinearMap.mem_ker] at hmem
  rw [hstep, map_zero]

section CoefficientTopology

variable {A : Rep k G}

/-- **Level-compact topology on the whole layer** `A^U = Rep.quotientToInvariants A U.toSubgroup`
(whole-layer analogue of `flexCoeffTopology`). It is simply the level-compact
topology `hlc.topology U.toOpenSubgroup`. -/
-- blueprint.tex cf:level-compact (whole-layer compact coefficient topology)
@[reducible] noncomputable def wholeLayerCoeffTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
  hlc.topology U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is compact** for `wholeLayerCoeffTopology` (directly `hlc.compactSpace`). -/
-- blueprint.tex cf:level-compact (whole layer compact)
theorem wholeLayerCoeffTopology_compactSpace
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @CompactSpace _ (wholeLayerCoeffTopology hlc U) :=
  hlc.compactSpace U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is Hausdorff** for `wholeLayerCoeffTopology` (directly `hlc.t2Space`). -/
-- blueprint.tex cf:level-compact (whole layer Hausdorff)
theorem wholeLayerCoeffTopology_t2Space
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @T2Space _ (wholeLayerCoeffTopology hlc U) :=
  hlc.t2Space U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is a topological additive group** for `wholeLayerCoeffTopology`
(directly `hlc.topologicalAddGroup`). -/
-- blueprint.tex cf:level-compact (whole layer topological add group)
theorem wholeLayerCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (wholeLayerCoeffTopology hlc U) _ :=
  hlc.topologicalAddGroup U.toOpenSubgroup

end CoefficientTopology

section TermTopology

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

private abbrev wholeLayerCoeffMod := ↥(Rep.quotientToInvariants A U.toSubgroup)

/-- **Product topology on the terms of `tateComplex (Rep.quotientToInvariants A U.toSubgroup)`**
(whole-layer analogue of `flexTermTopology`). Every term is a finite index set of
copies of the compact coefficient module `A^U` (topology `wholeLayerCoeffTopology`):
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `((Fin m → G ⧸ U) → M)`, a genuine `Pi`, with the product topology;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `((Fin m → G ⧸ U) →₀ M)`, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology. -/
-- blueprint.tex cf:level-compact (product topology on whole-layer Tate terms)
@[reducible] noncomputable def wholeLayerTermTopology :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => wholeLayerCoeffMod U) (fun _ => wholeLayerCoeffTopology hlc U)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeLayerCoeffMod U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → wholeLayerCoeffMod U))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => wholeLayerCoeffMod U) (fun _ => wholeLayerCoeffTopology hlc U))

/-- Each whole-layer Tate term is compact for `wholeLayerTermTopology`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate terms compact)
theorem wholeLayerTermTopology_compactSpace (j : ℤ) :
    @CompactSpace _ (wholeLayerTermTopology hlc U j) := by
  let : TopologicalSpace (wholeLayerCoeffMod U) := wholeLayerCoeffTopology hlc U
  let : CompactSpace (wholeLayerCoeffMod U) := wholeLayerCoeffTopology_compactSpace hlc U
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeLayerCoeffMod U) :=
        wholeLayerTermTopology hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each whole-layer Tate term is Hausdorff for `wholeLayerTermTopology`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate terms Hausdorff)
theorem wholeLayerTermTopology_t2Space (j : ℤ) :
    @T2Space _ (wholeLayerTermTopology hlc U j) := by
  let : TopologicalSpace (wholeLayerCoeffMod U) := wholeLayerCoeffTopology hlc U
  let : T2Space (wholeLayerCoeffMod U) := wholeLayerCoeffTopology_t2Space hlc U
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeLayerCoeffMod U) :=
        wholeLayerTermTopology hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each whole-layer Tate term is a topological additive group for
`wholeLayerTermTopology`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate terms topological add group)
theorem wholeLayerTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (wholeLayerTermTopology hlc U j) _ := by
  let : TopologicalSpace (wholeLayerCoeffMod U) := wholeLayerCoeffTopology hlc U
  let : IsTopologicalAddGroup (wholeLayerCoeffMod U) :=
    wholeLayerCoeffTopology_isTopologicalAddGroup hlc U
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
          (Int.negSucc m)) :=
        wholeLayerTermTopology hlc U (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeLayerCoeffMod U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → wholeLayerCoeffMod U)) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **Continuity of the whole-layer `G/U`-action on the coefficient module** `A^U`
(whole-layer analogue of `flexCoeffTopology_continuous_rho`). For each
`h : G ⧸ U`, the action `(Rep.quotientToInvariants A U.toSubgroup).ρ h` is continuous for
`wholeLayerCoeffTopology`.

Unlike the flexibility version, the coefficient here *is* the whole compact layer
`A^U`, so the action is directly the ambient `layerAction`; no subspace
restriction is needed, and continuity is exactly `continuous_layerAction`
(`wholeLayerCoeffTopology hlc U` is defeq `flexFactorTopology hlc U`). -/
-- blueprint.tex cf:level-compact (whole-layer residual action continuous)
theorem wholeLayerCoeffTopology_continuous_rho (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (wholeLayerCoeffTopology hlc U) (wholeLayerCoeffTopology hlc U)
      ⇑((Rep.quotientToInvariants A U.toSubgroup).ρ h) :=
  continuous_layerAction hlc U h

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`. -/
private theorem wholeLayer_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(Rep.quotientToInvariants A U.toSubgroup)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree whole-layer Tate differential**
(cochain coboundary), mirroring `flexTermTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate differentials continuous)
theorem wholeLayerTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (wholeLayerTermTopology hlc U (n : ℤ))
      (wholeLayerTermTopology hlc U ((n : ℤ) + 1))
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
      wholeLayerCoeffTopology hlc U
  let : IsTopologicalAddGroup ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerCoeffTopology_isTopologicalAddGroup hlc U
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup)))
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup)))
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (Rep.quotientToInvariants A U.toSubgroup) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (wholeLayerCoeffTopology_continuous_rho hlc U (g 0)).comp (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) →
      (↥(Rep.quotientToInvariants A U.toSubgroup)) =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact wholeLayer_neg_one_pow_smul_eq_zsmul U _ (a (Fin.contractNth j (· * ·) g))

/-- **Continuity of the strictly-negative-degree whole-layer Tate differential**
(chain boundary), mirroring `flexTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate differentials continuous)
-- Long proof (≈77 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: a third is the six typed topology `let`s on the coefficient
--   and on the `Finsupp`/`Pi` carriers; the rest identifies both term topologies as induced from
--   `Pi` (`hDomEq`, `hCodEq`) and shows every coordinate of `d` is a finite sum of continuous
--   evaluations (`d_single`: one action term and `m + 1` signed face terms).
-- * General lemma to extract, or a construction to fix?  The same computation is
--   `flexTermTopology_continuous_chain_d` for the residual coefficient; a common lemma over an
--   arbitrary coefficient topology with continuous action would serve both, but the two
--   modules state their topologies through different wrappers, so the gain is small. Not done.
-- * Strategy suboptimal or circular?  Neither.
theorem wholeLayerTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (wholeLayerTermTopology hlc U (-(m + 2 : ℤ)))
      (wholeLayerTermTopology hlc U (-(m + 1 : ℤ)))
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-(m + 2 : ℤ))
          (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
      wholeLayerCoeffTopology hlc U
  have : IsTopologicalAddGroup ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerCoeffTopology_isTopologicalAddGroup hlc U
  let tDomX : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (-(m + 2 : ℤ))) :=
    wholeLayerTermTopology hlc U (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (-(m + 1 : ℤ))) :=
    wholeLayerTermTopology hlc U (-(m + 1 : ℤ))
  let tDom : TopologicalSpace
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerTermTopology hlc U (-(m + 2 : ℤ))
  let tCod : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀
      (↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerTermTopology hlc U (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d
            (Rep.quotientToInvariants A U.toSubgroup) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ (↥(Rep.quotientToInvariants A U.toSubgroup))) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ (↥(Rep.quotientToInvariants A U.toSubgroup))) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : wholeLayerTermTopology hlc U (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : wholeLayerTermTopology hlc U (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (wholeLayerTermTopology hlc U (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀
            (↥(Rep.quotientToInvariants A U.toSubgroup)) => x g) := by
    intro g
    have he : @Continuous _ _ (wholeLayerTermTopology hlc U (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀
      (↥(Rep.quotientToInvariants A U.toSubgroup)) =>
        (eC ((groupHomology.inhomogeneousChains.d (Rep.quotientToInvariants A U.toSubgroup) m).hom
            x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d (Rep.quotientToInvariants A U.toSubgroup) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d (Rep.quotientToInvariants A U.toSubgroup) m).hom x)
        t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d (Rep.quotientToInvariants A U.toSubgroup) m).hom
      _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (wholeLayerCoeffTopology_continuous_rho hlc U (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr
        (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀
            (↥(Rep.quotientToInvariants A U.toSubgroup))) => ?_)
      exact (wholeLayer_neg_one_pow_smul_eq_zsmul U _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam whole-layer Tate differential** `d (-1) 0`,
the Tate norm, mirroring `flexTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:level-compact (whole-layer Tate norm continuous)
-- Long proof (≈47 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the topology `let`s on both carriers, the `Pi` model of the
--   degree-`(-1)` term (functions on the single point `Fin 0 → G/U`), and the identification of
--   the Tate norm with `ρ.norm` evaluated at that point (`hval`), a finite sum of continuous maps.
-- * General lemma to extract, or a construction to fix?  No: the norm is a single finite sum
--   and its continuity is `continuous_finsetSum`; nothing reusable is left inline.
-- * Strategy suboptimal or circular?  Neither.
theorem wholeLayerTermTopology_continuous_tateNorm :
    @Continuous _ _ (wholeLayerTermTopology hlc U (-1)) (wholeLayerTermTopology hlc U 0)
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-1) 0).hom := by
  let : TopologicalSpace ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
      wholeLayerCoeffTopology hlc U
  let : IsTopologicalAddGroup ((↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerCoeffTopology_isTopologicalAddGroup hlc U
  have hnorm : @Continuous _ _ (wholeLayerCoeffTopology hlc U) (wholeLayerCoeffTopology hlc U)
      ⇑((Rep.quotientToInvariants A U.toSubgroup).ρ.norm) := by
    have hval : ⇑((Rep.quotientToInvariants A U.toSubgroup).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup, (Rep.quotientToInvariants A U.toSubgroup).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, (Rep.quotientToInvariants A U.toSubgroup).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => wholeLayerCoeffTopology_continuous_rho hlc U h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀
      (↥(Rep.quotientToInvariants A U.toSubgroup))) :=
    wholeLayerTermTopology hlc U (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ (↥(Rep.quotientToInvariants A U.toSubgroup))) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup)))) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ (↥(Rep.quotientToInvariants A U.toSubgroup)),
      ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom) f =
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (Rep.quotientToInvariants A U.toSubgroup).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup)) =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (Rep.quotientToInvariants A U.toSubgroup).ρ.norm
            (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → (↥(Rep.quotientToInvariants A U.toSubgroup)) =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (Rep.quotientToInvariants A U.toSubgroup).ρ.norm
          (F' default)) (⇑e f)
    = ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every whole-layer Tate-complex differential.** For all
`i j : ℤ`, the differential `(tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d i j` is
continuous for the `wholeLayerTermTopology` term topologies. Dispatches on the
successor relation to `wholeLayerTermTopology_continuous_cochain_d`,
`wholeLayerTermTopology_continuous_chain_d`, and
`wholeLayerTermTopology_continuous_tateNorm`; off-relation differentials vanish. -/
-- blueprint.tex cf:level-compact (whole-layer Tate differentials continuous)
theorem wholeLayerTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (wholeLayerTermTopology hlc U i) (wholeLayerTermTopology hlc U j)
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact wholeLayerTermTopology_continuous_cochain_d hlc U n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact wholeLayerTermTopology_continuous_tateNorm hlc U
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact wholeLayerTermTopology_continuous_chain_d hlc U m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (wholeLayerTermTopology hlc U i) (wholeLayerTermTopology hlc U j) 0

end DifferentialContinuity

section HomologyModel

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

-- `wholeLayerSc`, `wholeLayerCycles`, `wholeLayerQuot`, and
-- `wholeLayerHomologyEquiv` are reused from
-- `CFT.ClassFormations.WholeLayerCompact` (identical definitions landed there);
-- see the import above. They are not redefined here to avoid a name clash.

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term. For
`wholeLayerTermTopology`, `Zⁱ = ker (sc.g)` is the preimage of `{0}` under the
continuous additive map `sc.g = (tateComplex M).d i (i+1)`
(`wholeLayerTermTopology_continuous_d`) into the Hausdorff term `X₃`
(`wholeLayerTermTopology_t2Space`), hence closed. Mirrors
`flexTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:level-compact (cocycles Zⁱ closed)
theorem wholeLayerTermTopology_isClosed_cycles :
    @IsClosed _ (wholeLayerTermTopology hlc U i)
      (wholeLayerCycles (A := A) U i : Set ((wholeLayerSc (A := A) U i).X₂)) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  let tX₃ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₃) :=
    wholeLayerTermTopology hlc U ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := wholeLayerTermTopology_t2Space hlc U _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(wholeLayerSc (A := A) U i).g.hom :=
    wholeLayerTermTopology_continuous_d hlc U i ((ComplexShape.up ℤ).next i)
  have hset : (wholeLayerCycles (A := A) U i : Set ((wholeLayerSc (A := A) U i).X₂)) =
      ⇑(wholeLayerSc (A := A) U i).g.hom ⁻¹' {0} := by
    ext x
    simp only [wholeLayerCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (wholeLayerSc (A := A) U i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = wholeLayerCycles`, induced from
`wholeLayerTermTopology` on the degree-`i` term. Mirrors `flexCyclesTopology`. -/
-- blueprint.tex cf:level-compact (subspace topology on Zⁱ)
@[reducible] noncomputable def wholeLayerCyclesTopology :
    TopologicalSpace ↥(wholeLayerCycles (A := A) U i) :=
  TopologicalSpace.induced Subtype.val (wholeLayerTermTopology hlc U i)

/-- **`Zⁱ` is compact** for `wholeLayerCyclesTopology`: a closed subset
(`wholeLayerTermTopology_isClosed_cycles`) of the compact term `X₂`
(`wholeLayerTermTopology_compactSpace`). No closedness premise needed. Mirrors
`flexTermTopology_cycles_compactSpace`. -/
-- blueprint.tex cf:level-compact (cocycles Zⁱ compact)
theorem wholeLayerCyclesTopology_compactSpace :
    @CompactSpace _ (wholeLayerCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  have : @CompactSpace _ tX₂ := wholeLayerTermTopology_compactSpace hlc U i
  have hcl' : @IsClosed _ tX₂ (wholeLayerCycles (A := A) U i : Set _) :=
    wholeLayerTermTopology_isClosed_cycles hlc U i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `wholeLayerCyclesTopology`: a subspace of the
Hausdorff term `X₂` (`wholeLayerTermTopology_t2Space`). Mirrors
`flexTermTopology_cycles_t2Space`. -/
-- blueprint.tex cf:level-compact (cocycles Zⁱ Hausdorff)
theorem wholeLayerCyclesTopology_t2Space :
    @T2Space _ (wholeLayerCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  have : @T2Space _ tX₂ := wholeLayerTermTopology_t2Space hlc U i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `wholeLayerCyclesTopology`: a
submodule of the topological additive group term `X₂`
(`wholeLayerTermTopology_isTopologicalAddGroup`, `Submodule.isTopologicalAddGroup`).
Mirrors `flexTermTopology_cycles_isTopologicalAddGroup`. -/
-- blueprint.tex cf:level-compact (cocycles Zⁱ topological add group)
theorem wholeLayerCyclesTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (wholeLayerCyclesTopology hlc U i) _ := by
  let tX₂ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  have : @IsTopologicalAddGroup _ tX₂ _ := wholeLayerTermTopology_isTopologicalAddGroup hlc U i
  exact Submodule.isTopologicalAddGroup (wholeLayerCycles (A := A) U i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**. The
`Bⁱ`-generator `sc.moduleCatToCycles` from the degree-`(i-1)` term `X₁` into the
cocycles `Zⁱ` is continuous; the composite with `Subtype.val` is (defeq)
`sc.f.hom = d (prev i) i`, continuous by `wholeLayerTermTopology_continuous_d`.
Mirrors `flexTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:level-compact (moduleCatToCycles continuous)
theorem wholeLayerTermTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (wholeLayerTermTopology hlc U ((ComplexShape.up ℤ).prev i))
      (wholeLayerCyclesTopology hlc U i)
      ⇑(wholeLayerSc (A := A) U i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₁) :=
    wholeLayerTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  refine continuous_induced_rng.mpr ?_
  exact wholeLayerTermTopology_continuous_d hlc U ((ComplexShape.up ℤ).prev i) i

-- `wholeLayerBoundaries` is reused from `CFT.ClassFormations.WholeLayerCompact`.

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**.
`Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`wholeLayerTermTopology_continuous_moduleCatToCycles`) of the compact
degree-`(i-1)` term `X₁` (`wholeLayerTermTopology_compactSpace`), hence compact
(`isCompact_range`); a compact subset of the Hausdorff cocycles
(`wholeLayerCyclesTopology_t2Space`) is closed. No closedness premise needed.
Mirrors `flexTermTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:level-compact (coboundaries Bⁱ closed in Zⁱ)
theorem wholeLayerTermTopology_isClosed_boundaries :
    @IsClosed _ (wholeLayerCyclesTopology hlc U i)
      (SetLike.coe (wholeLayerBoundaries (A := A) U i)) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  let tX₁ : TopologicalSpace ((wholeLayerSc (A := A) U i).X₁) :=
    wholeLayerTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    wholeLayerTermTopology_compactSpace hlc U ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := wholeLayerCyclesTopology_t2Space hlc U i
  have hcont := wholeLayerTermTopology_continuous_moduleCatToCycles hlc U i
  have hset : SetLike.coe (wholeLayerBoundaries (A := A) U i)
      = Set.range ⇑(wholeLayerSc (A := A) U i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (wholeLayerSc (A := A) U i).g.hom).module (RingHom.id k) _
      (wholeLayerSc (A := A) U i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:level-compact (quotient topology on Zⁱ/Bⁱ)
/-- **Quotient topology on the concrete whole-layer `Zⁱ/Bⁱ`**. `wholeLayerQuot`
is defeq to the `Submodule` quotient `↥(wholeLayerCycles (A := A) U i) ⧸ Bⁱ`; we give it
the quotient topology of `wholeLayerCyclesTopology`. Mirrors `flexQuotTopology`. -/
@[reducible] noncomputable def wholeLayerQuotTopology :
    TopologicalSpace (wholeLayerQuot (A := A) U i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(wholeLayerCycles (A := A) U i) _ _
    (LinearMap.ker (wholeLayerSc (A := A) U i).g.hom).module
    (wholeLayerCyclesTopology hlc U i) (wholeLayerBoundaries (A := A) U i)

/-- **The whole-layer `Zⁱ/Bⁱ` is compact** for `wholeLayerQuotTopology`: the
quotient of the compact cocycles `Zⁱ` (`wholeLayerCyclesTopology_compactSpace`)
by `Bⁱ`. Mirrors `flexQuotTopology_compactSpace`. -/
-- blueprint.tex cf:level-compact (layer Zⁱ/Bⁱ compact)
theorem wholeLayerQuotTopology_compactSpace :
    @CompactSpace _ (wholeLayerQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  have : @CompactSpace _ tCyc := wholeLayerCyclesTopology_compactSpace hlc U i
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The whole-layer `Zⁱ/Bⁱ` is a topological additive group** for
`wholeLayerQuotTopology`: the quotient of the topological additive group `Zⁱ`
(`wholeLayerCyclesTopology_isTopologicalAddGroup`) by the submodule `Bⁱ`. Mirrors
`flexQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:level-compact (layer Zⁱ/Bⁱ topological add group)
theorem wholeLayerQuotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (wholeLayerQuot (A := A) U i) (wholeLayerQuotTopology hlc U i) _ := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    wholeLayerCyclesTopology_isTopologicalAddGroup hlc U i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(wholeLayerCycles (A := A) U i) _ _
      (LinearMap.ker (wholeLayerSc (A := A) U i).g.hom).module tCyc
      (wholeLayerBoundaries (A := A) U i) _

/-- **The whole-layer `Zⁱ/Bⁱ` is Hausdorff** for `wholeLayerQuotTopology`: the
quotient of the Hausdorff topological additive group `Zⁱ` by the **closed**
submodule `Bⁱ` (`wholeLayerTermTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`. No closedness premise
needed. Mirrors `flexQuotTopology_t2Space`. -/
-- blueprint.tex cf:level-compact (layer Zⁱ/Bⁱ Hausdorff)
theorem wholeLayerQuotTopology_t2Space :
    @T2Space (wholeLayerQuot (A := A) U i) (wholeLayerQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    wholeLayerCyclesTopology_isTopologicalAddGroup hlc U i
  have hcl' : IsClosed (SetLike.coe (wholeLayerBoundaries (A := A) U i)) :=
    wholeLayerTermTopology_isClosed_boundaries hlc U i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(wholeLayerCycles (A := A) U i) _ _
      (LinearMap.ker (wholeLayerSc (A := A) U i).g.hom).module tCyc
      (wholeLayerBoundaries (A := A) U i) _ hcl'
  exact @T25Space.t2Space (wholeLayerQuot (A := A) U i) (wholeLayerQuotTopology hlc U i)
    (@T3Space.t25Space (wholeLayerQuot (A := A) U i) (wholeLayerQuotTopology hlc U i) h3)

/-- **Topology on the abstract whole-layer Tate layer**
`(tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)`. Transported from the
concrete compact-Hausdorff topological-group model `Zⁱ/Bⁱ`
(`wholeLayerQuotTopology`) across the additive equivalence
`wholeLayerHomologyEquiv`, as the induced topology. Mirrors `flexLayerTopology`. -/
-- blueprint.tex cf:level-compact (abstract whole-layer topology)
@[reducible] noncomputable def wholeLayerLayerTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
  TopologicalSpace.induced ⇑(wholeLayerHomologyEquiv (A := A) U i) (wholeLayerQuotTopology hlc U i)

/-- **The abstract whole-layer Tate layer is compact** for `wholeLayerLayerTopology`.
Transported across the homeomorphism `wholeLayerHomologyEquiv` (inducing by `rfl`)
from the compact concrete model. Mirrors `flexLayerTopology_compactSpace`. -/
-- blueprint.tex cf:level-compact (abstract whole-layer compact)
theorem wholeLayerLayerTopology_compactSpace :
    @CompactSpace _ (wholeLayerLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (wholeLayerQuot (A := A) U i) := wholeLayerQuotTopology hlc U i
  have : @CompactSpace _ tQ := wholeLayerQuotTopology_compactSpace hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (wholeLayerHomologyEquiv (A := A) U i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract whole-layer Tate layer is Hausdorff** for
`wholeLayerLayerTopology`. Transported across `wholeLayerHomologyEquiv` (inducing
by `rfl`) from the Hausdorff concrete model. Mirrors `flexLayerTopology_t2Space`. -/
-- blueprint.tex cf:level-compact (abstract whole-layer Hausdorff)
theorem wholeLayerLayerTopology_t2Space :
    @T2Space _ (wholeLayerLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (wholeLayerQuot (A := A) U i) := wholeLayerQuotTopology hlc U i
  have : @T2Space _ tQ := wholeLayerQuotTopology_t2Space hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (wholeLayerHomologyEquiv (A := A) U i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract whole-layer Tate layer is a topological additive group** for
`wholeLayerLayerTopology`. Transported across `wholeLayerHomologyEquiv` (inducing
by `rfl`) from the topological additive group concrete model. Mirrors
`flexLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:level-compact (abstract whole-layer topological add group)
theorem wholeLayerLayerTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (wholeLayerLayerTopology hlc U i) _ := by
  let tQ : TopologicalSpace (wholeLayerQuot (A := A) U i) := wholeLayerQuotTopology hlc U i
  have : @IsTopologicalAddGroup _ tQ _ := wholeLayerQuotTopology_isTopologicalAddGroup hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U i
  exact Topology.IsInducing.isTopologicalAddGroup (wholeLayerHomologyEquiv (A := A) U i) ⟨rfl⟩

end HomologyModel

section HomologyCarrier

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (V : OpenNormalSubgroup G) (n : ℕ) [NeZero n]

/-- **The presentation `AddEquiv`** from the whole-layer Tate layer at
`i = -(n+1)` to the group-homology carrier `Hₙ(G/V, A^V)`, extracted from the
presentation iso `tateNegLayerPresentation`. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification)
-- Transparent wrapper (an iso relabel):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def homologyCarrierEquiv :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A V.toSubgroup) ≃+
      groupHomology (Rep.quotientToInvariants A V.toSubgroup) n :=
  (tateNegLayerPresentation (A := A) V (-((n : ℤ) + 1)) n rfl).toLinearEquiv.toAddEquiv

/-- **Compact-Hausdorff topological-group topology on the homology carrier**
`Hₙ(G/V, A^V)`. Transport of the abstract whole-layer Tate-layer topology
`wholeLayerLayerTopology` at `i = -(n+1)` along the presentation `AddEquiv`
`homologyCarrierEquiv` (induced along its inverse). With this topology
`homologyCarrierEquiv.symm` is inducing by `rfl`. -/
-- blueprint.tex cf:level-compact (homology carrier topology via presentation transport)
@[reducible] noncomputable def homologyCarrierTopology :
    TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
  TopologicalSpace.induced ⇑(homologyCarrierEquiv (A := A) V n).symm
    (wholeLayerLayerTopology hlc V (-((n : ℤ) + 1)))

/-- **The homology carrier is compact** for `homologyCarrierTopology`. Transported
across the homeomorphism `homologyCarrierEquiv.symm` (inducing by `rfl`) from the
compact whole-layer Tate layer (`wholeLayerLayerTopology_compactSpace`). Mirrors
`flexLayerTopology_compactSpace`. -/
-- blueprint.tex cf:level-compact (homology carrier compact)
theorem homologyCarrierTopology_compactSpace :
    @CompactSpace _ (homologyCarrierTopology hlc V n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerLayerTopology hlc V (-((n : ℤ) + 1))
  have : @CompactSpace _ tL := wholeLayerLayerTopology_compactSpace hlc V (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  exact (Equiv.toHomeomorphOfIsInducing
    (homologyCarrierEquiv (A := A) V n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The homology carrier is Hausdorff** for `homologyCarrierTopology`.
Transported across `homologyCarrierEquiv.symm` (inducing by `rfl`) from the
Hausdorff whole-layer Tate layer (`wholeLayerLayerTopology_t2Space`). Mirrors
`flexLayerTopology_t2Space`. -/
-- blueprint.tex cf:level-compact (homology carrier Hausdorff)
theorem homologyCarrierTopology_t2Space :
    @T2Space _ (homologyCarrierTopology hlc V n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerLayerTopology hlc V (-((n : ℤ) + 1))
  have : @T2Space _ tL := wholeLayerLayerTopology_t2Space hlc V (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  exact (Equiv.toHomeomorphOfIsInducing
    (homologyCarrierEquiv (A := A) V n).symm.toEquiv ⟨rfl⟩).symm.t2Space

/-- **The homology carrier is a topological additive group** for
`homologyCarrierTopology`. Transported across `homologyCarrierEquiv.symm`
(inducing by `rfl`) from the topological additive group whole-layer Tate layer
(`wholeLayerLayerTopology_isTopologicalAddGroup`). Mirrors
`flexLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:level-compact (homology carrier topological add group)
theorem homologyCarrierTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (homologyCarrierTopology hlc V n) _ := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerLayerTopology hlc V (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    wholeLayerLayerTopology_isTopologicalAddGroup hlc V (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  exact Topology.IsInducing.isTopologicalAddGroup
    (homologyCarrierEquiv (A := A) V n).symm ⟨rfl⟩

end HomologyCarrier

section TransitionContinuity

variable [TotallyDisconnectedSpace G]
  {A : Rep k G} (hlc : IsLevelCompact A)
  {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
  (n : ℕ) [NeZero n]

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Descent-plumbing reduction for `wholeLayerLayer_continuous_tateProfiniteTransition`**
(`cf:flexibility`, whole layer, transition continuity, descent plumbing).  The
whole-layer analogue of `FlexibilityLayerCompact.lean`'s
`flexLayer_continuous_transition_of_lift`: given a term-level lift `φ` of the
profinite Tate transition on the degree-`i` whole-layer Tate terms, continuous
for `wholeLayerTermTopology`, that carries cocycles to cocycles (`hZ`) and whose
induced cocycle map descends across the quotient maps to the conjugate of the
transition by `wholeLayerHomologyEquiv` (`hdesc`), the transition
`tateProfiniteTransition A hVU i hi` is continuous for `wholeLayerLayerTopology`
on source and target.

This discharges the genuine quotient/subspace descent content (subspace
continuity of the restricted cocycle map via `Continuous.subtype_mk`, the
quotient universal property `isQuotientMap_mkQ.continuous_iff`, and `mkQ`
continuity) — it does **not** touch the internals of `tateProfiniteTransition`.
The explicit continuous lift `φ` together with its cocycle preservation (`hZ`)
and descent identity (`hdesc`) are the remaining analytic content, deferred to
child tasks. -/
-- blueprint.tex cf:flexibility (whole-layer transition continuity, descent plumbing)
-- Long proof (≈46 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the topology `let`s on terms, cycles, quotients and Tate
--   groups of both layers, then continuity of the cocycle map, of its quotient descent and of
--   the transport through the two homology-model equivalences, one `have` each.
-- * General lemma to extract, or a construction to fix?  The lift hypothesis (`hdesc`) is the
--   abstraction already: every degree reuses this proof (whole-layer analogue of
--   `flexLayer_continuous_transition_of_lift`).
-- * Strategy suboptimal or circular?  Neither; continuity is read off the lift, not assumed.
theorem wholeLayerLayer_continuous_transition_of_lift (i : ℤ) (hi : i ≤ 0)
    (φ : (wholeLayerSc (A := A) V i).X₂ →ₗ[k] (wholeLayerSc (A := A) U i).X₂)
    (hcont : @Continuous _ _ (wholeLayerTermTopology hlc V i)
      (wholeLayerTermTopology hlc U i) ⇑φ)
    (hZ : ∀ x ∈ wholeLayerCycles (A := A) V i, φ x ∈ wholeLayerCycles (A := A) U i)
    (hdesc : ∀ z : ↥(wholeLayerCycles (A := A) V i),
        wholeLayerHomologyEquiv A U i
            ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom
              ((wholeLayerHomologyEquiv A V i).symm (Submodule.Quotient.mk z)))
          = Submodule.Quotient.mk
              (⟨φ z.val, hZ z.val z.property⟩ : ↥(wholeLayerCycles (A := A) U i))) :
    @Continuous _ _ (wholeLayerLayerTopology hlc V i) (wholeLayerLayerTopology hlc U i)
      ⇑(CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom := by
  let tTV : TopologicalSpace ((wholeLayerSc (A := A) V i).X₂) := wholeLayerTermTopology hlc V i
  let tTU : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  let tCV : TopologicalSpace ↥(wholeLayerCycles (A := A) V i) := wholeLayerCyclesTopology hlc V i
  let tCU : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  let tQV : TopologicalSpace (wholeLayerQuot (A := A) V i) := wholeLayerQuotTopology hlc V i
  let tQU : TopologicalSpace (wholeLayerQuot (A := A) U i) := wholeLayerQuotTopology hlc U i
  let tLV : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerLayerTopology hlc V i
  let tLU : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U i
  -- The restricted cocycle map `ψ_Z : Zⁱ_V → Zⁱ_U`.
  set ψ_Z : ↥(wholeLayerCycles (A := A) V i) → ↥(wholeLayerCycles (A := A) U i) :=
    fun z => ⟨φ z.val, hZ z.val z.property⟩ with hψZ
  have hvalV : @Continuous _ _ tCV tTV (Subtype.val : ↥(wholeLayerCycles (A := A) V i) → _) :=
    @continuous_induced_dom _ _ (Subtype.val : ↥(wholeLayerCycles (A := A) V i) → _) tTV
  have hφval : @Continuous _ _ tCV tTU (fun z : ↥(wholeLayerCycles (A := A) V i) => φ z.val) :=
    @Continuous.comp _ _ _ tCV tTV tTU _ _ hcont hvalV
  have hψc : @Continuous _ _ tCV tCU ψ_Z :=
    hφval.subtype_mk (fun z => hZ z.val z.property)
  have hmkU : @Continuous _ _ tCU tQU ⇑(wholeLayerBoundaries (A := A) U i).mkQ :=
    (wholeLayerBoundaries (A := A) U i).continuous_mkQ
  have key : @Continuous _ _ tCV tQU (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmkU.comp hψc
  have hφq : @Continuous _ _ tQV tQU
      (fun q => wholeLayerHomologyEquiv A U i
        ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom
          ((wholeLayerHomologyEquiv A V i).symm q))) := by
    refine ((wholeLayerBoundaries (A := A) V i).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (hdesc z).symm
  have heV : @Continuous _ _ tLV tQV ⇑(wholeLayerHomologyEquiv A V i) :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A V i).toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tQU tLU ⇑(wholeLayerHomologyEquiv A U i).symm :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A U i).toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tLV tLU
      (fun x => (wholeLayerHomologyEquiv A U i).symm
        ((fun q => wholeLayerHomologyEquiv A U i
          ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom
            ((wholeLayerHomologyEquiv A V i).symm q)))
          (wholeLayerHomologyEquiv A V i x))) :=
    (heU.comp hφq).comp heV
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

/-! ### Whole-layer term-level lift of the profinite Tate transition (definitions) -/

section WholeTransitionLiftDefs

open CFT.Foundations

-- expose `A` explicitly on the transition-lift definitions (the section default is
-- implicit), matching the intended `wholeTransitionLift A hVU …` API.
variable (A)
include hVU

/-- **Chain-level third-isomorphism transport of the whole-layer transition**
(`cf:flexibility`, whole layer).  Chain realization of the transport iso
`tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm
(infTransCoeffIso A V U hVU)` in `tateProfiniteTransition_eq`.  Plain-layer
analogue of `restrictedInfTransTateComplexIso`. -/
-- blueprint.tex profinite-cohom:tate-profinite (whole-layer third-iso, chain level)
noncomputable def wholeInfTransTateComplexIso :
    tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) ≅
      tateComplex (Rep.quotientToInvariants A U.toSubgroup) :=
  CFT.Foundations.tateComplexIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
    (CFT.Foundations.infTransCoeffIso A V.toSubgroup U.toSubgroup hVU)

/-- **The degree-`i` Tate-term map of the whole-layer third-iso transport**
(`cf:flexibility`, whole layer).  Plain-layer analogue of
`restrictedInfTransTateTerm`. -/
-- blueprint.tex profinite-cohom:tate-profinite (whole-layer third-iso, deg-i term)
-- Transparent wrapper (a degree component of a known iso):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def wholeInfTransTateTerm (i : ℤ) :
    (tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))).X i ⟶
      (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X i :=
  (wholeInfTransTateComplexIso A hVU).hom.f i

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Concrete coefficient action of `wholeInfTransTateTerm` on a chain
generator** (negative degree `i = Int.negSucc n`).  Verbatim plain-layer
analogue of `restrictedInfTransTateTerm_negSucc_single`. -/
-- blueprint.tex profinite-cohom:tate-profinite (whole-layer third-iso, deg-i term coeff action)
lemma wholeInfTransTateTerm_negSucc_single (n : ℕ)
    (x : Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
    (a : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)).V) :
    (wholeInfTransTateTerm A hVU (Int.negSucc n)) (Finsupp.single x a)
      = Finsupp.single
          (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU (x i))
          ((CFT.Foundations.infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom a) := by
  rw [wholeInfTransTateTerm, wholeInfTransTateComplexIso,
    CFT.Foundations.tateComplexIsoOfCompatiblePair, Iso.trans_hom,
    HomologicalComplex.comp_f, Functor.mapIso_hom, CFT.Foundations.relabelTateIso,
    asIso_hom, ModuleCat.comp_apply]
  rw [show (CFT.Foundations.relabelTate
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))).f (Int.negSucc n) (Finsupp.single x a)
      = (groupHomology.chainsMap
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              hVU).symm.symm.toMonoidHom
          (CFT.Foundations.resSymmResHom
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)))).f n (Finsupp.single x a) from rfl,
    groupHomology.chainsMap_f_single]
  simp only [MulEquiv.symm_symm,
    MulEquiv.coe_toMonoidHom, Function.comp_def]
  change (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (CFT.Foundations.infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom).f n
      (Finsupp.single
        (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU (x i))
            a)
    = Finsupp.single
        (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU (x i))
        ((CFT.Foundations.infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom a)
  rw [groupHomology.chainsMap_f_single]
  rfl

/-- **The six-factor term composite realizing the whole-layer transition lift**
(`cf:flexibility`, whole layer, degree `i = Int.negSucc n`).  Plain-layer
analogue of `flexTransitionLiftComp`. -/
-- blueprint.tex cf:flexibility (whole-layer term-level lift of the transition, i ≤ -1)
-- Transparent wrapper (a composite of known maps):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def wholeTransitionLiftComp (n : ℕ) :
    (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X (Int.negSucc n) ⟶
      (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X (Int.negSucc n) :=
  ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) n
      ≫ deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) n
      ≫ tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)) n
      ≫ ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom
      ≫ wholeInfTransTateTerm A hVU (Int.negSucc n)

/-- The six-factor term composite as a linear map between the degree-`Int.negSucc n`
whole-layer Tate terms.  Plain-layer analogue of `flexTransitionLiftAux`. -/
-- blueprint.tex cf:flexibility (whole-layer term-level lift, plain term map)
-- Transparent wrapper (`.hom` of a known composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def wholeTransitionLiftAux (n : ℕ) :
    (wholeLayerSc (A := A) V (Int.negSucc n)).X₂ →ₗ[k]
      (wholeLayerSc (A := A) U (Int.negSucc n)).X₂ :=
  (wholeTransitionLiftComp A hVU n).hom

/-- The whole-layer term-level lift of the profinite Tate transition on the
degree-`i` Tate terms (`i ≤ -1`).  Plain-layer analogue of `flexTransitionLift`. -/
-- blueprint.tex cf:flexibility (whole-layer term-level lift of the transition, i ≤ -1)
-- Transparent wrapper (a `cast` of `wholeTransitionLiftAux` along an index equation):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def wholeTransitionLift (i : ℤ) (hi : i ≤ -1) :
    (wholeLayerSc (A := A) V i).X₂ →ₗ[k] (wholeLayerSc (A := A) U i).X₂ :=
  cast (show ((wholeLayerSc (A := A) V (Int.negSucc ((-i - 1).toNat))).X₂ →ₗ[k]
        (wholeLayerSc (A := A) U (Int.negSucc ((-i - 1).toNat))).X₂)
      = ((wholeLayerSc (A := A) V i).X₂ →ₗ[k] (wholeLayerSc (A := A) U i).X₂)
      by rw [show Int.negSucc ((-i - 1).toNat) = i by omega])
    (wholeTransitionLiftAux A hVU ((-i - 1).toNat))

omit [TotallyDisconnectedSpace G] in
/-- **Unfolding of `wholeTransitionLift` at `i = Int.negSucc n`** (`cf:flexibility`,
whole layer).  Plain-layer analogue of `flexTransitionLift_eq`. -/
-- blueprint.tex cf:flexibility (whole-layer term-level lift, cast-free unfolding at negSucc n)
lemma wholeTransitionLift_eq (n : ℕ) (hi : Int.negSucc n ≤ -1) :
    wholeTransitionLift A hVU (Int.negSucc n) hi = wholeTransitionLiftAux A hVU n := by
  have hn : (-Int.negSucc n - 1).toNat = n := by omega
  unfold wholeTransitionLift
  rw [cast_eq_iff_heq]
  exact congr_arg_heq (wholeTransitionLiftAux A hVU) hn

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Cocycle preservation of `wholeTransitionLift`** (`cf:flexibility`, whole
layer, `i ≤ -2` regime).  The whole-layer term-level lift carries the degree-`i`
cocycles `Zⁱ_V = ker g_V` into `Zⁱ_U`, because each of its six factor maps is a
component of an actual chain map and hence commutes with the differential.
Whole-layer analogue of `flexTransitionLift_cycles_le_two`. -/
-- blueprint.tex cf:flexibility (whole-layer term lift preserves cocycles, i ≤ -2)
-- Long proof (≈83 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Largely: `wholeTransitionLift` is a composite of six chain-level
--   factors and each factor's commutation with the differential has to be applied after the
--   index bookkeeping of `embeddingUpIntLE (-1)` (`hf0`, `hf1`, `hrelZ`).
-- * General lemma to extract, or a construction to fix?  The construction: defining the lift as
--   the degree component of a single chain map would make this `HomologicalComplex.Hom.comm`
--   (the same diagnosis as `flexTransitionLift_cycles_le_two`). Kept for the port: the lift's
--   definition is consumed by the whole slab.
-- * Strategy suboptimal or circular?  Not circular; it uses only the factors' chain-map squares.
lemma wholeTransitionLift_cycles_le_two (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    ∀ x ∈ wholeLayerCycles (A := A) V i,
      wholeTransitionLift A hVU i hi x ∈ wholeLayerCycles (A := A) U i := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := by
    rcases i with p | q
    · exact absurd hi2 (by rw [Int.ofNat_eq_natCast]; omega)
    · exact ⟨q, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  intro x hx
  simp only [wholeLayerCycles, LinearMap.mem_ker] at hx ⊢
  have hrelZ : (ComplexShape.up ℤ).Rel (Int.negSucc (m + 1)) (Int.negSucc m) := by
    simp only [ComplexShape.up_Rel]; omega
  have hf1 : (ComplexShape.embeddingUpIntLE (-1)).f (m + 1) = Int.negSucc (m + 1) := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  have hf0 : (ComplexShape.embeddingUpIntLE (-1)).f m
      = (ComplexShape.up ℤ).next (Int.negSucc (m + 1)) := by
    rw [(ComplexShape.up ℤ).next_eq' hrelZ]
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  rw [wholeTransitionLift_eq A hVU (m + 1) hi]
  simp only [wholeTransitionLiftAux, wholeTransitionLiftComp]
  -- Step 1: `restrictionXIso.inv` carries the Tate cocycle `x` into the kernel of
  -- the restriction differential at `(m+1, m)`.
  have h1 : (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restriction
        (ComplexShape.embeddingUpIntLE (-1))).d (m + 1) m).hom
      (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x) = 0 := by
    rw [HomologicalComplex.restriction_d_eq (K := tateComplex
        (Rep.quotientToInvariants A V.toSubgroup))
      (e := ComplexShape.embeddingUpIntLE (-1)) hf1 hf0]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).hom.hom
          (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
            (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x) = x from by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]]
    rw [show ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d (Int.negSucc (m + 1))
          ((ComplexShape.up ℤ).next (Int.negSucc (m + 1)))).hom x = 0 from hx, map_zero]
  -- Step 2: `tateNegTermHom = restrictionLEIso.hom.f (m+1)` (chain map).
  have h2 := homComplex_f_mem_ker'
    (tateComplexConnectData (Rep.quotientToInvariants A V.toSubgroup)).restrictionLEIso.hom
        (m + 1) m h1
  -- Step 3: `deflationChainsTerm = chainsMap.f (m+1)` (chain map).
  have h3 := homComplex_f_mem_ker'
    (groupHomology.chainsMap
      (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))
      (deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
        (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))) (m + 1) m h2
  -- Step 4: `tateNegTermInv = restrictionLEIso.inv.f (m+1)` (chain map).
  have h4 := homComplex_f_mem_ker'
    (tateComplexConnectData (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).restrictionLEIso.inv
    (m + 1) m h3
  -- Step 5: `restrictionXIso.hom` carries the restriction cocycle back into the
  -- kernel of the Tate differential at `(iZ, jZ)`.
  have h5 : ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).d
        (Int.negSucc (m + 1)) ((ComplexShape.up ℤ).next (Int.negSucc (m + 1)))).hom
      (((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).hom.hom
        ((tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) (m + 1)).hom
          ((deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
              (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup) (m + 1)).hom
            ((tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) (m + 1)).hom
              (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
                (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x))))) = 0 := by
    have e4 := h4
    rw [HomologicalComplex.restriction_d_eq
        (K := tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)))
        (e := ComplexShape.embeddingUpIntLE (-1)) hf1 hf0] at e4
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e4
    have e5 := congrArg (((tateComplex (Rep.quotientToInvariants
        (Rep.quotientToInvariants A V.toSubgroup)
        (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) hf0).hom.hom) e4
    rw [map_zero, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at e5
    exact e5
  -- Step 6: `wholeInfTransTateTerm = wholeInfTransTateComplexIso.hom.f iZ` (chain map)
  -- lands in the goal complex `tateComplex (Rep.quotientToInvariants A U.toSubgroup)`.
  have h6 := homComplex_f_mem_ker'
    (wholeInfTransTateComplexIso A hVU).hom
    (Int.negSucc (m + 1)) ((ComplexShape.up ℤ).next (Int.negSucc (m + 1))) h5
  simp only [ModuleCat.hom_comp]
  exact h6

/-- **The modified-deflation chains composite `ψ` (factors 1..5 of the whole-layer
transition lift)** (`cf:flexibility`, whole layer).  `wholeTransitionLiftComp`
with the final `wholeInfTransTateTerm` factor removed.  Plain-layer analogue of
`flexTransitionLiftPsi`. -/
-- blueprint.tex cf:flexibility (whole-layer modified-deflation chains composite ψ, factors 1..5)
-- Transparent wrapper (a composite of known maps):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def wholeTransitionLiftPsi (n : ℕ) :
    (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X (Int.negSucc n) ⟶
      (tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).X (Int.negSucc n) :=
  ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) n
      ≫ deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup) n
      ≫ tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) n
      ≫ ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom

omit [TotallyDisconnectedSpace G] in
/-- **`wholeTransitionLiftComp` factors as `ψ` followed by the final Tate chain-iso
term** (`cf:flexibility`, whole layer).  Holds by `rfl`.  Plain-layer analogue of
`flexTransitionLiftComp_eq_psi`. -/
-- blueprint.tex cf:flexibility (whole-layer transition lift = ψ ≫ infTrans term)
lemma wholeTransitionLiftComp_eq_psi (n : ℕ) :
    wholeTransitionLiftComp A hVU n
      = wholeTransitionLiftPsi A n ≫ wholeInfTransTateTerm A hVU (Int.negSucc n) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Seam (norm-boundary) cocycle compatibility of `ψ` at `i = -1`**
(`cf:flexibility`, whole layer).  `ψ` carries the degree-`(-1)` cocycles
`ker (tateNorm (Rep.quotientToInvariants A V))` into `ker (tateNorm C)`
(`C = Rep.quotientToInvariants (Rep.quotientToInvariants A V) Q`).
The genuine norm content is `deflationChainsTerm_zero_tateNorm_ker`; the four seam
plumbing factors are `eqToHom` casts, so the composite is (definitionally) the
deg-`0` deflation chains term.  Plain-layer analogue of
`flexTransitionLiftPsi_norm_ker`. -/
-- blueprint.tex cf:flexibility (whole-layer ψ seam norm-compatibility at i = -1)
lemma wholeTransitionLiftPsi_norm_ker
    (x : (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X (Int.negSucc 0))
    (hx : ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d (Int.negSucc 0) 0).hom x = 0) :
    ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).d (Int.negSucc 0) 0).hom
        ((wholeTransitionLiftPsi A 0).hom x) = 0 := by
  -- `hVU` is carried by the section's `include`; the cocycle compatibility does not use it.
  have _ := hVU
  have hxN : (Rep.tateNorm (Rep.quotientToInvariants A V.toSubgroup)).hom x = 0 := hx
  have key := deflationChainsTerm_zero_tateNorm_ker (Rep.quotientToInvariants A V.toSubgroup)
    (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup) x hxN
  simp only [wholeTransitionLiftPsi, tateNegTermHom, tateNegTermInv,
    HomologicalComplex.restrictionXIso, CochainComplex.ConnectData.restrictionLEIso,
    ModuleCat.comp_apply]
  exact key

omit [TotallyDisconnectedSpace G] in
/-- **Cocycle preservation of `wholeTransitionLift` at the norm boundary `i = -1`**
(`cf:flexibility`, whole layer).  Plain-layer analogue of
`flexTransitionLift_cycles_neg_one`. -/
-- blueprint.tex cf:flexibility (whole-layer term lift preserves cocycles, i = -1 boundary)
lemma wholeTransitionLift_cycles_neg_one (i : ℤ) (hi : i ≤ -1) (hne : i = -1) :
    ∀ x ∈ wholeLayerCycles (A := A) V i,
      wholeTransitionLift A hVU i hi x ∈ wholeLayerCycles (A := A) U i := by
  subst hne
  intro x hx
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 :=
    ComplexShape.next_eq' _ (by simp)
  have hxd : ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d (Int.negSucc 0) 0).hom x =
      0 := by
    have hk : ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d (-1)
        ((ComplexShape.up ℤ).next (-1))).hom x = 0 := LinearMap.mem_ker.mp hx
    exact hnext ▸ hk
  have hval : wholeTransitionLift A hVU (-1) hi x
      = (wholeInfTransTateTerm A hVU (Int.negSucc 0)).hom
          ((wholeTransitionLiftPsi A 0).hom x) := by
    have he : wholeTransitionLift A hVU (-1) hi x = wholeTransitionLiftAux A hVU 0 x :=
      LinearMap.congr_fun (wholeTransitionLift_eq A hVU 0 hi) x
    rw [he]
    change (wholeTransitionLiftComp A hVU 0).hom x = _
    rw [wholeTransitionLiftComp_eq_psi]
    rfl
  have hpsi := wholeTransitionLiftPsi_norm_ker A hVU x hxd
  have hcomm := (wholeInfTransTateComplexIso A hVU).hom.comm (Int.negSucc 0) 0
  have h2 := congrArg
    (fun m : (tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).X (Int.negSucc 0) ⟶
        (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X 0 =>
        m.hom ((wholeTransitionLiftPsi A 0).hom x)) hcomm
  simp only [ModuleCat.comp_apply] at h2
  rw [hpsi, map_zero] at h2
  rw [LinearMap.mem_ker, hval]
  change ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-1)
      ((ComplexShape.up ℤ).next (-1))).hom _ = 0
  exact hnext ▸ h2

omit [TotallyDisconnectedSpace G] in
/-- **Cocycle preservation of `wholeTransitionLift`** (`cf:flexibility`, whole
layer): the term-level lift carries the degree-`i` cocycles `Zⁱ_V = ker g_V` into
`Zⁱ_U` for all `i ≤ -1`.  This is the `hZ` hypothesis of
`wholeLayerLayer_continuous_transition_of_lift`.  Dispatched by the integer
regime: the uniform chain-range argument for `i ≤ -2`
(`wholeTransitionLift_cycles_le_two`) and the norm-boundary case `i = -1`
(`wholeTransitionLift_cycles_neg_one`).  Plain-layer analogue of
`flexTransitionLift_cycles`. -/
-- blueprint.tex cf:flexibility (whole-layer term lift preserves cocycles, i ≤ -1)
lemma wholeTransitionLift_cycles (i : ℤ) (hi : i ≤ -1) :
    ∀ x ∈ wholeLayerCycles (A := A) V i,
      wholeTransitionLift A hVU i hi x ∈ wholeLayerCycles (A := A) U i := by
  rcases le_or_gt i (-2 : ℤ) with hi2 | hi2
  · exact wholeTransitionLift_cycles_le_two A hVU i hi hi2
  · exact wholeTransitionLift_cycles_neg_one A hVU i hi (by omega)

omit [TotallyDisconnectedSpace G] in
/-- **Induced-homology identity pinning `wholeInfTransTateTerm` to the third-iso
transport `tateCohomologyIsoOfCompatiblePair`** (`cf:flexibility`, whole layer).
Plain-layer analogue of `restrictedInfTransTateIso_hom_mkQ`: on the concrete
`Zⁱ/Bⁱ` homology models, the map induced by the degree-`i` term map
`wholeInfTransTateTerm` equals the transport iso
`tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm
(infTransCoeffIso A V U hVU) i` conjugated by the two models.  This uses that
that transport iso is (definitionally) `homologyMap (wholeInfTransTateComplexIso).hom i`. -/
-- blueprint.tex profinite-cohom:tate-profinite (whole-layer third-iso, induced hom.)
lemma wholeInfTransTateIso_hom_mkQ (i : ℤ)
    (z : LinearMap.ker ((tateComplex (Rep.quotientToInvariants
        (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))).sc i).g.hom)
    (hz : (wholeInfTransTateTerm A hVU i).hom z.val ∈
        LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc i).g.hom) :
    ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc i).moduleCatHomologyIso.hom.hom
        ((CFT.Foundations.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
            (CFT.Foundations.infTransCoeffIso A V.toSubgroup U.toSubgroup hVU) i).hom.hom
          (((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup))).sc i).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨(wholeInfTransTateTerm A hVU i).hom z.val, hz⟩ :
          LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc i).g.hom) :=
  moduleCatHomologyIso_hom_homologyMap_mkQ''
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (wholeInfTransTateComplexIso A hVU).hom) z hz

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Descent identity pinning `wholeTransitionLift` to `tateProfiniteTransition`**
(`cf:flexibility`, whole layer, `i ≤ -2`): on the `Zⁱ/Bⁱ` homology model, the
cocycle map induced by `wholeTransitionLift` descends to the conjugate of the
profinite Tate transition `tateProfiniteTransition A hVU i hi0` by the two
`wholeLayerHomologyEquiv` model equivalences.  This is the `hdesc` hypothesis of
`wholeLayerLayer_continuous_transition_of_lift`.  Plain-layer analogue of
`flexTransitionLift_desc`: unfold `tateProfiniteTransition` into its four homology
factors (`tateProfiniteTransition_eq` → `deflation_apply_neg` →
`deflationTateNeg_eq`) and rewrite factor-by-factor with the four induced-homology
`mkQ` identities. -/
-- blueprint.tex cf:flexibility (whole-layer term lift descends to tateProfiniteTransition, i ≤ -2)
-- Long proof (≈84 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the transition is a composite of four homology factors,
--   and for each the proof supplies the cocycle membership (`hz1`…`hz4`) and peels one `mkQ`
--   identity (`h1`…`h3`); the membership statements are long because they name the factors.
-- * General lemma to extract, or a construction to fix?  Acted on: the inline `peel` helper of
--   `port-source` is replaced by the extracted `moduleCatIso_eq_inv_hom_of_hom_eq`
--   (FlexibilityLayerCompact); the `mkQ` identities and memberships are separate lemmas
--   already. What remains is their composition; see `wholeTransitionLift_cycles_le_two` for the
--   construction-level alternative (one chain map instead of six factors).
-- * Strategy suboptimal or circular?  Not circular.
lemma wholeTransitionLift_desc (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) (hi0 : i ≤ 0)
    (z : ↥(wholeLayerCycles (A := A) V i)) :
    wholeLayerHomologyEquiv A U i
        ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi0).hom
          ((wholeLayerHomologyEquiv A V i).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨wholeTransitionLift A hVU i hi z.val,
              wholeTransitionLift_cycles A hVU i hi z.val z.property⟩ :
            ↥(wholeLayerCycles (A := A) U i)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  have : NeZero n := ⟨by rintro rfl; rw [Int.negSucc_eq] at hi2; norm_num at hi2⟩
  have hres : (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  -- Restate the goal in the raw `moduleCatHomologyIso` spelling (defeq to
  -- `wholeLayerHomologyEquiv`) so the four `mkQ` lemmas match syntactically.
  change ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc
      (Int.negSucc n)).moduleCatHomologyIso.hom.hom
        ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU (Int.negSucc n) hi0).hom
          (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).sc
              (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨wholeTransitionLift A hVU (Int.negSucc n) hi z.val,
              wholeTransitionLift_cycles A hVU (Int.negSucc n) hi z.val z.property⟩ :
            ↥(wholeLayerCycles (A := A) U (Int.negSucc n)))
  -- Unfold the transition into the four homology factors.
  rw [CFT.ProfiniteCohomology.tateProfiniteTransition_eq A hVU (Int.negSucc n) hi0,
    CFT.ProfiniteCohomology.deflation_apply_neg (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi0 n (Int.negSucc_eq n ▸ rfl),
    CFT.ProfiniteCohomology.deflationTateNeg_eq (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Factor 1 (`restrictionXIso.inv ≥ tateNegTermHom`): chains cocycle.
  have hz1 : (tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) n).hom
      (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n) hres).inv.hom z.val)
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants A V.toSubgroup)).sc n).g.hom :=
    tateNegTermHom_mem_ker (Rep.quotientToInvariants A V.toSubgroup) n z
  have h1 := moduleCatIso_eq_inv_hom_of_hom_eq _ _ _
    (tateNegIsoHomology_hom_mkQ (Rep.quotientToInvariants A V.toSubgroup) n z hz1)
  set t1 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (Rep.quotientToInvariants A V.toSubgroup)).sc n).g.hom := ⟨_, hz1⟩ with ht1
  -- Factor 3 (`deflationChainsTerm`): chains cocycle (component of a chain map).
  have hz2 : (deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup) n).hom t1.val
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).sc n).g.hom := by
    exact chainsMap_f_mem_ker_sc_g'
      (groupHomology.chainsMap
        (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)))
      n t1.val (LinearMap.mem_ker.mp t1.2)
  have h2 := moduleCatIso_eq_inv_hom_of_hom_eq _ _ _
    (deflationHomology_mkQ (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) n t1 hz2)
  set t2 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))).sc n).g.hom := ⟨_, hz2⟩ with ht2
  -- Factor 4+5 (`tateNegTermInv ≥ restrictionXIso.hom`): Tate cocycle.
  have hz3 : ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n) hres).hom.hom
        ((tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)) n).hom t2.val)
      ∈ LinearMap.ker ((tateComplex (Rep.quotientToInvariants
          (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))).sc (Int.negSucc n)).g.hom :=
    tateNegTermInv_restrictionXIso_mem_cycles
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)) n t2
  have h3 := moduleCatIso_eq_inv_hom_of_hom_eq _ _ _ (tateNegIsoHomology_inv_mkQ
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) n t2 hz3)
  set t3 : LinearMap.ker ((tateComplex (Rep.quotientToInvariants
      (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup))).sc (Int.negSucc n)).g.hom := ⟨_, hz3⟩ with ht3
  -- Factor 6 (`wholeInfTransTateTerm`): lands in the target Tate cocycles.
  have hz4 : (wholeInfTransTateTerm A hVU (Int.negSucc n)).hom t3.val
      ∈ LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc
          (Int.negSucc n)).g.hom := by
    have hc := wholeTransitionLift_cycles A hVU (Int.negSucc n) hi z.val z.property
    rw [wholeTransitionLift_eq A hVU n hi] at hc
    exact hc
  rw [h1, h2, h3, wholeInfTransTateIso_hom_mkQ A hVU (Int.negSucc n) t3 hz4]
  -- Close by the underlying-vector equality: the six-factor composite
  -- `wholeInfTransTateTerm.hom t3.val` is defeq to `wholeTransitionLiftAux z.val`.
  have hval : (wholeInfTransTateTerm A hVU (Int.negSucc n)).hom t3.val
      = wholeTransitionLift A hVU (Int.negSucc n) hi z.val :=
    (LinearMap.congr_fun (wholeTransitionLift_eq A hVU n hi) z.val).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext hval)

end WholeTransitionLiftDefs

/-! ### Continuity of the analytic (non-structural) factors of `wholeTransitionLiftComp`

Of the six factors of `wholeTransitionLiftComp`, four are `M`-agnostic structural
reindexing isos (`restrictionXIso.inv/.hom` = `tateNegReindexXIso`, and
`tateNegTermHom/Inv`), continuous by the generic helpers
`tateNegRestrictionTopology_continuous_reindex_hom/_inv` /
`…_tateNegTermHom/Inv` of `FlexibilityLayerCompact.lean`.  The two remaining
*analytic* factors are

* factor 3, the deflation chains term
  `deflationChainsTerm (Rep.quotientToInvariants A V) (quotOfQuot V U) n`, and
* factor 6, the whole-layer third-iso Tate term
  `wholeInfTransTateTerm A hVU (Int.negSucc n)`.

These are the whole-layer analogues of `restrictedDeflationChainsTerm_continuous`
and `flexTermTopology_continuous_restrictedInfTransTateTerm`, and are proved here
against the whole-layer coefficient topology `wholeLayerCoeffTopology` on
`Rep.quotientToInvariants A V` and the *induced* deflation-target coefficient topology
`wholeDeflTargetCoeffTopology` on
`Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)`. -/

section WholeTransitionLiftContinuity

open CFT.Foundations

variable (A)
include hVU

/-- **Coefficient topology on the deflation target** `(A^V)^{U/V}` (`cf:flexibility`,
whole layer).  Whole-layer analogue of `subrepUDCoeffTopology`: the topology
induced from `wholeLayerCoeffTopology hlc U` on `A^U` along the third-iso
coefficient identification `(infTransCoeffIso A V U hVU).hom.hom : (A^V)^{U/V} → A^U`
(the identity on underlying `A`-vectors), so that the third-iso coefficient map is
a homeomorphism. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
@[reducible] noncomputable def wholeDeflTargetCoeffTopology :
    TopologicalSpace (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) :=
  TopologicalSpace.induced
    (⇑(infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom)
    (wholeLayerCoeffTopology hlc U)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `(A^V)^{U/V}` is a topological additive group for `wholeDeflTargetCoeffTopology`
(`cf:flexibility`, whole layer): the topology is induced along the additive
equivalence `(infTransCoeffIso …).hom.hom` from the topological additive group
`wholeLayerCoeffTopology hlc U`, so `isTopologicalAddGroup_induced` applies.  Mirror
of `subrepUDCoeffTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
theorem wholeDeflTargetCoeffTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (wholeDeflTargetCoeffTopology A hlc hVU) _ := by
  let tU : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) := wholeLayerCoeffTopology
      hlc U
  have : @IsTopologicalAddGroup _ tU _ :=
    wholeLayerCoeffTopology_isTopologicalAddGroup hlc U
  exact isTopologicalAddGroup_induced
    (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom.toAddMonoidHom

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `(A^V)^{U/V}` has continuous addition for `wholeDeflTargetCoeffTopology`
(`cf:flexibility`, whole layer): consequence of
`wholeDeflTargetCoeffTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
theorem wholeDeflTargetCoeffTopology_continuousAdd :
    @ContinuousAdd _ (wholeDeflTargetCoeffTopology A hlc hVU) _ :=
  (wholeDeflTargetCoeffTopology_isTopologicalAddGroup A hlc hVU).toContinuousAdd

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The third-iso coefficient map is continuous** (`cf:flexibility`, whole
layer): by definition of `wholeDeflTargetCoeffTopology` as the induced topology,
`continuous_induced_dom`.  Mirror of `subrepUDCoeffTopology_continuous_coeffIso`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
theorem wholeDeflTargetCoeffTopology_continuous_coeffIso :
    @Continuous _ _ (wholeDeflTargetCoeffTopology A hlc hVU) (wholeLayerCoeffTopology hlc U)
      ⇑(infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom :=
  @continuous_induced_dom _ _ _ (wholeLayerCoeffTopology hlc U)

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the whole-layer deflation coefficient morphism**
(`cf:flexibility`, whole layer).  Whole-layer analogue of
`restrictedDeflationCoeff_continuous`: reducing across the induced deflation-target
topology, the composite
`(infTransCoeffIso …).hom.hom ∘ deflCoeff (Rep.quotientToInvariants A V) (quotOfQuot V U)`
is, on underlying `A`-vectors, the layer norm transition `N_{U/V} =
layerNormTransition hVU` (`deflCoeff_hom_apply`, `normEndo_quotOfQuot_coe`, and the
identity action of `infTransCoeffLinearEquiv` on `A`-vectors), continuous by
`continuous_layerNormTransition`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
theorem wholeDeflTargetCoeffTopology_continuous_deflCoeff :
    @Continuous _ _ (wholeLayerCoeffTopology hlc V) (wholeDeflTargetCoeffTopology A hlc hVU)
      ⇑(deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)).hom := by
  let tAmbV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      wholeLayerCoeffTopology hlc V
  let tAmbU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      wholeLayerCoeffTopology hlc U
  refine continuous_induced_rng.mpr ?_
  -- the ambient composite equals the layer norm transition `N_{U/V}`
  have hbase : @Continuous _ _ (flexFactorTopology hlc V) (flexFactorTopology hlc U)
      ⇑(layerNormTransition (A := A) (V := V) (U := U) hVU) :=
    continuous_layerNormTransition hlc hVU
  refine hbase.congr (fun a => ?_)
  -- pointwise equality in `A^U`, checked on underlying `A`-vectors
  apply Subtype.ext
  simp only [Function.comp_apply]
  have e1 :
      (((infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom
          ((deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).hom a)
          : Rep.quotientToInvariants A U.toSubgroup) : A)
        = ((((deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).hom a :
              (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup)).V)
              : Rep.quotientToInvariants A V.toSubgroup) : A) := rfl
  rw [e1]
  rw [show (((deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).hom a :
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
          a from
    deflCoeff_hom_apply _ _ a]
  exact (normEndo_quotOfQuot_coe hVU a).symm ▸ rfl

omit [TotallyDisconnectedSpace G] in
/-- **Factor-3 continuity: the whole-layer deflation chains term is continuous**
(`cf:flexibility`, whole layer).  Since `deflationChainsTerm (Rep.quotientToInvariants A V)
(quotOfQuot V U) n = (chainsMap (mk' (quotOfQuot V U)) (deflCoeff …)).f n`, this is
the generic reduction `chainsTermTopology_continuous_chainsMap_f` applied with the
deflation `f`/`φ`, the target `ContinuousAdd`
(`wholeDeflTargetCoeffTopology_continuousAdd`) and the coefficient continuity
(`wholeDeflTargetCoeffTopology_continuous_deflCoeff`).  Whole-layer analogue of
`restrictedDeflationChainsTerm_continuous`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
theorem wholeDeflTargetTopology_continuous_deflationChainsTerm (n : ℕ) :
    @Continuous _ _
      (chainsTermTopology (Rep.quotientToInvariants A V.toSubgroup)
          (wholeLayerCoeffTopology hlc V) n)
      (chainsTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n)
      ⇑(deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) n).hom :=
  chainsTermTopology_continuous_chainsMap_f
    (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
    (deflCoeff (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)) n
    (wholeLayerCoeffTopology hlc V) (wholeDeflTargetCoeffTopology A hlc hVU)
    (wholeDeflTargetCoeffTopology_continuousAdd A hlc hVU)
    (wholeDeflTargetCoeffTopology_continuous_deflCoeff A hlc hVU)

omit [TotallyDisconnectedSpace G] in
/-- **Factor-6 continuity: the whole-layer third-iso Tate term is continuous**
(`cf:flexibility`, whole layer).  Verbatim whole-layer analogue of
`flexTermTopology_continuous_restrictedInfTransTateTerm`.  The final factor
`wholeInfTransTateTerm A hVU (Int.negSucc n)` is a group-relabeling-plus-coefficient
chain map: on a chain generator `Finsupp.single x a` it sends `x` to
`infTransEquiv ∘ x` and `a` to `(infTransCoeffIso …).hom.hom a`
(`wholeInfTransTateTerm_negSucc_single`).  On the `Pi`/`Finsupp` model each target
coordinate is a domain evaluation (reindexed along `infTransEquiv`) composed with
the coefficient iso (continuous by
`wholeDeflTargetCoeffTopology_continuous_coeffIso`). -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -2)
-- Long proof (≈76 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the term map reindexes along
--   `quotientQuotientEquivQuotient` and applies the coefficient iso, and both endpoint
--   topologies must be rewritten as induced from `Pi` before coordinatewise continuity applies.
-- * General lemma to extract, or a construction to fix?  Same answer as for
--   `flexTermTopology_continuous_restrictedInfTransTateTerm`: a common "reindex + coefficient
--   map is continuous on finitely supported cochains" lemma would shorten both, but the
--   carriers differ and the gain is a few lines each. Not done.
-- * Strategy suboptimal or circular?  Neither.
theorem wholeLayerTermTopology_continuous_wholeInfTransTateTerm (n : ℕ) :
    @Continuous _ _
      (tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n)
      (wholeLayerTermTopology hlc U (Int.negSucc n))
      ⇑(wholeInfTransTateTerm A hVU (Int.negSucc n)).hom := by
  set e := QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU with he
  set φ : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) → (Rep.quotientToInvariants A U.toSubgroup) :=
    ⇑(infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom.hom with hφ
  let tSub : TopologicalSpace (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) := wholeDeflTargetCoeffTopology A hlc hVU
  let tRes : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      wholeLayerCoeffTopology hlc U
  set eD := (Finsupp.addEquivFunOnFinite :
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) →₀
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))) ≃+
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) →
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)))) with hEDdef
  set eC := (Finsupp.addEquivFunOnFinite :
      ((Fin n → (G ⧸ U.toSubgroup)) →₀ (Rep.quotientToInvariants A U.toSubgroup)) ≃+
        ((Fin n → (G ⧸ U.toSubgroup)) → (Rep.quotientToInvariants A U.toSubgroup))) with hECdef
  have hCodEq : wholeLayerTermTopology hlc U (Int.negSucc n)
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  let tDom : TopologicalSpace ((tateComplex (Rep.quotientToInvariants
      (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup))).X (Int.negSucc n)) :=
    tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n
  have hDomEval : ∀ g : Fin n → ((G ⧸ V.toSubgroup) ⧸
        quotOfQuot V.toSubgroup U.toSubgroup),
      @Continuous _ _ tDom tSub
        (fun x : (Fin n → ((G ⧸ V.toSubgroup) ⧸
            quotOfQuot V.toSubgroup U.toSubgroup)) →₀
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)) => x g) := by
    intro g
    exact (continuous_apply g).comp
      (@continuous_induced_dom _ _ (⇑eD) Pi.topologicalSpace)
  let L : ((Fin n → ((G ⧸ V.toSubgroup) ⧸
        quotOfQuot V.toSubgroup U.toSubgroup)) →₀
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))) →ₗ[k]
      ((Fin n → (G ⧸ U.toSubgroup)) →₀ (Rep.quotientToInvariants A U.toSubgroup)) :=
    (wholeInfTransTateTerm A hVU (Int.negSucc n)).hom
  have hLsingle : ∀ (y : Fin n → ((G ⧸ V.toSubgroup) ⧸
        quotOfQuot V.toSubgroup U.toSubgroup))
      (a : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V),
      L (Finsupp.single y a) = Finsupp.single (fun i => e (y i)) (φ a) :=
    fun y a => wholeInfTransTateTerm_negSucc_single A hVU n y a
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  have hcoord : (fun x : (Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) →₀
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)) =>
        (eC (⇑(wholeInfTransTateTerm A hVU (Int.negSucc n)).hom x)) t)
      = fun x => φ (x (fun i => e.symm (t i))) := by
    funext x
    change (eC (L x)) t = φ (x (fun i => e.symm (t i)))
    have hEC : ∀ (f : (Fin n → (G ⧸ U.toSubgroup)) →₀ (Rep.quotientToInvariants A U.toSubgroup))
        (s : Fin n → (G ⧸ U.toSubgroup)), eC f s = f s := fun _ _ => rfl
    conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (fun i => e.symm (t i))]
    · have hpos : (fun i => e (e.symm (t i))) = t := by
        funext i; simp only [MulEquiv.apply_symm_apply]
      rw [hLsingle, hEC, hpos, Finsupp.single_eq_same]
    · intro y _ hy
      rw [hLsingle, hEC]
      apply Finsupp.single_eq_of_ne
      intro hcontr
      apply hy
      funext i
      have hi : t i = e (y i) := congrFun hcontr i
      rw [hi, MulEquiv.symm_apply_apply]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  exact (wholeDeflTargetCoeffTopology_continuous_coeffIso A hlc hVU).comp
    (hDomEval (fun i => e.symm (t i)))

end WholeTransitionLiftContinuity

section WholeTransitionLiftAssembly

open CFT.Foundations

variable (A)
include hVU

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the whole-layer term-level transition lift** (`cf:flexibility`,
whole layer, `i ≤ -1`).  The explicit term-level lift `wholeTransitionLift` of the
profinite Tate transition is the six-factor `ModuleCat` composite
`wholeTransitionLiftComp` (at `i = Int.negSucc n`); its underlying function is, by
`ModuleCat.hom_comp`, the composition of the six factors' underlying functions.
Continuity assembles from the four structural reindexing factors (generic
`tateNegRestrictionTopology_continuous_reindex_inv/_tateNegTermHom/_tateNegTermInv/
_reindex_hom` of `FlexibilityLayerCompact.lean`, instantiated at
`M = Rep.quotientToInvariants A V.toSubgroup` and
`M = Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuot V.toSubgroup U.toSubgroup)`),
the whole-layer deflation chains factor
(`wholeDeflTargetTopology_continuous_deflationChainsTerm`, child `-4-1-1-2`) and
the whole-layer third-iso Tate factor
(`wholeLayerTermTopology_continuous_wholeInfTransTateTerm`, child `-4-1-1-2`).
Whole-layer analogue of `flexTransitionLift_continuous`; this is the `hcont`
hypothesis of `wholeLayerLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:flexibility (whole-layer transition maps continuous, i ≤ -1)
-- Long proof (≈46 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the lift is the six-factor composite, so its continuity is
--   the composite of six continuity facts, after the topology `let`s on the five intermediate
--   carriers and the `cast` reindexing to `Int.negSucc`.
-- * General lemma to extract, or a construction to fix?  The factor continuities are extracted
--   (`tateNegRestrictionTopology_continuous_*`, `wholeDeflTargetTopology_continuous_*`,
--   `wholeLayerTermTopology_continuous_wholeInfTransTateTerm`); only the composition is here.
-- * Strategy suboptimal or circular?  Neither.
lemma wholeTransitionLift_continuous (i : ℤ) (hi : i ≤ -1) :
    @Continuous _ _ (wholeLayerTermTopology hlc V i) (wholeLayerTermTopology hlc U i)
      ⇑(wholeTransitionLift A hVU i hi) := by
  -- write `i = Int.negSucc n`, where `wholeTransitionLift` is the six-factor composite
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  -- unfold the internal degree cast: `wholeTransitionLift = wholeTransitionLiftComp.hom`
  have hfun : ⇑(wholeTransitionLift A hVU (Int.negSucc n) hi)
      = ⇑(wholeTransitionLiftComp A hVU n).hom := by
    rw [wholeTransitionLift_eq A hVU n hi]; rfl
  rw [hfun]
  -- register the seven term topologies (endpoints + the five intermediate carriers)
  let := wholeLayerTermTopology hlc V (Int.negSucc n)
  let := wholeLayerTermTopology hlc U (Int.negSucc n)
  let := tateNegRestrictionTopology (Rep.quotientToInvariants A V.toSubgroup) n
    (wholeLayerTermTopology hlc V (Int.negSucc n))
  let := chainsTermTopology (Rep.quotientToInvariants A V.toSubgroup)
      (wholeLayerCoeffTopology hlc V) n
  let := chainsTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n
  let := tateNegRestrictionTopology (Rep.quotientToInvariants
      (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) n
    (tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n)
  let := tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n
  -- per-factor continuities threading the intermediate term topologies
  have f1 := tateNegRestrictionTopology_continuous_reindex_inv
      (Rep.quotientToInvariants A V.toSubgroup) n
    (wholeLayerTermTopology hlc V (Int.negSucc n))
  have f2 := tateNegRestrictionTopology_continuous_tateNegTermHom
      (Rep.quotientToInvariants A V.toSubgroup) n
    (wholeLayerTermTopology hlc V (Int.negSucc n))
  have f3 := wholeDeflTargetTopology_continuous_deflationChainsTerm A hlc hVU n
  have f4 := tateNegRestrictionTopology_continuous_tateNegTermInv
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) n
    (tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n)
  have f5 := tateNegRestrictionTopology_continuous_reindex_hom
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) n
    (tateNegTermTopology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (wholeDeflTargetCoeffTopology A hlc hVU) n)
  have f6 := wholeLayerTermTopology_continuous_wholeInfTransTateTerm A hlc hVU n
  -- `ModuleCat.hom_comp` turns the composite's underlying function into the
  -- composition of the six factors' underlying functions
  simp only [wholeTransitionLiftComp, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact f6.comp (f5.comp (f4.comp (f3.comp (f2.comp f1))))

end WholeTransitionLiftAssembly

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the profinite Tate transition on the whole-layer Tate layer**
(`cf:flexibility`, general-degree, whole layer, `i = -(n+1)`).  For `V ≤ U` open
normal and `[IsLevelCompact A]`, the categorical profinite Tate transition
`tateProfiniteTransition A hVU i hi : Θⁱ(G/V, A^V) ⟶ Θⁱ(G/U, A^U)` is continuous
for the compact-Hausdorff whole-layer Tate-layer topology `wholeLayerLayerTopology`
on source and target.  This is the whole-layer analogue of
`FlexibilityLayerCompact.lean`'s `flexLayer_continuous_transition`: descend the
transition to the term level via `tateNegLayerPresentation`, lift it to a
continuous term-level chain map using the term-continuity deliverables of
`...-1-2`, pass to cycles and to the `Zⁱ/Bⁱ` quotient, and transport across the
homology-model equivalence.  It is the genuine analytic content of the
transition-continuity package (the transport of it to the homology carrier is the
cheap homeomorphism-conjugation done in `layerNormTransitionHomology_continuous`). -/
-- blueprint.tex cf:flexibility (whole-layer Tate transition continuous, i = -(n+1))
theorem wholeLayerLayer_continuous_tateProfiniteTransition (i : ℤ) (hi : i ≤ 0) :
    @Continuous _ _ (wholeLayerLayerTopology hlc V i) (wholeLayerLayerTopology hlc U i)
      ⇑(CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom :=
  -- `wholeLayerLayerTopology` and `wholeLayerTopology` are the induced topologies
  -- of `wholeLayerHomologyEquiv` on `wholeLayerQuotTopology`/`wholeQuotTopology`,
  -- which unfold (through the reducible term/cycles/coeff topology defs, all
  -- pinned to `hlc.topology`) to definitionally identical topologies; the full
  -- `i ≤ 0` layer-topology continuity is already proved in
  -- `TateTransitionContinuity.lean`.
  tateProfiniteTransition_continuous A V U hVU hlc i hi

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the whole-layer homology-carrier norm-transition**
(`cf:flexibility`, general-degree, whole layer).  For `V ≤ U` open normal and
`[IsLevelCompact A]`, the homology-carrier norm-transition
`layerNormTransitionHomology hVU n : Hₙ(G/V, A^V) ⟶ Hₙ(G/U, A^U)` is continuous
for `homologyCarrierTopology` on source and target.  Whole-layer analogue of
`flexLayer_continuous_transition`, obtained by transporting the whole-layer Tate
transition continuity `wholeLayerLayer_continuous_tateProfiniteTransition` (at
`i = -(n+1)`) across the two presentation homeomorphisms `homologyCarrierEquiv`
(inducing by `rfl`), using the transition naturality square
`tateNegLayerPresentation_transition_conj` to identify the conjugate of the
carrier map with the Tate-layer transition. -/
-- blueprint.tex cf:flexibility (whole-layer homology-carrier transition continuous)
-- Long proof (≈48 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the four topology `let`s, the two presentation
--   homeomorphisms (`homologyCarrierEquiv`, inducing by construction) and the transition
--   naturality square `tateNegLayerPresentation_transition_conj`, one step each.
-- * General lemma to extract, or a construction to fix?  No: the square and the Tate-layer
--   continuity are already separate lemmas; this is their conjugation.
-- * Strategy suboptimal or circular?  Neither.
theorem layerNormTransitionHomology_continuous :
    @Continuous _ _ (homologyCarrierTopology hlc V n) (homologyCarrierTopology hlc U n)
      ⇑(layerNormTransitionHomology (A := A) hVU n).hom := by
  have hi : (-((n : ℤ) + 1)) ≤ 0 := by omega
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerLayerTopology hlc V (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  let tCU : TopologicalSpace (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
    homologyCarrierTopology hlc U n
  -- The two presentation homeomorphisms (inducing by `rfl`).
  have heV : @Continuous _ _ tCV tLV ⇑(homologyCarrierEquiv (A := A) V n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (homologyCarrierEquiv (A := A) V n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(homologyCarrierEquiv (A := A) U n) :=
    (Equiv.toHomeomorphOfIsInducing
      (homologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).symm.continuous
  -- The Tate-layer transition is continuous (the analytic content, child task).
  have hmid : @Continuous _ _ tLV tLU
      ⇑(CFT.ProfiniteCohomology.tateProfiniteTransition A hVU (-((n : ℤ) + 1)) hi).hom :=
    wholeLayerLayer_continuous_tateProfiniteTransition hlc hVU (-((n : ℤ) + 1)) hi
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (homologyCarrierEquiv (A := A) U n)
        ((CFT.ProfiniteCohomology.tateProfiniteTransition A hVU (-((n : ℤ) + 1)) hi).hom
          ((homologyCarrierEquiv (A := A) V n).symm x))) :=
    (heU.comp hmid).comp heV
  -- Function-level conjugation from the transition naturality square.
  have hconj := tateNegLayerPresentation_transition_conj (A := A) hVU (-((n : ℤ) + 1)) hi n rfl
  -- The presentation `AddEquiv` coercions are the presentation iso's `hom`/`inv` (by `rfl`).
  have coeU : ∀ z, (homologyCarrierEquiv (A := A) U n) z
      = (tateNegLayerPresentation (A := A) U (-((n : ℤ) + 1)) n rfl).hom.hom z := fun _ => rfl
  have coeVsymm : ∀ x, (homologyCarrierEquiv (A := A) V n).symm x
      = (tateNegLayerPresentation (A := A) V (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj
          (Rep.quotientToInvariants A V.toSubgroup) ⟶
        groupHomology (Rep.quotientToInvariants A U.toSubgroup) n =>
      m.hom ((tateNegLayerPresentation (A := A) V (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `happ : presU.hom.hom (tateProf.hom (presV.inv.hom x))`
  --        `= layerNorm.hom (presV.hom.hom (presV.inv.hom x))`
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end TransitionContinuity

end CFT.ClassFormations
