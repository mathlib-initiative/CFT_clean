/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationTermCompactNegOne

/-!
# Part 9: layer-level presentation legs for the degree-`(-1)` deflation continuity

This module isolates the three continuity legs used to bridge the term-level norm
continuity `interTermTopology_continuous_coeffNormNormKer`
(`DeflationTermCompactNegOne.lean`) up to the layer-level continuity of the
degree-`(-1)` deflation transition (blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`), mirroring the degree-`0` proof
`interLayerTopology_continuous_deflationTateZero` (`DeflationTermCompact.lean`).

The degree-`(-1)` deflation is presented on the modified-homology quotients
`Ĥ⁻¹(G/X, A^X) ≅ {}_{N_{G/X}}(A^X) / I_{G/X} A^X`
(`modifiedHomologyZeroIsoTateNegOne`), and its conjugated form
`deflationTateNegOne_conj` exhibits the underlying arrow as the `Submodule.mapQ`
induced by the coefficient norm on norm kernels
`coeffNormNormKer (Rep.quotientToInvariants A V) (quotOfQuot V U)`.  We topologise the two
quotients `{}_{N}(-)/I(-)` by the quotient (`coinduced`) topology of the
per-layer norm-kernel **subspace** topologies used by the term lemma:

* `negOnePresTopoWhole` on `Ĥ⁻¹(G/V, A^V)`'s presentation, coinduced by the
  augmentation-submodule quotient map from the subspace of `flexFactorTopology
  hlc V`;
* `negOnePresTopoInter` on the intermediate presentation, coinduced from the
  subspace of `flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U)`.

The three legs are then:

* `negOnePres_continuous_mapQ` — the `Submodule.mapQ` (middle) leg, **proved here**
  by descending `interTermTopology_continuous_coeffNormNormKer` through the two
  quotient maps;
* `negOnePres_continuous_source` — the source presentation-iso leg
  `(modifiedHomologyZeroIsoTateNegOne (A^V)).inv`, deferred to
  `class-formations-6-5-5-5-2-4-1-1`;
* `negOnePres_continuous_target` — the target presentation-iso leg
  `(modifiedHomologyZeroIsoTateNegOne ((A^V)^{U/V})).hom`, deferred to
  `class-formations-6-5-5-5-2-4-1-2`.

The assembly `interLayerTopology_continuous_deflationNegOne`
(`TateTransitionContinuity.lean`) composes these three legs.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).  A named module-local
-- instance replaces `port-source`'s file-level `attribute [local instance] Fintype.ofFinite`
-- (PORT_STANDARD.md rule 1).
private noncomputable local instance instFintypeOfFiniteDeflationLayerNegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep k G) (V U : OpenNormalSubgroup G)

/-- **Presentation quotient topology on the source layer `Ĥ⁻¹(G/V, A^V)`**
(degree `-1`).  The modified-homology presentation
`modifiedHomologyZero (A^V) = {}_{N_{G/V}}(A^V) / I_{G/V}(A^V)` is given the
quotient (`coinduced`) topology of the norm-kernel subspace topology
`induced Subtype.val (flexFactorTopology hlc V)` under the augmentation-submodule
quotient map. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 source presentation
@[reducible] noncomputable def negOnePresTopoWhole (hlc : IsLevelCompact A) :
    TopologicalSpace (modifiedHomologyZero (Rep.quotientToInvariants A V.toSubgroup)) :=
  TopologicalSpace.coinduced
    ⇑((Representation.Coinvariants.ker (Rep.quotientToInvariants A V.toSubgroup).ρ).comap
        (CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A V.toSubgroup)).subtype).mkQ
    (TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc V))

/-- **Presentation quotient topology on the intermediate layer
`Ĥ⁻¹((G/V)/(U/V), (A^V)^{U/V})`** (degree `-1`).  Quotient (`coinduced`) topology
of the norm-kernel subspace topology
`induced Subtype.val (flexFactorTopology (interLevelCompact A V hlc)
(quotOfQuotONS V U))` under the augmentation-submodule quotient map. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 intermediate presentation
@[reducible] noncomputable def negOnePresTopoInter (hlc : IsLevelCompact A) :
    TopologicalSpace (modifiedHomologyZero
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))) :=
  TopologicalSpace.coinduced
    ⇑((Representation.Coinvariants.ker
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).ρ).comap
        (CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants
            (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))).subtype).mkQ
    (TopologicalSpace.induced (Subtype.val)
      (flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U)))

omit [TotallyDisconnectedSpace G] in
/-- **Middle leg: continuity of the `Submodule.mapQ` induced by the coefficient
norm on norm kernels** (degree `-1`).  The conjugated deflation
(`deflationTateNegOne_conj`) is `Submodule.mapQ … (coeffNormNormKer (A^V) (U/V))`;
it is continuous for the two presentation quotient topologies.  Proved by
descending the term-level norm continuity
`interTermTopology_continuous_coeffNormNormKer` through the two augmentation
quotient maps: out of the source `coinduced` topology continuity reduces to
continuity of `mkQ ∘ coeffNormNormKer`, which factors as the (continuous into
`coinduced`) target quotient map composed with the term-level norm. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 middle (mapQ) leg
theorem negOnePres_continuous_mapQ (hlc : IsLevelCompact A) :
    @Continuous _ _ (negOnePresTopoWhole A V hlc) (negOnePresTopoInter A V U hlc)
      ⇑(Submodule.mapQ _ _
          (coeffNormNormKer (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup))
          (coeffNormNormKer_augmentation_le _ _)) := by
  let tKerV : TopologicalSpace ↥(CFT.ProfiniteCohomology.normKer
      (Rep.quotientToInvariants A V.toSubgroup)) :=
    TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc V)
  let tKerInt : TopologicalSpace ↥(CFT.ProfiniteCohomology.normKer
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))) :=
    TopologicalSpace.induced (Subtype.val)
      (flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U))
  let tQuotInt : TopologicalSpace (modifiedHomologyZero
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))) :=
    negOnePresTopoInter A V U hlc
  have hcnn : Continuous
      ⇑(coeffNormNormKer (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)) :=
    interTermTopology_continuous_coeffNormNormKer (A := A) V U hlc
  have hmk : Continuous
      ⇑((Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).ρ).comap
          (CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants
              (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).subtype).mkQ :=
    continuous_coinduced_rng
  exact continuous_coinduced_dom.2 ((hmk.comp hcnn).congr (fun x => rfl))

omit [TotallyDisconnectedSpace G] in
/-- **Source leg: continuity of the inverse source presentation iso**
`(modifiedHomologyZeroIsoTateNegOne (A^V)).inv` (degree `-1`), from the source
whole-layer topology `wholeLayerTopology hlc V (-1)` into the presentation
quotient topology `negOnePresTopoWhole`.

Deferred to `class-formations-6-5-5-5-2-4-1-1`: the source analogue of the
degree-`0` `continuous_tateCohomologyZeroIso_inv_interLayer`; the inverse
presentation iso is a continuous bijection from the compact
`wholeLayerTopology hlc V (-1)` to the Hausdorff presentation quotient, upgraded
by `Continuous.continuous_symm_of_equiv_compact_to_t2` from the forward
presentation continuity. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 source presentation compactness
-- Long proof (≈48 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: compactness is the image of the compact norm kernel under
--   the continuous surjection `mkQ`; half the lines pin the five topologies by `let`, the rest
--   prove `normKer (A^V)` closed as the preimage of `{0}` under the continuous layer norm.
-- * General lemma to extract, or a construction to fix?  The closedness block is the same
--   argument as `negOneKer_compactSpace`; a shared `normKer` closedness lemma for level-compact
--   layers would serve both, but the two are stated for different bundled topologies, so the
--   saving is a few lines.  No construction problem.
-- * Strategy suboptimal or circular?  Neither (compact image under a continuous surjection).
theorem negOnePresTopoWhole_compactSpace (hlc : IsLevelCompact A) :
    @CompactSpace _ (negOnePresTopoWhole A V hlc) := by
  -- The norm-kernel subspace `↥(normKer (A^V))` with the `flexFactorTopology`
  -- subspace topology is compact (`negOneKer_compactSpace`, using
  -- `ProfiniteCohomology.normKer (Rep.quotientToInvariants A V) = ClassFormations.normKer A V =
  -- ker (layerNorm A V)`). The presentation quotient carries the `coinduced`
  -- topology of the surjective augmentation quotient map `mkQ`, so it is the
  -- continuous image of a compact space, hence compact.
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  have hT2 : T2Space (Rep.quotientToInvariants A V.toSubgroup) := hlc.t2Space V.toOpenSubgroup
  have hCS : CompactSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      hlc.compactSpace V.toOpenSubgroup
  let tK : TopologicalSpace ↥(CFT.ProfiniteCohomology.normKer
      (Rep.quotientToInvariants A V.toSubgroup)) :=
    TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc V)
  let tQ : TopologicalSpace (modifiedHomologyZero (Rep.quotientToInvariants A V.toSubgroup)) :=
    negOnePresTopoWhole A V hlc
  -- `↥(normKer (A^V))` is closed in the compact Hausdorff layer `C^V`
  -- (kernel of the continuous norm `N_{G/V}`, `layerNorm_continuous`), hence
  -- compact for the subspace topology (mirror of `negOneKer_compactSpace`).
  have hcK : @CompactSpace _ tK := by
    have hclosed : IsClosed (SetLike.coe
        (CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A V.toSubgroup))
          : Set (Rep.quotientToInvariants A V.toSubgroup)) := by
      have hset : (SetLike.coe (CFT.ProfiniteCohomology.normKer
          (Rep.quotientToInvariants A V.toSubgroup))
          : Set (Rep.quotientToInvariants A V.toSubgroup))
          = (fun y : Rep.quotientToInvariants A V.toSubgroup => layerNorm A V y) ⁻¹' {0} := by
        ext y
        simp only [SetLike.mem_coe, CFT.ProfiniteCohomology.normKer, layerNorm,
          LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hset]
      exact (isClosed_singleton (x := (0 : Rep.quotientToInvariants A V.toSubgroup))).preimage
        (layerNorm_continuous hlc V)
    exact isCompact_iff_compactSpace.mp hclosed.isCompact
  have hsurj : Function.Surjective
      ⇑((Representation.Coinvariants.ker (Rep.quotientToInvariants A V.toSubgroup).ρ).comap
          (CFT.ProfiniteCohomology.normKer
              (Rep.quotientToInvariants A V.toSubgroup)).subtype).mkQ :=
    Submodule.mkQ_surjective _
  have hcont : @Continuous _ _ tK tQ
      ⇑((Representation.Coinvariants.ker (Rep.quotientToInvariants A V.toSubgroup).ρ).comap
          (CFT.ProfiniteCohomology.normKer
              (Rep.quotientToInvariants A V.toSubgroup)).subtype).mkQ :=
    continuous_coinduced_rng
  refine ⟨?_⟩
  have h := (@CompactSpace.isCompact_univ _ tK hcK).image hcont
  rw [Set.image_univ] at h
  convert h using 1
  exact (hsurj.range_eq).symm

/-- **The presentation short-complex iso** `(tateComplex (A^U)).sc (-1) ≅
normShortComplex (A^U)` used to build the degree-`(-1)` target lift.  It is the
composite of the canonical `isoSc'` (identifying `sc (-1)` with `sc' (-2) (-1) 0`)
with `tateComplexScNegOneIso`; its `.inv.τ₂` places a norm-kernel element at the
unique chain coordinate of the degree-`(-1)` Tate term (this way the value lands
in `(wholeLayerSc A U (-1)).X₂` by construction, avoiding the `tateComplex`
defeq). -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target presentation sc iso
@[implicit_reducible]
noncomputable def negOneTargetScIso (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] :
    (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc (-1) ≅
      CFT.ProfiniteCohomology.normShortComplex (Rep.quotientToInvariants A U.toSubgroup) :=
  ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).isoSc' (-2) (-1) 0 (by simp)
      (by simp)) ≪≫
    CFT.ProfiniteCohomology.tateComplexScNegOneIso (Rep.quotientToInvariants A U.toSubgroup)

omit [TotallyDisconnectedSpace G] in
/-- **Cocycle membership** for the degree-`(-1)` target-side lift.  For an element
`x` of the norm kernel `{}_{N_{G/U}}(A^U) = normKer (A^U)`, its image under
`(negOneTargetScIso A U).inv.τ₂` (the placement of `x` at the unique chain
coordinate) lands in the degree-`(-1)` whole-layer cocycles
`Z⁻¹ = wholeLayerCycles A U (-1) = ker ((tateComplex (A^U)).sc (-1)).g`.

The genuine cocycle content: the `.inv` presentation morphism is a chain map, so
its `comm₂₃` square conjugates the coefficient norm `Representation.norm` (whose
kernel is `normKer`) to the Tate norm (the `sc (-1)` outgoing differential); a
norm-kernel element therefore maps into the cocycles. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target cocycle membership
theorem negOneTargetLift_mem (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (x : ↥(CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A U.toSubgroup))) :
    (negOneTargetScIso A U).inv.τ₂.hom x.val ∈ wholeLayerCycles A U (-1) := by
  -- `hlc` is part of `port-source`'s statement but unused by the proof (TechDebt.md Part II §21:
  -- binder names are statement text, so it is kept and consumed here).
  have _ := hlc
  rw [LinearMap.mem_ker]
  -- The coefficient norm of `x.val` vanishes since `x ∈ normKer = ker (norm)`.
  have hx : (CFT.ProfiniteCohomology.normShortComplex
      (Rep.quotientToInvariants A U.toSubgroup)).g.hom x.val
      = 0 := by
    simp only [CFT.ProfiniteCohomology.normShortComplex]
    exact LinearMap.mem_ker.mp x.property
  -- `sc.g (inv.τ₂ x) = inv.τ₃ (normSc.g x) = inv.τ₃ 0 = 0` via the chain-map square.
  have h : (negOneTargetScIso A U).inv.τ₂ ≫ (wholeLayerSc A U (-1)).g
      = (CFT.ProfiniteCohomology.normShortComplex (Rep.quotientToInvariants A U.toSubgroup)).g ≫
        (negOneTargetScIso A U).inv.τ₃ :=
    (negOneTargetScIso A U).inv.comm₂₃
  rw [← ModuleCat.comp_apply, h, ModuleCat.comp_apply, hx, map_zero]

/-- **Cocycle-level lift `ι`** of the degree-`(-1)` target presentation iso
(`cf:universal-norms-lc`, deg `-1`), the `.hom` direction.  Sends a norm-kernel
element `x ∈ {}_{N_{G/U}}(A^U)` to the whole-layer cocycle
`Z⁻¹ = wholeLayerCycles A U (-1)` given by placing `x` at the unique chain
coordinate via `(negOneTargetScIso A U).inv.τ₂` (cocycle by
`negOneTargetLift_mem`). -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target cocycle-level lift
@[implicit_reducible]
noncomputable def negOneTargetLift (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (x : ↥(CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A U.toSubgroup))) :
    ↥(wholeLayerCycles A U (-1)) :=
  ⟨(negOneTargetScIso A U).inv.τ₂.hom x.val, negOneTargetLift_mem A hlc U x⟩

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the cocycle-level lift `ι`** (`cf:universal-norms-lc`, deg
`-1`, target `.hom` side).  The lift `negOneTargetLift` is continuous from the
norm-kernel subspace topology `induced Subtype.val (flexFactorTopology hlc U)`
into the whole-layer cocycle topology `wholeCyclesTopology hlc U (-1)`.

Route (mirror of the degree-`0` evaluation argument in
`exists_continuous_wholeLayerZeroLift`): both target and source cocycle
topologies are `Subtype.val`-induced, and the negative-degree term topology is a
`Finsupp.addEquivFunOnFinite`-transported product topology; peeling those induced
layers reduces continuity to continuity of the coordinate value
`x ↦ x.val`, which is `Subtype.val` for the shared `hlc.topology U` layer. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target lift continuity
theorem negOneTargetLift_continuous (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @Continuous _ _
      (TopologicalSpace.induced (Subtype.val)
        (flexFactorTopology hlc U))
      (wholeCyclesTopology hlc U (-1))
      (negOneTargetLift A hlc U) := by
  let tK : TopologicalSpace ↥(CFT.ProfiniteCohomology.normKer
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc U)
  let tCoeff : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      wholeCoeffTopology hlc U
  -- Reduce continuity into `wholeCyclesTopology = induced Subtype.val (wholeTermTopology (-1))`.
  refine continuous_induced_rng.mpr ?_
  -- `wholeTermTopology (A^U) (-1) = negSucc 0` is `Finsupp.addEquivFunOnFinite`-induced.
  refine continuous_induced_rng.mpr ?_
  -- Continuity into the product: continuity of each coordinate `x ↦ x.val`.
  refine continuous_pi (fun c => ?_)
  have hval : @Continuous _ _ tK (wholeCoeffTopology hlc U)
      (fun x : ↥(CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A U.toSubgroup)) =>
        (x.val : Rep.quotientToInvariants A U.toSubgroup)) :=
    @continuous_induced_dom _ _ (Subtype.val) (wholeCoeffTopology hlc U)
  refine hval.congr (fun x => ?_)
  -- Remaining: the `c`-coordinate of `inv.τ₂ x.val` (a `Finsupp`) equals `x.val`.
  -- After `simp`/`erw` this reduces to
  --   `x.val = addEquivFunOnFinite (↑(uniqueLinearEquiv default).symm x.val) c`,
  -- i.e. `Finsupp.uniqueLinearEquiv_symm_apply_apply`; the only obstruction is an
  -- instance diamond between the two presentations of `(A^U)`'s module
  -- (`↑(Rep.quotientToInvariants A U)` vs `↥(invariants (A.ρ.comp U.subtype))`) exposed by
  -- `ModuleCat.hom_ofHom`, which blocks the final defeq.  Deferred; see notes.
  change x.val = Finsupp.addEquivFunOnFinite ((negOneTargetScIso A U).inv.τ₂.hom x.val) c
  -- `negOneTargetScIso.inv.τ₂` is `chainsIso₀.inv` (the `isoSc'` middle is the identity).
  have hτ : (negOneTargetScIso A U).inv.τ₂.hom x.val
      = (groupHomology.chainsIso₀ (Rep.quotientToInvariants A U.toSubgroup)).inv.hom x.val := by
    simp only [negOneTargetScIso, ShortComplex.comp_τ₂, ModuleCat.hom_comp,
      LinearMap.comp_apply, Iso.trans_inv, CFT.ProfiniteCohomology.tateComplexScNegOneIso]
    rfl
  rw [hτ]
  -- `chainsIso₀.inv = (uniqueLinearEquiv default).symm`; `addEquivFunOnFinite _ c`
  -- is the `c`-coordinate, and `(uniqueLinearEquiv default).symm x.val` has value
  -- `x.val` at every coordinate (`uniqueLinearEquiv_symm_apply_apply`).
  change (x.val : (Rep.quotientToInvariants A U.toSubgroup).V)
      = (groupHomology.chainsIso₀ (Rep.quotientToInvariants A U.toSubgroup)).inv.hom x.val c
  simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe, Finsupp.uniqueLinearEquiv_symm_apply_apply]

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local re-derivation of the private helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'` of `WholeLayerCompact.lean`
(private there), mirroring the copies in `DeflationTermCompact.lean` /
`RestrictedDeflationNeg.lean`. -/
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

omit [TotallyDisconnectedSpace G] in
/-- **Cocycle-level continuous lift + descent identity** for the degree-`(-1)`
forward presentation iso, `.hom` direction (`cf:universal-norms-lc`, deg `-1`).
There is a continuous cocycle-level lift `ι : {}_{N_{G/U}}(A^U) → Z⁻¹` whose
descent through `wholeLayerHomologyEquiv` identifies
`modifiedHomologyZeroIsoTateNegOne.hom ∘ mkQ` with `B⁻¹.mkQ ∘ ι`, where `mkQ` is
the augmentation-submodule quotient map from `normKer` used in
`negOnePresTopoWhole`.  This packages the genuine cocycle-level content of the
forward target presentation iso, mirroring the degree-`0`
`exists_continuous_wholeLayerZeroLift`.

Consumed by `class-formations-6-5-5-5-2-4-1-3-2` to discharge the plumbing lemma
`negOnePres_continuous_hom_wholeLayer`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target continuous lift + descent
theorem exists_continuous_negOneTargetLift (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    ∃ ι : ↥(CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A U.toSubgroup)) →
        ↥(wholeLayerCycles A U (-1)),
      (@Continuous _ _
        (TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc U))
        (wholeCyclesTopology hlc U (-1)) ι) ∧
      (∀ x : ↥(CFT.ProfiniteCohomology.normKer (Rep.quotientToInvariants A U.toSubgroup)),
        ⇑(wholeLayerHomologyEquiv A U (-1))
            (⇑(modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U.toSubgroup)).hom.hom
              (((Representation.Coinvariants.ker (Rep.quotientToInvariants A U.toSubgroup).ρ).comap
                  (CFT.ProfiniteCohomology.normKer
                      (Rep.quotientToInvariants A U.toSubgroup)).subtype).mkQ x))
          = Submodule.Quotient.mk (ι x)) := by
  refine ⟨negOneTargetLift A hlc U, negOneTargetLift_continuous A hlc U, ?_⟩
  intro x
  -- `x` (an element of `normKer = ker (Representation.norm)`) *is* a cocycle of
  -- `normShortComplex` (whose outgoing map is the coefficient norm), definitionally.
  set z : LinearMap.ker
      (CFT.ProfiniteCohomology.normShortComplex (Rep.quotientToInvariants A U.toSubgroup)).g.hom :=
          x with hzdef
  -- Cocycle membership for the target lift.
  have hz : (negOneTargetScIso A U).inv.τ₂.hom z.val ∈
      LinearMap.ker (wholeLayerSc A U (-1)).g.hom := negOneTargetLift_mem A hlc U x
  -- Concrete `Z⁻¹/B⁻¹` homology-map identity for the chain map `negOneTargetScIso.inv`.
  have key := moduleCatHomologyIso_hom_homologyMap_mkQ'' (negOneTargetScIso A U).inv z hz
  -- Elementwise unfolding of the presentation iso applied to `mkQ x` (defeq: the composite
  -- `.hom` is the composition of the component `.hom`s, `modifiedHomologyZeroIsoNormShortComplexH`
  -- sends `mkQ x` to `mk z`, and `homologyIsoSc'.inv = homologyMap (isoSc'.inv)`).
  have hunfold : (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants A U.toSubgroup)).hom.hom
        (((Representation.Coinvariants.ker (Rep.quotientToInvariants A U.toSubgroup).ρ).comap
            (CFT.ProfiniteCohomology.normKer
                (Rep.quotientToInvariants A U.toSubgroup)).subtype).mkQ x)
      = (ShortComplex.homologyMap
            ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).isoSc'
              (-2) (-1) 0 (by simp) (by simp)).inv).hom
          ((ShortComplex.homologyMap (tateComplexScNegOneIso
              (Rep.quotientToInvariants A U.toSubgroup)).inv).hom
            ((CFT.ProfiniteCohomology.normShortComplex
                (Rep.quotientToInvariants A U.toSubgroup)).moduleCatHomologyIso.inv.hom
              (Submodule.Quotient.mk z))) := rfl
  -- Assemble.
  rw [hunfold, ← ModuleCat.comp_apply, ← ShortComplex.homologyMap_comp, ← Iso.trans_inv,
    ← negOneTargetScIso]
  change (wholeLayerSc A U (-1)).moduleCatHomologyIso.hom.hom _
    = Submodule.Quotient.mk (negOneTargetLift A hlc U x)
  rw [key]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **General whole-layer forward presentation-iso continuity** (degree `-1`).
The forward modified-homology presentation iso
`(modifiedHomologyZeroIsoTateNegOne (A^U)).hom` is continuous from the
presentation quotient topology `negOnePresTopoWhole A U hlc` (the `coinduced`
topology of the norm-kernel subspace of `flexFactorTopology hlc U`) into the
concrete homology-model whole-layer topology `wholeLayerTopology hlc U (-1)`, for
*arbitrary* level-compact `A` and open normal `U`.

This is the degree-`(-1)` analogue of the degree-`0`
`continuous_tateCohomologyZeroIso_hom_wholeLayer`, but for the OPPOSITE iso
direction: here `.hom` runs presentation (`coinduced`) → homology model
(`wholeLayerTopology`, the induced `wholeLayerHomologyEquiv` topology on the
concrete `Z⁻¹/B⁻¹` model).  Route: `continuous_coinduced_dom` reduces continuity
out of the presentation topology to continuity of `iso.hom ∘ mkQ` from the
norm-kernel subspace; `continuous_induced_rng` reduces continuity into
`wholeLayerTopology` to continuity of `wholeLayerHomologyEquiv (-1) ∘ iso.hom ∘
mkQ` into `wholeQuotTopology hlc U (-1)`; that composite is identified with
`Bⁱ.mkQ ∘ ι` for the cocycle-level lift `ι : normKer (A^U) →
wholeLayerCycles (A^U) (-1)` (the `exists_continuous_negOneTargetLift` helper,
deferred to `class-formations-6-5-5-5-2-4-1-3-1`), which is continuous.

Both sibling legs instantiate this lemma:
* the target leg `negOnePres_continuous_target` at
  `(Rep.quotientToInvariants A V, quotOfQuotONS V U, interLevelCompact A V hlc)` (definitional);
* the forward source leg `negOnePres_continuous_source_forward` at `(A, V)`.

Proof deferred to `class-formations-6-5-5-5-2-4-1-3-2` (topology-transport
plumbing consuming the lift helper). -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 forward presentation leg (general)
theorem negOnePres_continuous_hom_wholeLayer (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (negOnePresTopoWhole A U hlc) (wholeLayerTopology hlc U (-1))
      ⇑(modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U.toSubgroup)).hom.hom := by
  obtain ⟨ι, hιc, hdesc⟩ := exists_continuous_negOneTargetLift A hlc U
  let tKer : TopologicalSpace ↥(CFT.ProfiniteCohomology.normKer
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc U)
  let tCyc : TopologicalSpace ↥(wholeLayerCycles A U (-1)) := wholeCyclesTopology hlc U (-1)
  let tQ : TopologicalSpace (wholeLayerQuot A U (-1)) := wholeQuotTopology hlc U (-1)
  -- Reduce continuity out of the coinduced presentation topology to continuity of
  -- `iso.hom ∘ mkQ` from the norm-kernel subspace topology.
  refine continuous_coinduced_dom.2 ?_
  -- Reduce continuity into `wholeLayerTopology = induced wholeLayerHomologyEquiv`
  -- to continuity of `wholeLayerHomologyEquiv ∘ iso.hom ∘ mkQ` into `wholeQuotTopology`.
  refine continuous_induced_rng.mpr ?_
  -- `Bⁱ.mkQ` is continuous into `wholeQuotTopology`; `ι` is continuous by `hιc`.
  have hmk : @Continuous _ _ tCyc tQ
      (Submodule.Quotient.mk : ↥(wholeLayerCycles A U (-1)) → wholeLayerQuot A U (-1)) :=
    continuous_quot_mk
  have hcomp : @Continuous _ _ tKer tQ (fun x => Submodule.Quotient.mk (ι x)) :=
    hmk.comp hιc
  -- Rewrite the composite as `Bⁱ.mkQ ∘ ι` via the descent equation `hdesc`.
  exact hcomp.congr (fun x => (hdesc x).symm)

omit [TotallyDisconnectedSpace G] in
/-- **Target leg: continuity of the target presentation iso**
`(modifiedHomologyZeroIsoTateNegOne ((A^V)^{U/V})).hom` (degree `-1`), from the
intermediate presentation quotient topology `negOnePresTopoInter` into the
intermediate layer topology `interLayerTopology A V U hlc (-1)`.

Proved (`class-formations-6-5-5-5-2-4-1-2`) as the general whole-layer forward
continuity lemma `negOnePres_continuous_hom_wholeLayer` instantiated at the
intermediate group: `negOnePresTopoInter A V U hlc` is defeq
`negOnePresTopoWhole (Rep.quotientToInvariants A V) (quotOfQuotONS V U)
(interLevelCompact A V hlc)`,
`interLayerTopology A V U hlc (-1)` is defeq
`wholeLayerTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (-1)`, and
`(quotOfQuotONS V U).toSubgroup = quotOfQuot V U` by `def`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 target presentation leg
theorem negOnePres_continuous_target (hlc : IsLevelCompact A) :
    @Continuous _ _ (negOnePresTopoInter A V U hlc) (interLayerTopology A V U hlc (-1))
      ⇑(modifiedHomologyZeroIsoTateNegOne
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup))).hom.hom :=
  negOnePres_continuous_hom_wholeLayer (A := Rep.quotientToInvariants A V.toSubgroup)
    (interLevelCompact A V hlc) (quotOfQuotONS V U)

omit [TotallyDisconnectedSpace G] in
/-- **Forward source presentation-iso continuity** (degree `-1`).  The forward
presentation iso `(modifiedHomologyZeroIsoTateNegOne (A^V)).hom` is continuous
from the presentation quotient topology `negOnePresTopoWhole` into the source
whole-layer topology `wholeLayerTopology hlc V (-1)`.  It is the `U := V`
instance of the general whole-layer forward-continuity lemma
`negOnePres_continuous_hom_wholeLayer`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 forward source presentation leg
theorem negOnePres_continuous_source_forward (hlc : IsLevelCompact A) :
    @Continuous _ _ (negOnePresTopoWhole A V hlc) (wholeLayerTopology hlc V (-1))
      ⇑(modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A V.toSubgroup)).hom.hom :=
  negOnePres_continuous_hom_wholeLayer A hlc V

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:universal-norms-lc (7268–7302), degree -1 source presentation leg
theorem negOnePres_continuous_source (hlc : IsLevelCompact A) :
    @Continuous _ _ (wholeLayerTopology hlc V (-1)) (negOnePresTopoWhole A V hlc)
      ⇑(modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A V.toSubgroup)).inv.hom := by
  -- Compact→T2 homeomorphism inversion (mirror of the degree-`0`
  -- `continuous_tateCohomologyZeroIso_inv_interLayer`): the forward presentation
  -- iso `hom` is a continuous bijection from the compact presentation quotient
  -- (`negOnePresTopoWhole_compactSpace`) to the Hausdorff whole-layer topology
  -- (`wholeLayerTopology_t2Space`), so its inverse `inv` is continuous.
  set C := Rep.quotientToInvariants A V.toSubgroup with hC
  let tPres : TopologicalSpace (modifiedHomologyZero C) := negOnePresTopoWhole A V hlc
  let tTate : TopologicalSpace ((_root_.tateCohomologyFunctor (-1)).obj C) :=
    wholeLayerTopology hlc V (-1)
  have hcompact : @CompactSpace _ tPres := negOnePresTopoWhole_compactSpace A V hlc
  have hT2 : @T2Space _ tTate := wholeLayerTopology_t2Space hlc V (-1)
  have hhom : @Continuous _ _ tPres tTate
      ⇑(modifiedHomologyZeroIsoTateNegOne C).hom.hom :=
    negOnePres_continuous_source_forward A V hlc
  let e : modifiedHomologyZero C ≃ (_root_.tateCohomologyFunctor (-1)).obj C :=
    { toFun := ⇑(modifiedHomologyZeroIsoTateNegOne C).hom.hom
      invFun := ⇑(modifiedHomologyZeroIsoTateNegOne C).inv.hom
      left_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      right_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] }
  exact @Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ tPres tTate hcompact hT2 e hhom

end CFT.ClassFormations
