/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero


/-!
# Part 9: residual-`A(U)`-side compact-Hausdorff layer API for the `i = -1` quotient

This module builds the degree-`(-1)`, residual-`A(U)`-side compact-Hausdorff
**layer** API for the norm kernel
`{}_{N_{G/U}}A(U) = ContinuousCohomology.normKer (F.residualRep U)`
and its augmentation submodule, feeding the norm-kernel-quotient König fibre
system (blueprint `\label{cf:flexibility}`, blueprint.tex ~7404–7427).

It is the degree-`(-1)` residual analogue of
`DegreeZeroFlexibilityResidualCompact.lean` (`flexResidualInvariantsTopology`,
`flexResidualInvariants_compactSpace`, `flexResidualInvariants_t2Space`,
`residualNormSubmodule_isClosed`) and of the universal-`A^U`-side norm-kernel
facts in `NegOneFibreSystem.lean` (`negOneKerTopology`, `negOneKer_compactSpace`,
`negOneKer_t2Space`, `augSub_isClosed`), transported onto the flexible residual
layer `A(U) = F.residualRep U`.

## Closedness premise

As everywhere in the flexible-family compactness API, compactness of `A(U)`
genuinely needs topological closedness of `A(U) ⊆ A^U`.  The bundled
`FlexibleFamily` structure supplies this through its `sub_isClosed` field, which
`F.hcl hlc` repackages as the `hcl` premise consumed by
`flexCoeffTopology_compactSpace`.  So the signatures here carry only
`hlc : IsLevelCompact A` and derive closedness internally via `F.hcl hlc` — no
extra hypothesis.

## Main definitions and results

* `negOneQuotKerTopology hlc F U` — the subspace topology on
  `↥(ContinuousCohomology.normKer (F.residualRep U))`, induced from `flexCoeffTopology hlc F U`
  through the inclusion `ContinuousCohomology.normKer (F.residualRep U) ↪ A(U)`.
* `negOneQuotKer_compactSpace`, `negOneQuotKer_t2Space`.
* `residualCoinvariantsKer_isClosed` — the augmentation submodule
  `Coinvariants.ker (F.residualRep U).ρ` is closed in the compact Hausdorff
  `A(U)` (residual analogue of `augSub_isClosed`).
* `negOneQuotAugSub_isClosed` — the augmentation submodule pulled back into the
  norm kernel is closed for `negOneQuotKerTopology`.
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

/-! ## The residual coset-sum map and closedness of the augmentation submodule -/

/-- The residual coset-sum map
`(x_σ)_σ ↦ ∑_{σ ∈ G/U} ((F.residualRep U).ρ σ (x_σ) − x_σ)` from the finite
product `∏_{σ ∈ G/U} A(U)` into `A(U)`.  Each summand `ρ σ (x_σ) − x_σ` is a
defining generator of `Coinvariants.ker (F.residualRep U).ρ`, so its range is
exactly that augmentation submodule.  Residual-sub analogue of `flexFU`. -/
-- blueprint.tex cf:flexibility (residual coset-sum map, i = -1)
noncomputable def resCosetSum :
    (G ⧸ U.toSubgroup → ↥(F.residualRep U)) → ↥(F.residualRep U) := fun x =>
  ∑ σ : G ⧸ U.toSubgroup, ((F.residualRep U).ρ σ (x σ) - x σ)

/-- The defining formula of `resCosetSum`, the API consumers rewrite with instead of unfolding. -/
theorem resCosetSum_apply (x : G ⧸ U.toSubgroup → ↥(F.residualRep U)) :
    resCosetSum F U x = ∑ σ : G ⧸ U.toSubgroup, ((F.residualRep U).ρ σ (x σ) - x σ) :=
  rfl

/-- **The range of the residual coset-sum map is exactly the augmentation
submodule** `Coinvariants.ker (F.residualRep U).ρ`.

`⊇`: each summand `ρ σ (x_σ) − x_σ` is a generator (`Coinvariants.sub_mem_ker`),
so the finite sum lies in the submodule.  `⊆`: by `Submodule.span` induction on
the defining generators `ρ g y − y`, each hit by the family supported at the
single coset `g` (`Pi.single`); additivity/`k`-linearity extend over the span.
Residual-sub analogue of `augSub_mem_flexFV_image` at `V = U`. -/
-- blueprint.tex cf:flexibility (range of residual coset-sum = augmentation submodule)
theorem range_resCosetSum :
    Set.range (resCosetSum F U) = SetLike.coe (Coinvariants.ker (F.residualRep U).ρ) := by
  classical
  ext w
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨x, rfl⟩
    rw [resCosetSum_apply]
    exact Submodule.sum_mem _ (fun σ _ => Coinvariants.sub_mem_ker σ (x σ))
  · intro hw
    rw [Coinvariants.ker] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨⟨g, y⟩, rfl⟩ := hz
        refine ⟨Pi.single g y, ?_⟩
        rw [resCosetSum_apply, Finset.sum_eq_single g
          (fun σ _ hσ => by rw [Pi.single_eq_of_ne hσ, map_zero, sub_zero])
          (fun hc => absurd (Finset.mem_univ _) hc), Pi.single_eq_same]
    | zero => exact ⟨0, by
        rw [resCosetSum_apply]
        simp only [Pi.zero_apply, map_zero, sub_zero, Finset.sum_const_zero]⟩
    | add z1 z2 _ _ h1 h2 =>
        obtain ⟨b1, hb1⟩ := h1
        obtain ⟨b2, hb2⟩ := h2
        refine ⟨b1 + b2, ?_⟩
        rw [resCosetSum_apply, ← hb1, ← hb2, resCosetSum_apply, resCosetSum_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp only [Pi.add_apply, map_add]
        abel
    | smul c z _ h1 =>
        obtain ⟨b, hb⟩ := h1
        refine ⟨c • b, ?_⟩
        rw [resCosetSum_apply, ← hb, resCosetSum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp only [Pi.smul_apply, map_smul, smul_sub]

/-- **The augmentation submodule `Coinvariants.ker (F.residualRep U).ρ` is closed**
in the compact Hausdorff `A(U)` (`cf:flexibility`, `i = -1`).  It is the range
`range (resCosetSum F U)` (`range_resCosetSum`), the continuous image
(finite sum of continuous residual actions `flexCoeffTopology_continuous_rho`
minus projections) of the compact finite product `∏_{σ ∈ G/U} A(U)`
(`flexCoeffTopology_compactSpace` via `F.hcl hlc`), hence a compact set closed in
the Hausdorff `A(U)` (`flexCoeffTopology_t2Space`).  Residual-sub analogue of
`augSub_isClosed`. -/
-- blueprint.tex cf:flexibility (augmentation submodule closed in A(U), i = -1)
theorem residualCoinvariantsKer_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (flexCoeffTopology hlc F U)
      (SetLike.coe (Coinvariants.ker (F.residualRep U).ρ)) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  let tP : TopologicalSpace (G ⧸ U.toSubgroup → ↥(F.residualRep U)) :=
    @Pi.topologicalSpace (G ⧸ U.toSubgroup) (fun _ => ↥(F.residualRep U))
      (fun _ => flexCoeffTopology hlc F U)
  have : @T2Space _ tC := flexCoeffTopology_t2Space hlc F U
  have : @IsTopologicalAddGroup _ tC _ := flexCoeffTopology_isTopologicalAddGroup hlc F U
  have hcp : @CompactSpace _ tP :=
    @Pi.compactSpace (G ⧸ U.toSubgroup) (fun _ => ↥(F.residualRep U))
      (fun _ => flexCoeffTopology hlc F U)
      (fun _ => flexCoeffTopology_compactSpace hlc F hcl U)
  have hcont : @Continuous _ _ tP tC (resCosetSum F U) := by
    refine (continuous_finsetSum Finset.univ (fun σ _ => ?_)).congr
      (fun x => (resCosetSum_apply F U x).symm)
    exact ((flexCoeffTopology_continuous_rho hlc F U σ).comp
      (@continuous_apply _ (fun _ => ↥(F.residualRep U)) _ σ)).sub
      (@continuous_apply _ (fun _ => ↥(F.residualRep U)) _ σ)
  rw [← range_resCosetSum]
  exact (@isCompact_range _ _ tP tC _ _ hcont).isClosed

/-! ## The norm-kernel subspace topology, compactness and Hausdorffness -/

/-- **Subspace topology on the residual norm kernel** `{}_{N_{G/U}}A(U)`
(`cf:flexibility`, `i = -1`).  The carrier `↥(ContinuousCohomology.normKer (F.residualRep U))` is a
subtype of the compact Hausdorff coefficient module `A(U) = F.residualRep U`
(topology `flexCoeffTopology`); we give it the topology induced by the inclusion
`ContinuousCohomology.normKer (F.residualRep U) ↪ A(U)`.  Residual-sub analogue of
`negOneKerTopology`. -/
-- blueprint.tex cf:flexibility (residual norm-kernel topology, i = -1)
@[reducible] noncomputable def negOneQuotKerTopology :
    TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
  TopologicalSpace.induced
    (fun y : ContinuousCohomology.normKer (F.residualRep U) => (y : ↥(F.residualRep U)))
    (flexCoeffTopology hlc F U)

/-- **The residual norm kernel `{}_{N_{G/U}}A(U)` is compact** for
`negOneQuotKerTopology` (`cf:flexibility`, `i = -1`).  It is
`ker (F.residualRep U).ρ.norm`, the preimage of `{0}` under the continuous
residual norm (`flexCoeffTopology_continuous_norm`) into the Hausdorff `A(U)`
(`flexCoeffTopology_t2Space`), hence closed in the compact `A(U)`
(`flexCoeffTopology_compactSpace` via `F.hcl hlc`); the subtype with the induced
topology is the subspace of that closed set.  Residual-sub analogue of
`negOneKer_compactSpace`. -/
-- blueprint.tex cf:flexibility (residual norm kernel compact, i = -1)
theorem negOneQuotKer_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (negOneQuotKerTopology hlc F U) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tC := flexCoeffTopology_t2Space hlc F U
  have : @CompactSpace _ tC := flexCoeffTopology_compactSpace hlc F hcl U
  have hclosed : @IsClosed _ tC (SetLike.coe (ContinuousCohomology.normKer (F.residualRep U))) := by
    have hset : (SetLike.coe (ContinuousCohomology.normKer (F.residualRep U))
          : Set ↥(F.residualRep U))
        = (fun y : ↥(F.residualRep U) => (F.residualRep U).ρ.norm y) ⁻¹' {0} := by
      ext y
      simp only [SetLike.mem_coe, ContinuousCohomology.normKer, LinearMap.mem_ker,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [hset]
    exact (@isClosed_singleton _ tC _ (0 : ↥(F.residualRep U))).preimage
      (flexCoeffTopology_continuous_norm hlc F U)
  exact @isCompact_iff_compactSpace _ tC _ |>.mp hclosed.isCompact

/-- **The residual norm kernel `{}_{N_{G/U}}A(U)` is Hausdorff** for
`negOneQuotKerTopology`: a subspace of the Hausdorff `A(U)`
(`flexCoeffTopology_t2Space`).  Residual-sub analogue of `negOneKer_t2Space`. -/
-- blueprint.tex cf:flexibility (residual norm kernel Hausdorff, i = -1)
theorem negOneQuotKer_t2Space :
    @T2Space _ (negOneQuotKerTopology hlc F U) := by
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have : @T2Space _ tC := flexCoeffTopology_t2Space hlc F U
  exact @T2Space.of_injective_continuous _ _ (negOneQuotKerTopology hlc F U) tC _
    (fun y : ContinuousCohomology.normKer (F.residualRep U) => (y : ↥(F.residualRep U)))
    Subtype.coe_injective (@continuous_induced_dom _ _ _ tC)

/-! ## Closedness of the augmentation submodule inside the norm kernel -/

/-- **The augmentation submodule inside the residual norm kernel is closed**
(`cf:flexibility`, `i = -1`).  Namely
`(Coinvariants.ker (F.residualRep U).ρ).comap`
`(ContinuousCohomology.normKer (F.residualRep U)).subtype` is closed in
`↥(ContinuousCohomology.normKer (F.residualRep U))` for `negOneQuotKerTopology`: it is the
preimage of the closed augmentation submodule `Coinvariants.ker (F.residualRep U).ρ`
(`residualCoinvariantsKer_isClosed`) under the continuous inclusion
`ContinuousCohomology.normKer (F.residualRep U) ↪ A(U)` (`continuous_induced_dom`).  Residual-sub
analogue of `augSub_isClosed` intersected into the norm kernel. -/
-- blueprint.tex cf:flexibility (augmentation submodule closed in norm kernel, i = -1)
theorem negOneQuotAugSub_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (negOneQuotKerTopology hlc F U)
      (SetLike.coe ((Coinvariants.ker (F.residualRep U).ρ).comap
        (ContinuousCohomology.normKer (F.residualRep U)).subtype)) := by
  let tK : TopologicalSpace ↥(ContinuousCohomology.normKer (F.residualRep U)) :=
    negOneQuotKerTopology hlc F U
  let tC : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  have hcont : @Continuous _ _ tK tC
      (fun y : ContinuousCohomology.normKer (F.residualRep U) => (y : ↥(F.residualRep U))) :=
    @continuous_induced_dom _ _ _ tC
  have hset : (SetLike.coe ((Coinvariants.ker (F.residualRep U).ρ).comap
        (ContinuousCohomology.normKer (F.residualRep U)).subtype)
          : Set ↥(ContinuousCohomology.normKer (F.residualRep U)))
      = (fun y : ContinuousCohomology.normKer (F.residualRep U) => (y : ↥(F.residualRep U))) ⁻¹'
          (SetLike.coe (Coinvariants.ker (F.residualRep U).ρ)) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
      Set.mem_preimage]
  rw [hset]
  exact (residualCoinvariantsKer_isClosed hlc F U hcl).preimage hcont

end FlexibleFamily

end ClassFieldTheory
