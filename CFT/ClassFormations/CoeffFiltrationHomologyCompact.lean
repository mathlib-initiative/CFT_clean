/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.GeneralDegreeNormImageFactor
import CFT.ClassFormations.WholeLayerHomologyCompact
import CFT.ClassFormations.GeneralDegreeNormKernelThread
import CFT.ClassFormations.WholeLayerCompact
import CFT.ClassFormations.TransportTermContinuity

/-!
# Coefficient-level compact topology on the filtration coefficient modules

This module builds the coefficient-level compact Hausdorff topological-group
structure on the two coefficient modules of the homology filtration of the
flexibility lemma (`\label{cf:flexibility}`), namely:

* the finite norm image `N_{U/V} A^V = LinearMap.range (layerNormTransition hVU)`
  packaged as the subrepresentation `layerNormImageRep hVU` of `A^U`, for
  `V ≤ U` open normal in `G`; and
* the per-layer universal norms `\UN_U(A) = layerUniversalNorms A U` packaged as
  the subrepresentation `layerUniversalNormsRep A U` of `A^U`.

It is the coefficient-level analogue of the `CoefficientTopology` section of
`CFT/ClassFormations/WholeLayerHomologyCompact.lean` and of the
`CoefficientTopology` section of `CFT/ClassFormations/FlexibilityLayerCompact.lean`
(`flexCoeffTopology*`): the coefficient is a **closed** `G/U`-invariant submodule
`W ⊆ A^U` of the compact ambient layer `A^U = Rep.quotientToInvariants A U.toSubgroup`, carrying
the induced subspace topology.

## Design

Rather than duplicating the compactness/Hausdorff/topological-group arguments at
each coefficient module, we develop them **once**, generically, for an arbitrary
`G/U`-invariant submodule `W : Submodule k (Rep.quotientToInvariants A U.toSubgroup)` with its
`≤ comap`-invariance witness `hW`, packaged as the subrepresentation
`Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW`. Its carrier `↥W` is given
the subspace topology `coeffFiltCoeffTopology`. Compactness needs topological
closedness of `W` in `A^U`; Hausdorffness and the topological-group structure do
not. We then **instantiate** at the two filtration coefficient modules, feeding
the required closedness inputs:

* `layerNormImage_isClosed` — `N_{U/V} A^V` is the continuous
  (`continuous_layerNormTransition`) image of the compact layer `A^V`
  (`hlc.compactSpace`), hence compact, hence closed in the Hausdorff
  (`hlc.t2Space`) layer `A^U`. This mirrors the per-`V` closedness step inside
  `layerUniversalNorms_isClosed`.
* `layerUniversalNorms_isClosed` (already on `main`) — the limit coefficient
  module `\UN_U(A)` is closed in `A^U`.

No hypothesis on `A` is strengthened beyond `[IsLevelCompact A]` /
`[CompactSpace G]`: closedness is a *fact* proved from level-compactness, not a
premise.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section GenericCoefficient

variable {A : Rep k G}

omit [IsTopologicalGroup G] [CompactSpace G]

/-- **Subspace topology on a closed `G/U`-invariant coefficient submodule**
`W ⊆ A^U`. The carrier `↥W = ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W
hW)`
is a subtype of the compact ambient layer `A^U = Rep.quotientToInvariants A U.toSubgroup`; we give
it the topology induced by `Subtype.val` from the level-compact topology
`hlc.topology U.toOpenSubgroup` on `A^U`.

Coefficient-level analogue of `flexCoeffTopology`. -/
-- blueprint.tex cf:flexibility (compact coefficient topology on a closed subrep of A^U)
@[reducible] noncomputable def coeffFiltCoeffTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) :
    TopologicalSpace ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) :=
  TopologicalSpace.induced
    (Subtype.val : ↥W → ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

/-- **`W` is compact** for `coeffFiltCoeffTopology`: it is the closed subset
`W ⊆ A^U` (hypothesis `hWcl`) of the compact ambient layer `A^U`
(`hlc.compactSpace`); a closed subset of a compact space is compact. -/
-- blueprint.tex cf:flexibility (closed coefficient submodule ⇒ compact)
theorem coeffFiltCoeffTopology_compactSpace
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) :
    @CompactSpace _ (coeffFiltCoeffTopology hlc U W hW) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tX := hlc.compactSpace U.toOpenSubgroup
  exact isCompact_iff_compactSpace.mp hWcl.isCompact

/-- **`W` is Hausdorff** for `coeffFiltCoeffTopology`: a subspace of the Hausdorff
ambient layer `A^U` (`hlc.t2Space`). -/
-- blueprint.tex cf:flexibility (compact coefficient Hausdorff)
theorem coeffFiltCoeffTopology_t2Space
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) :
    @T2Space _ (coeffFiltCoeffTopology hlc U W hW) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @T2Space _ tX := hlc.t2Space U.toOpenSubgroup
  exact @T2Space.of_injective_continuous _ _ (coeffFiltCoeffTopology hlc U W hW) tX _
    (Subtype.val : ↥W → ↥(Rep.quotientToInvariants A U.toSubgroup))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tX)

/-- **`W` is a topological additive group** for `coeffFiltCoeffTopology`: a
submodule (hence additive subgroup) of the topological additive group ambient
layer `A^U` (`hlc.topologicalAddGroup`, `Submodule.topologicalAddGroup`). -/
-- blueprint.tex cf:flexibility (compact coefficient topological add group)
theorem coeffFiltCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) :
    @IsTopologicalAddGroup _ (coeffFiltCoeffTopology hlc U W hW) _ := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tX _ := hlc.topologicalAddGroup U.toOpenSubgroup
  exact Submodule.isTopologicalAddGroup W

end GenericCoefficient

section NormImageInstantiation

variable {A : Rep k G}

/-- **The finite norm image `N_{U/V} A^V` is closed in `A^U`.**  It is the
continuous (`continuous_layerNormTransition`) image of the compact layer `A^V`
(`hlc.compactSpace`), hence compact, hence closed in the Hausdorff
(`hlc.t2Space`) layer `A^U`.  This mirrors the per-`V` closedness step inside
`layerUniversalNorms_isClosed`, which proves the same for the *limit*
intersection. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` closed in `A^U`)
theorem layerNormImage_isClosed (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsClosed _ (hlc.topology U.toOpenSubgroup)
      (SetLike.coe (LinearMap.range (layerNormTransition (A := A) hVU))) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      hlc.topology V.toOpenSubgroup
  have : @CompactSpace _ tV := hlc.compactSpace V.toOpenSubgroup
  have hcont : @Continuous _ _ tV tU (layerNormTransition (A := A) hVU) :=
    continuous_layerNormTransition hlc hVU
  have hr : (SetLike.coe (LinearMap.range (layerNormTransition (A := A) hVU))
        : Set (Rep.quotientToInvariants A U.toSubgroup))
      = Set.range (layerNormTransition (A := A) hVU) := by
    ext x; simp [LinearMap.mem_range]
  rw [hr]
  exact (@isCompact_range _ _ tV tU _ _ hcont).isClosed

/-- **Subspace topology on the norm-image coefficient module** `N_{U/V} A^V`
(`= layerNormImageRep hVU`), the induced topology from `A^U`. Instance of
`coeffFiltCoeffTopology`. -/
-- blueprint.tex cf:flexibility (compact coefficient topology on `N_{U/V} A^V`)
@[reducible] noncomputable def layerNormImageCoeffTopology
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    TopologicalSpace ↥(layerNormImageRep (A := A) hVU) :=
  coeffFiltCoeffTopology hlc U _ (layerNormImage_le_comap hVU)

/-- `N_{U/V} A^V` is compact for `layerNormImageCoeffTopology`. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` compact coefficient)
theorem layerNormImageCoeffTopology_compactSpace (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @CompactSpace _ (layerNormImageCoeffTopology hlc hVU) :=
  coeffFiltCoeffTopology_compactSpace hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU)

/-- `N_{U/V} A^V` is Hausdorff for `layerNormImageCoeffTopology`. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` Hausdorff coefficient)
theorem layerNormImageCoeffTopology_t2Space (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @T2Space _ (layerNormImageCoeffTopology hlc hVU) :=
  coeffFiltCoeffTopology_t2Space hlc U _ (layerNormImage_le_comap hVU)

/-- `N_{U/V} A^V` is a topological additive group for `layerNormImageCoeffTopology`. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` topological add group coefficient)
theorem layerNormImageCoeffTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @IsTopologicalAddGroup _ (layerNormImageCoeffTopology hlc hVU) _ :=
  coeffFiltCoeffTopology_isTopologicalAddGroup hlc U _ (layerNormImage_le_comap hVU)

end NormImageInstantiation

section UniversalNormsInstantiation

variable {A : Rep k G}

/-- **Subspace topology on the limit coefficient module** `\UN_U(A)`
(`= layerUniversalNormsRep A U`), the induced topology from `A^U`. Instance of
`coeffFiltCoeffTopology`. -/
-- blueprint.tex cf:universal-norms-lc (compact coefficient topology on `\UN_U(A)`)
@[reducible] noncomputable def layerUniversalNormsCoeffTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(layerUniversalNormsRep A U) :=
  coeffFiltCoeffTopology hlc U _ (layerUniversalNorms_le_comap A U)

/-- `\UN_U(A)` is compact for `layerUniversalNormsCoeffTopology`
(closedness from `layerUniversalNorms_isClosed`). -/
-- blueprint.tex cf:universal-norms-lc (`\UN_U(A)` compact coefficient)
theorem layerUniversalNormsCoeffTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (layerUniversalNormsCoeffTopology hlc U) :=
  coeffFiltCoeffTopology_compactSpace hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U)

/-- `\UN_U(A)` is Hausdorff for `layerUniversalNormsCoeffTopology`. -/
-- blueprint.tex cf:universal-norms-lc (`\UN_U(A)` Hausdorff coefficient)
theorem layerUniversalNormsCoeffTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @T2Space _ (layerUniversalNormsCoeffTopology hlc U) :=
  coeffFiltCoeffTopology_t2Space hlc U _ (layerUniversalNorms_le_comap A U)

/-- `\UN_U(A)` is a topological additive group for `layerUniversalNormsCoeffTopology`. -/
-- blueprint.tex cf:universal-norms-lc (`\UN_U(A)` topological add group coefficient)
theorem layerUniversalNormsCoeffTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (layerUniversalNormsCoeffTopology hlc U) _ :=
  coeffFiltCoeffTopology_isTopologicalAddGroup hlc U _ (layerUniversalNorms_le_comap A U)

end UniversalNormsInstantiation

section GenericTermTopology

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
  (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))

private abbrev coeffFiltMod :=
    ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)

/-- **Product/`Finsupp` topology on the terms of
`tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)`**
(coefficient-level analogue of `wholeLayerTermTopology`). Every term is a finite
index set of copies of the compact coefficient module `↥W` (topology
`coeffFiltCoeffTopology`):
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `((Fin m → G ⧸ U) → ↥W)`, a genuine `Pi`, with the product topology;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `((Fin m → G ⧸ U) →₀ ↥W)`, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology. -/
-- blueprint.tex cf:flexibility (product topology on coefficient-filtration Tate terms)
@[reducible] noncomputable def coeffFiltTermTopology :
    ∀ j : ℤ, TopologicalSpace
      ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => coeffFiltMod U W hW) (fun _ => coeffFiltCoeffTopology hlc U W hW)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltMod U W hW) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → coeffFiltMod U W hW))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => coeffFiltMod U W hW) (fun _ => coeffFiltCoeffTopology hlc U W hW))

/-- Each coefficient-filtration Tate term is compact for `coeffFiltTermTopology`,
given closedness `hWcl` of `W` in `A^U`. Mirrors
`wholeLayerTermTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (coefficient-filtration Tate terms compact)
theorem coeffFiltTermTopology_compactSpace
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (j : ℤ) :
    @CompactSpace _ (coeffFiltTermTopology hlc U W hW j) := by
  let : TopologicalSpace (coeffFiltMod U W hW) := coeffFiltCoeffTopology hlc U W hW
  let : CompactSpace (coeffFiltMod U W hW) :=
    coeffFiltCoeffTopology_compactSpace hlc U W hW hWcl
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltMod U W hW) :=
        coeffFiltTermTopology hlc U W hW (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each coefficient-filtration Tate term is Hausdorff for `coeffFiltTermTopology`.
Mirrors `wholeLayerTermTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (coefficient-filtration Tate terms Hausdorff)
theorem coeffFiltTermTopology_t2Space (j : ℤ) :
    @T2Space _ (coeffFiltTermTopology hlc U W hW j) := by
  let : TopologicalSpace (coeffFiltMod U W hW) := coeffFiltCoeffTopology hlc U W hW
  let : T2Space (coeffFiltMod U W hW) := coeffFiltCoeffTopology_t2Space hlc U W hW
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltMod U W hW) :=
        coeffFiltTermTopology hlc U W hW (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each coefficient-filtration Tate term is a topological additive group for
`coeffFiltTermTopology`. Mirrors `wholeLayerTermTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (coefficient-filtration Tate terms topological add group)
theorem coeffFiltTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (coeffFiltTermTopology hlc U W hW j) _ := by
  let : TopologicalSpace (coeffFiltMod U W hW) := coeffFiltCoeffTopology hlc U W hW
  let : IsTopologicalAddGroup (coeffFiltMod U W hW) :=
    coeffFiltCoeffTopology_isTopologicalAddGroup hlc U W hW
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace
          ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).X
            (Int.negSucc m)) :=
        coeffFiltTermTopology hlc U W hW (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltMod U W hW) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → coeffFiltMod U W hW)) ⟨rfl⟩

end GenericTermTopology

section GenericDifferentialContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
  (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))

private abbrev coeffFiltCM :=
    ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **Continuity of the coefficient-level `G/U`-action** on a closed
`G/U`-invariant coefficient submodule `W ⊆ A^U` (coefficient-level analogue of
`flexCoeffTopology_continuous_rho` and `wholeLayerCoeffTopology_continuous_rho`).

Unlike the whole-layer version (where the coefficient *is* the whole layer
`A^U`, so the action is directly `continuous_layerAction`), here the coefficient
action `(Rep.subrepresentation ... W hW).ρ h` is the *restriction* of the ambient
`layerAction` to the subrepresentation.  Its underlying value is the ambient
action (`Subtype.val` intertwines the two actions, `rfl`), and
`coeffFiltCoeffTopology` is the subspace topology induced by `Subtype.val`; so
continuity follows from `continuous_layerAction` composed with the inducing
subtype map (`continuous_induced_dom`/`continuous_induced_rng`). -/
-- blueprint.tex cf:flexibility (coefficient residual action continuous through subspace)
theorem coeffFiltCoeffTopology_continuous_rho (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (coeffFiltCoeffTopology hlc U W hW) (coeffFiltCoeffTopology hlc U W hW)
      ⇑((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ h) := by
  let tAmb : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ ρ h = (ambient ρ h) ∘ Subtype.val`, which is `rfl` on values.
  have hcont := (continuous_layerAction hlc U h).comp
    (@continuous_induced_dom _ _
      (Subtype.val : ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)
        → ↥(Rep.quotientToInvariants A U.toSubgroup)) tAmb)
  exact hcont.congr (fun _ => rfl)

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`. -/
private theorem coeffFilt_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree coefficient-filtration Tate
differential** (cochain coboundary), mirroring
`wholeLayerTermTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:flexibility (coefficient Tate differentials continuous)
theorem coeffFiltTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (coeffFiltTermTopology hlc U W hW (n : ℤ))
      (coeffFiltTermTopology hlc U W hW ((n : ℤ) + 1))
      ⇑((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).d
        (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace (coeffFiltCM U W hW) := coeffFiltCoeffTopology hlc U W hW
  let : IsTopologicalAddGroup (coeffFiltCM U W hW) :=
    coeffFiltCoeffTopology_isTopologicalAddGroup hlc U W hW
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW)
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (coeffFiltCoeffTopology_continuous_rho hlc U W hW (g 0)).comp (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact coeffFilt_neg_one_pow_smul_eq_zsmul U W hW _ (a (Fin.contractNth j (· * ·) g))

-- BUMP: A.1 — the `Finsupp` chains carrier vs `(tateComplex …).X (-(m+2))` seam in the
-- coordinate-continuity `simp` needs the pre-v4.35 defeq check on implicit-argument types.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the strictly-negative-degree coefficient-filtration Tate
differential** (chain boundary), mirroring
`wholeLayerTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:flexibility (coefficient Tate differentials continuous)
theorem coeffFiltTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ)))
      (coeffFiltTermTopology hlc U W hW (-(m + 1 : ℤ)))
      ⇑((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).d
        (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace (coeffFiltCM U W hW) := coeffFiltCoeffTopology hlc U W hW
  have : IsTopologicalAddGroup (coeffFiltCM U W hW) :=
    coeffFiltCoeffTopology_isTopologicalAddGroup hlc U W hW
  let tDomX : TopologicalSpace
      ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).X
        (-(m + 2 : ℤ))) :=
    coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace
      ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).X
        (-(m + 1 : ℤ))) :=
    coeffFiltTermTopology hlc U W hW (-(m + 1 : ℤ))
  let tDom : TopologicalSpace
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) :=
    coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ))
  let tCod : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) :=
    coeffFiltTermTopology hlc U W hW (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).d
          (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : coeffFiltTermTopology hlc U W hW (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW => x g) := by
    intro g
    have he : @Continuous _ _ (coeffFiltTermTopology hlc U W hW (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  simp only [Function.comp_apply]
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW =>
        (eC ((groupHomology.inhomogeneousChains.d
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (coeffFiltCoeffTopology_continuous_rho hlc U W hW (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr
        (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) => ?_)
      simp only [Function.comp_apply]
      exact (coeffFilt_neg_one_pow_smul_eq_zsmul U W hW _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- **Continuity of the norm-seam coefficient-filtration Tate differential**
`d (-1) 0`, the Tate norm, mirroring `wholeLayerTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:flexibility (coefficient Tate norm continuous)
theorem coeffFiltTermTopology_continuous_tateNorm :
    @Continuous _ _ (coeffFiltTermTopology hlc U W hW (-1))
      (coeffFiltTermTopology hlc U W hW 0)
      ⇑((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).d
        (-1) 0).hom := by
  let : TopologicalSpace (coeffFiltCM U W hW) := coeffFiltCoeffTopology hlc U W hW
  let : IsTopologicalAddGroup (coeffFiltCM U W hW) :=
    coeffFiltCoeffTopology_isTopologicalAddGroup hlc U W hW
  have hnorm : @Continuous _ _ (coeffFiltCoeffTopology hlc U W hW)
      (coeffFiltCoeffTopology hlc U W hW)
      ⇑((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ.norm) := by
    have hval : ⇑((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup,
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup,
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => coeffFiltCoeffTopology_continuous_rho hlc U W hW h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) :=
    coeffFiltTermTopology hlc U W hW (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((Rep.subrepresentation
    (Rep.quotientToInvariants A U.toSubgroup) W hW).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW)) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ coeffFiltCM U W hW,
      ⇑((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).tateNorm.hom) f
        = fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ.norm
          (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ.norm
            (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → coeffFiltCM U W hW =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).ρ.norm
          (F' default)) (⇑e f)
    = ⇑((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every coefficient-filtration Tate-complex differential.** For
all `i j : ℤ`, the differential
`(tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).d i j` is
continuous for the `coeffFiltTermTopology` term topologies. Dispatches on the
successor relation to `coeffFiltTermTopology_continuous_cochain_d`,
`coeffFiltTermTopology_continuous_chain_d`, and
`coeffFiltTermTopology_continuous_tateNorm`; off-relation differentials vanish. -/
-- blueprint.tex cf:flexibility (coefficient Tate differentials continuous)
theorem coeffFiltTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (coeffFiltTermTopology hlc U W hW i) (coeffFiltTermTopology hlc U W hW j)
      ⇑((tateComplex (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact coeffFiltTermTopology_continuous_cochain_d hlc U W hW n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact coeffFiltTermTopology_continuous_tateNorm hlc U W hW
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact coeffFiltTermTopology_continuous_chain_d hlc U W hW m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (coeffFiltTermTopology hlc U W hW i)
      (coeffFiltTermTopology hlc U W hW j) 0

end GenericDifferentialContinuity

section GenericHomologyModel

variable {A : Rep k G}

/-- **Short complex of the coefficient-filtration Tate complex at degree `i`**,
for the coefficient module `M = Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W
hW`.
Coefficient-level analogue of `wholeLayerSc`. -/
-- blueprint.tex cf:flexibility (coefficient short complex at degree i)
noncomputable abbrev coeffFiltSc (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    ShortComplex (ModuleCat k) :=
  (tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the coefficient-filtration Tate group.
Coefficient-level analogue of `wholeLayerCycles`. -/
-- blueprint.tex cf:flexibility (coefficient cocycles Zⁱ)
noncomputable abbrev coeffFiltCycles (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    Submodule k ((coeffFiltSc U W hW i).X₂) :=
  LinearMap.ker (coeffFiltSc U W hW i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the coefficient-filtration Tate
group, the Mathlib explicit homology model `ker sc.g ⧸ range sc.moduleCatToCycles`.
Coefficient-level analogue of `wholeLayerQuot`. -/
-- blueprint.tex cf:flexibility (coefficient concrete Zⁱ/Bⁱ model)
noncomputable abbrev coeffFiltQuot (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) : Type u :=
  ↑(coeffFiltSc U W hW i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract coefficient Tate layer to the concrete model**.
The layer `(tateCohomologyFunctor i).obj M` is (defeq) `sc.homology`, and
`ShortComplex.moduleCatHomologyIso` identifies it linearly with `Zⁱ/Bⁱ`.
Coefficient-level analogue of `wholeLayerHomologyEquiv`. -/
-- blueprint.tex cf:flexibility (coefficient homology-model equivalence)
noncomputable def coeffFiltHomologyEquiv (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    (tateCohomologyFunctor i).obj (Rep.subrepresentation
      (Rep.quotientToInvariants A U.toSubgroup) W hW) ≃+
      coeffFiltQuot U W hW i :=
  (ShortComplex.moduleCatHomologyIso (coeffFiltSc U W hW i)).toLinearEquiv.toAddEquiv

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term. For
`coeffFiltTermTopology`, `Zⁱ = ker (sc.g)` is the preimage of `{0}` under the
continuous additive map `sc.g` (`coeffFiltTermTopology_continuous_d`) into the
Hausdorff term `X₃` (`coeffFiltTermTopology_t2Space`), hence closed. Mirrors
`wholeLayerTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:flexibility (coefficient cocycles Zⁱ closed)
theorem coeffFiltTermTopology_isClosed_cycles (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @IsClosed _ (coeffFiltTermTopology hlc U W hW i)
      (coeffFiltCycles U W hW i : Set ((coeffFiltSc U W hW i).X₂)) := by
  let tX₂ : TopologicalSpace ((coeffFiltSc U W hW i).X₂) := coeffFiltTermTopology hlc U W hW i
  let tX₃ : TopologicalSpace ((coeffFiltSc U W hW i).X₃) :=
    coeffFiltTermTopology hlc U W hW ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := coeffFiltTermTopology_t2Space hlc U W hW _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(coeffFiltSc U W hW i).g.hom :=
    coeffFiltTermTopology_continuous_d hlc U W hW i ((ComplexShape.up ℤ).next i)
  have hset : (coeffFiltCycles U W hW i : Set ((coeffFiltSc U W hW i).X₂)) =
      ⇑(coeffFiltSc U W hW i).g.hom ⁻¹' {0} := by
    ext x
    simp only [coeffFiltCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (coeffFiltSc U W hW i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = coeffFiltCycles`, induced from
`coeffFiltTermTopology` on the degree-`i` term. Mirrors `wholeLayerCyclesTopology`. -/
-- blueprint.tex cf:flexibility (subspace topology on coefficient Zⁱ)
@[reducible] noncomputable def coeffFiltCyclesTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    TopologicalSpace ↥(coeffFiltCycles U W hW i) :=
  TopologicalSpace.induced Subtype.val (coeffFiltTermTopology hlc U W hW i)

/-- **`Zⁱ` is compact** for `coeffFiltCyclesTopology`: a closed subset
(`coeffFiltTermTopology_isClosed_cycles`) of the compact term `X₂`
(`coeffFiltTermTopology_compactSpace`, needing closedness `hWcl` of `W`).
Mirrors `wholeLayerCyclesTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (coefficient cocycles Zⁱ compact)
theorem coeffFiltCyclesTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @CompactSpace _ (coeffFiltCyclesTopology hlc U W hW i) := by
  let tX₂ : TopologicalSpace ((coeffFiltSc U W hW i).X₂) := coeffFiltTermTopology hlc U W hW i
  have : @CompactSpace _ tX₂ := coeffFiltTermTopology_compactSpace hlc U W hW hWcl i
  have hcl' : @IsClosed _ tX₂ (coeffFiltCycles U W hW i : Set _) :=
    coeffFiltTermTopology_isClosed_cycles hlc U W hW i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `coeffFiltCyclesTopology`: a subspace of the
Hausdorff term `X₂` (`coeffFiltTermTopology_t2Space`). Mirrors
`wholeLayerCyclesTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (coefficient cocycles Zⁱ Hausdorff)
theorem coeffFiltCyclesTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @T2Space _ (coeffFiltCyclesTopology hlc U W hW i) := by
  let tX₂ : TopologicalSpace ((coeffFiltSc U W hW i).X₂) := coeffFiltTermTopology hlc U W hW i
  have : @T2Space _ tX₂ := coeffFiltTermTopology_t2Space hlc U W hW i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `coeffFiltCyclesTopology`: a
submodule of the topological additive group term `X₂`
(`coeffFiltTermTopology_isTopologicalAddGroup`, `Submodule.topologicalAddGroup`).
Mirrors `wholeLayerCyclesTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (coefficient cocycles Zⁱ topological add group)
theorem coeffFiltCyclesTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @IsTopologicalAddGroup _ (coeffFiltCyclesTopology hlc U W hW i) _ := by
  let tX₂ : TopologicalSpace ((coeffFiltSc U W hW i).X₂) := coeffFiltTermTopology hlc U W hW i
  have : @IsTopologicalAddGroup _ tX₂ _ :=
    coeffFiltTermTopology_isTopologicalAddGroup hlc U W hW i
  exact Submodule.isTopologicalAddGroup (coeffFiltCycles U W hW i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**. The
`Bⁱ`-generator `sc.moduleCatToCycles` into the cocycles `Zⁱ` is continuous; the
composite with `Subtype.val` is (defeq) `sc.f.hom = d (prev i) i`, continuous by
`coeffFiltTermTopology_continuous_d`. Mirrors
`wholeLayerTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:flexibility (coefficient moduleCatToCycles continuous)
theorem coeffFiltTermTopology_continuous_moduleCatToCycles (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @Continuous _ _ (coeffFiltTermTopology hlc U W hW ((ComplexShape.up ℤ).prev i))
      (coeffFiltCyclesTopology hlc U W hW i)
      ⇑(coeffFiltSc U W hW i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((coeffFiltSc U W hW i).X₁) :=
    coeffFiltTermTopology hlc U W hW ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((coeffFiltSc U W hW i).X₂) := coeffFiltTermTopology hlc U W hW i
  refine continuous_induced_rng.mpr ?_
  exact coeffFiltTermTopology_continuous_d hlc U W hW ((ComplexShape.up ℤ).prev i) i

/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = ker g`, matching the `moduleCatLeftHomologyData.H = Zⁱ/Bⁱ` model. Mirrors
`wholeLayerBoundaries`. -/
-- blueprint.tex cf:flexibility (coefficient coboundaries Bⁱ)
noncomputable abbrev coeffFiltBoundaries (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (coeffFiltSc U W hW i).g.hom).module (RingHom.id k) _
    (coeffFiltSc U W hW i).moduleCatToCycles

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**.
`Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`coeffFiltTermTopology_continuous_moduleCatToCycles`) of the compact
degree-`(i-1)` term `X₁` (`coeffFiltTermTopology_compactSpace`, needing `hWcl`),
hence compact; a compact subset of the Hausdorff cocycles
(`coeffFiltCyclesTopology_t2Space`) is closed. Mirrors
`wholeLayerTermTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:flexibility (coefficient coboundaries Bⁱ closed in Zⁱ)
theorem coeffFiltTermTopology_isClosed_boundaries (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @IsClosed _ (coeffFiltCyclesTopology hlc U W hW i)
      (SetLike.coe (coeffFiltBoundaries U W hW i)) := by
  let tCyc : TopologicalSpace ↥(coeffFiltCycles U W hW i) := coeffFiltCyclesTopology hlc U W hW i
  let tX₁ : TopologicalSpace ((coeffFiltSc U W hW i).X₁) :=
    coeffFiltTermTopology hlc U W hW ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    coeffFiltTermTopology_compactSpace hlc U W hW hWcl ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := coeffFiltCyclesTopology_t2Space hlc U W hW i
  have hcont := coeffFiltTermTopology_continuous_moduleCatToCycles hlc U W hW i
  have hset : SetLike.coe (coeffFiltBoundaries U W hW i)
      = Set.range ⇑(coeffFiltSc U W hW i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (coeffFiltSc U W hW i).g.hom).module (RingHom.id k) _
      (coeffFiltSc U W hW i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:flexibility (quotient topology on coefficient Zⁱ/Bⁱ)
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **Quotient topology on the concrete coefficient `Zⁱ/Bⁱ`**. `coeffFiltQuot`
is defeq to the `Submodule` quotient `↥(coeffFiltCycles U W hW i) ⧸ Bⁱ`; we give
it the quotient topology of `coeffFiltCyclesTopology`. Mirrors
`wholeLayerQuotTopology`. -/
@[reducible] noncomputable def coeffFiltQuotTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    TopologicalSpace (coeffFiltQuot U W hW i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(coeffFiltCycles U W hW i) _ _
    (LinearMap.ker (coeffFiltSc U W hW i).g.hom).module
    (coeffFiltCyclesTopology hlc U W hW i) (coeffFiltBoundaries U W hW i)

/-- **The coefficient `Zⁱ/Bⁱ` is compact** for `coeffFiltQuotTopology`: the
quotient of the compact cocycles `Zⁱ` (`coeffFiltCyclesTopology_compactSpace`)
by `Bⁱ`. Mirrors `wholeLayerQuotTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (coefficient layer Zⁱ/Bⁱ compact)
theorem coeffFiltQuotTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @CompactSpace _ (coeffFiltQuotTopology hlc U W hW i) := by
  let tCyc : TopologicalSpace ↥(coeffFiltCycles U W hW i) := coeffFiltCyclesTopology hlc U W hW i
  have : @CompactSpace _ tCyc := coeffFiltCyclesTopology_compactSpace hlc U W hW hWcl i
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The coefficient `Zⁱ/Bⁱ` is a topological additive group** for
`coeffFiltQuotTopology`: the quotient of the topological additive group `Zⁱ`
(`coeffFiltCyclesTopology_isTopologicalAddGroup`) by the submodule `Bⁱ`. Mirrors
`wholeLayerQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (coefficient layer Zⁱ/Bⁱ topological add group)
theorem coeffFiltQuotTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @IsTopologicalAddGroup (coeffFiltQuot U W hW i) (coeffFiltQuotTopology hlc U W hW i) _ := by
  let tCyc : TopologicalSpace ↥(coeffFiltCycles U W hW i) := coeffFiltCyclesTopology hlc U W hW i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    coeffFiltCyclesTopology_isTopologicalAddGroup hlc U W hW i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(coeffFiltCycles U W hW i) _ _
      (LinearMap.ker (coeffFiltSc U W hW i).g.hom).module tCyc
      (coeffFiltBoundaries U W hW i) _

/-- **The coefficient `Zⁱ/Bⁱ` is Hausdorff** for `coeffFiltQuotTopology`: the
quotient of the Hausdorff topological additive group `Zⁱ` by the **closed**
submodule `Bⁱ` (`coeffFiltTermTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`. Mirrors
`wholeLayerQuotTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (coefficient layer Zⁱ/Bⁱ Hausdorff)
theorem coeffFiltQuotTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @T2Space (coeffFiltQuot U W hW i) (coeffFiltQuotTopology hlc U W hW i) := by
  let tCyc : TopologicalSpace ↥(coeffFiltCycles U W hW i) := coeffFiltCyclesTopology hlc U W hW i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    coeffFiltCyclesTopology_isTopologicalAddGroup hlc U W hW i
  have hcl' : IsClosed (SetLike.coe (coeffFiltBoundaries U W hW i)) :=
    coeffFiltTermTopology_isClosed_boundaries hlc U W hW hWcl i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(coeffFiltCycles U W hW i) _ _
      (LinearMap.ker (coeffFiltSc U W hW i).g.hom).module tCyc
      (coeffFiltBoundaries U W hW i) _ hcl'
  exact @T25Space.t2Space (coeffFiltQuot U W hW i) (coeffFiltQuotTopology hlc U W hW i)
    (@T3Space.t25Space (coeffFiltQuot U W hW i) (coeffFiltQuotTopology hlc U W hW i) h3)

/-- **Topology on the abstract coefficient Tate layer**
`(tateCohomologyFunctor i).obj M`. Transported from the concrete
compact-Hausdorff topological-group model `Zⁱ/Bⁱ` (`coeffFiltQuotTopology`)
across the additive equivalence `coeffFiltHomologyEquiv`, as the induced
topology. Mirrors `wholeLayerLayerTopology`. -/
-- blueprint.tex cf:flexibility (abstract coefficient Tate layer topology)
@[reducible] noncomputable def coeffFiltLayerTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
  TopologicalSpace.induced ⇑(coeffFiltHomologyEquiv U W hW i) (coeffFiltQuotTopology hlc U W hW i)

/-- **The abstract coefficient Tate layer is compact** for `coeffFiltLayerTopology`.
Transported across the homeomorphism `coeffFiltHomologyEquiv` (inducing by `rfl`)
from the compact concrete model. Mirrors `wholeLayerLayerTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (abstract coefficient Tate layer compact)
theorem coeffFiltLayerTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @CompactSpace _ (coeffFiltLayerTopology hlc U W hW i) := by
  let tQ : TopologicalSpace (coeffFiltQuot U W hW i) := coeffFiltQuotTopology hlc U W hW i
  have : @CompactSpace _ tQ := coeffFiltQuotTopology_compactSpace hlc U W hW hWcl i
  let : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW i
  exact (Equiv.toHomeomorphOfIsInducing
    (coeffFiltHomologyEquiv U W hW i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract coefficient Tate layer is Hausdorff** for
`coeffFiltLayerTopology`. Transported across `coeffFiltHomologyEquiv` (inducing
by `rfl`) from the Hausdorff concrete model. Mirrors
`wholeLayerLayerTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (abstract coefficient Tate layer Hausdorff)
theorem coeffFiltLayerTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (i : ℤ) :
    @T2Space _ (coeffFiltLayerTopology hlc U W hW i) := by
  let tQ : TopologicalSpace (coeffFiltQuot U W hW i) := coeffFiltQuotTopology hlc U W hW i
  have : @T2Space _ tQ := coeffFiltQuotTopology_t2Space hlc U W hW hWcl i
  let : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW i
  exact (Equiv.toHomeomorphOfIsInducing
    (coeffFiltHomologyEquiv U W hW i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract coefficient Tate layer is a topological additive group** for
`coeffFiltLayerTopology`. Transported across `coeffFiltHomologyEquiv` (inducing
by `rfl`) from the topological additive group concrete model. Mirrors
`wholeLayerLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (abstract coefficient Tate layer topological add group)
theorem coeffFiltLayerTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (i : ℤ) :
    @IsTopologicalAddGroup _ (coeffFiltLayerTopology hlc U W hW i) _ := by
  let tQ : TopologicalSpace (coeffFiltQuot U W hW i) := coeffFiltQuotTopology hlc U W hW i
  have : @IsTopologicalAddGroup _ tQ _ := coeffFiltQuotTopology_isTopologicalAddGroup hlc U W hW i
  let : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW i
  exact Topology.IsInducing.isTopologicalAddGroup (coeffFiltHomologyEquiv U W hW i) ⟨rfl⟩

end GenericHomologyModel

section GenericHomologyCarrier

variable {A : Rep k G}

/-- **The presentation `AddEquiv`** from the abstract coefficient Tate layer at
`i = -(n+1)` to the group-homology carrier `Hₙ(G/U, M)` of the coefficient module
`M = Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW`, extracted from the
modified-homology identification `tateNegIsoHomology` (the coefficient-module
instance of the presentation iso `tateNegLayerPresentation`, which is defeq to
`tateNegIsoHomology (Rep.quotientToInvariants …)`). Coefficient-level analogue of
`homologyCarrierEquiv`. -/
-- blueprint.tex cf:flexibility (coefficient general-degree presentation identification)
-- Transparent wrapper (an iso relabel):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def coeffFiltHomologyCarrierEquiv (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) ≃+
      groupHomology
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) n :=
  (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)
    (-((n : ℤ) + 1)) n rfl).toLinearEquiv.toAddEquiv

/-- **Compact-Hausdorff topological-group topology on the homology carrier**
`Hₙ(G/U, M)`. Transport of the abstract coefficient Tate-layer topology
`coeffFiltLayerTopology` at `i = -(n+1)` along the presentation `AddEquiv`
`coeffFiltHomologyCarrierEquiv` (induced along its inverse). With this topology
`coeffFiltHomologyCarrierEquiv.symm` is inducing by `rfl`. Coefficient-level
analogue of `homologyCarrierTopology`. -/
-- blueprint.tex cf:level-compact (coefficient homology carrier topology via presentation transport)
@[reducible] noncomputable def coeffFiltHomologyCarrierTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (n : ℕ) [NeZero n] :
    TopologicalSpace (groupHomology
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) n) :=
  TopologicalSpace.induced ⇑(coeffFiltHomologyCarrierEquiv U W hW n).symm
    (coeffFiltLayerTopology hlc U W hW (-((n : ℤ) + 1)))

/-- **The coefficient homology carrier is compact** for
`coeffFiltHomologyCarrierTopology`. Transported across the homeomorphism
`coeffFiltHomologyCarrierEquiv.symm` (inducing by `rfl`) from the compact
abstract coefficient Tate layer (`coeffFiltLayerTopology_compactSpace`). Mirrors
`homologyCarrierTopology_compactSpace`. -/
-- blueprint.tex cf:level-compact (coefficient homology carrier compact)
theorem coeffFiltHomologyCarrierTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (n : ℕ) [NeZero n] :
    @CompactSpace _ (coeffFiltHomologyCarrierTopology hlc U W hW n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW (-((n : ℤ) + 1))
  have : @CompactSpace _ tL :=
    coeffFiltLayerTopology_compactSpace hlc U W hW hWcl (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) n) :=
    coeffFiltHomologyCarrierTopology hlc U W hW n
  exact (Equiv.toHomeomorphOfIsInducing
    (coeffFiltHomologyCarrierEquiv U W hW n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The coefficient homology carrier is Hausdorff** for
`coeffFiltHomologyCarrierTopology`. Transported across
`coeffFiltHomologyCarrierEquiv.symm` (inducing by `rfl`) from the Hausdorff
abstract coefficient Tate layer (`coeffFiltLayerTopology_t2Space`). Mirrors
`homologyCarrierTopology_t2Space`. -/
-- blueprint.tex cf:level-compact (coefficient homology carrier Hausdorff)
theorem coeffFiltHomologyCarrierTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hWcl : @IsClosed _ (hlc.topology U.toOpenSubgroup) (SetLike.coe W)) (n : ℕ) [NeZero n] :
    @T2Space _ (coeffFiltHomologyCarrierTopology hlc U W hW n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW (-((n : ℤ) + 1))
  have : @T2Space _ tL :=
    coeffFiltLayerTopology_t2Space hlc U W hW hWcl (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) n) :=
    coeffFiltHomologyCarrierTopology hlc U W hW n
  exact (Equiv.toHomeomorphOfIsInducing
    (coeffFiltHomologyCarrierEquiv U W hW n).symm.toEquiv ⟨rfl⟩).symm.t2Space

/-- **The coefficient homology carrier is a topological additive group** for
`coeffFiltHomologyCarrierTopology`. Transported across
`coeffFiltHomologyCarrierEquiv.symm` (inducing by `rfl`) from the topological
additive group abstract coefficient Tate layer
(`coeffFiltLayerTopology_isTopologicalAddGroup`). Mirrors
`homologyCarrierTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:level-compact (coefficient homology carrier topological add group)
theorem coeffFiltHomologyCarrierTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (W : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hW : ∀ g, W ≤ W.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)) (n : ℕ) [NeZero n] :
    @IsTopologicalAddGroup _ (coeffFiltHomologyCarrierTopology hlc U W hW n) _ := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW)) :=
    coeffFiltLayerTopology hlc U W hW (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    coeffFiltLayerTopology_isTopologicalAddGroup hlc U W hW (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) W hW) n) :=
    coeffFiltHomologyCarrierTopology hlc U W hW n
  exact Topology.IsInducing.isTopologicalAddGroup
    (coeffFiltHomologyCarrierEquiv U W hW n).symm ⟨rfl⟩

end GenericHomologyCarrier

section NormImageTermInstantiation

variable {A : Rep k G}

/-- **Term topology on `tateComplex (layerNormImageRep hVU)`**, the
instantiation of `coeffFiltTermTopology` at the norm-image coefficient module
`N_{U/V} A^V`. -/
-- blueprint.tex cf:flexibility (product topology on Tate terms of `N_{U/V} A^V`)
@[reducible] noncomputable def layerNormImageTermTopology
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (layerNormImageRep (A := A) hVU)).X j) :=
  coeffFiltTermTopology hlc U _ (layerNormImage_le_comap hVU)

/-- Each Tate term of `N_{U/V} A^V` is compact. -/
-- blueprint.tex cf:flexibility (Tate terms of `N_{U/V} A^V` compact)
theorem layerNormImageTermTopology_compactSpace (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (j : ℤ) :
    @CompactSpace _ (layerNormImageTermTopology hlc hVU j) :=
  coeffFiltTermTopology_compactSpace hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU) j

/-- Each Tate term of `N_{U/V} A^V` is Hausdorff. -/
-- blueprint.tex cf:flexibility (Tate terms of `N_{U/V} A^V` Hausdorff)
theorem layerNormImageTermTopology_t2Space (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (j : ℤ) :
    @T2Space _ (layerNormImageTermTopology hlc hVU j) :=
  coeffFiltTermTopology_t2Space hlc U _ (layerNormImage_le_comap hVU) j

/-- Each Tate term of `N_{U/V} A^V` is a topological additive group. -/
-- blueprint.tex cf:flexibility (Tate terms of `N_{U/V} A^V` topological add group)
theorem layerNormImageTermTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (j : ℤ) :
    @IsTopologicalAddGroup _ (layerNormImageTermTopology hlc hVU j) _ :=
  coeffFiltTermTopology_isTopologicalAddGroup hlc U _ (layerNormImage_le_comap hVU) j

/-- The `G/U`-action on `N_{U/V} A^V` is continuous. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` residual action continuous)
theorem layerNormImageCoeffTopology_continuous_rho (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (layerNormImageCoeffTopology hlc hVU) (layerNormImageCoeffTopology hlc hVU)
      ⇑((layerNormImageRep (A := A) hVU).ρ h) :=
  coeffFiltCoeffTopology_continuous_rho hlc U _ (layerNormImage_le_comap hVU) h

/-- Every Tate differential of `N_{U/V} A^V` is continuous. -/
-- blueprint.tex cf:flexibility (Tate differentials of `N_{U/V} A^V` continuous)
theorem layerNormImageTermTopology_continuous_d (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i j : ℤ) :
    @Continuous _ _ (layerNormImageTermTopology hlc hVU i) (layerNormImageTermTopology hlc hVU j)
      ⇑((tateComplex (layerNormImageRep (A := A) hVU)).d i j).hom :=
  coeffFiltTermTopology_continuous_d hlc U _ (layerNormImage_le_comap hVU) i j

/-- **Abstract Tate-layer topology on `(tateCohomologyFunctor i).obj (layerNormImageRep hVU)`**,
the instantiation of `coeffFiltLayerTopology` at the norm-image coefficient module. -/
-- blueprint.tex cf:flexibility (abstract Tate layer topology on `N_{U/V} A^V`)
@[reducible] noncomputable def layerNormImageLayerTopology
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)] (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    TopologicalSpace ((tateCohomologyFunctor i).obj (layerNormImageRep (A := A) hVU)) :=
  coeffFiltLayerTopology hlc U _ (layerNormImage_le_comap hVU) i

/-- The abstract Tate layer of `N_{U/V} A^V` is compact. -/
-- blueprint.tex cf:flexibility (Tate layer of `N_{U/V} A^V` compact)
theorem layerNormImageLayerTopology_compactSpace (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @CompactSpace _ (layerNormImageLayerTopology hlc hVU i) :=
  coeffFiltLayerTopology_compactSpace hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU) i

/-- The abstract Tate layer of `N_{U/V} A^V` is Hausdorff. -/
-- blueprint.tex cf:flexibility (Tate layer of `N_{U/V} A^V` Hausdorff)
theorem layerNormImageLayerTopology_t2Space (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @T2Space _ (layerNormImageLayerTopology hlc hVU i) :=
  coeffFiltLayerTopology_t2Space hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU) i

/-- The abstract Tate layer of `N_{U/V} A^V` is a topological additive group. -/
-- blueprint.tex cf:flexibility (Tate layer of `N_{U/V} A^V` topological add group)
theorem layerNormImageLayerTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @IsTopologicalAddGroup _ (layerNormImageLayerTopology hlc hVU i) _ :=
  coeffFiltLayerTopology_isTopologicalAddGroup hlc U _ (layerNormImage_le_comap hVU) i

/-- **Presentation `AddEquiv`** for the norm-image carrier `Hₙ(G/U, N_{U/V} A^V)`,
the instantiation of `coeffFiltHomologyCarrierEquiv` at `layerNormImageRep hVU`. -/
-- blueprint.tex cf:flexibility (presentation for `Hₙ(G/U, N_{U/V} A^V)`)
-- Transparent wrapper (an instantiation of `coeffFiltHomologyCarrierEquiv`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def layerNormImageHomologyCarrierEquiv {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)] (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ)
    [NeZero n] :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) hVU) ≃+
      groupHomology (layerNormImageRep (A := A) hVU) n :=
  coeffFiltHomologyCarrierEquiv U _ (layerNormImage_le_comap hVU) n

/-- **Homology-carrier topology on `Hₙ(G/U, N_{U/V} A^V)`**, the instantiation of
`coeffFiltHomologyCarrierTopology` at `layerNormImageRep hVU`. -/
-- blueprint.tex cf:level-compact (homology carrier topology on `Hₙ(G/U, N_{U/V} A^V)`)
@[reducible] noncomputable def layerNormImageHomologyCarrierTopology (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    TopologicalSpace (groupHomology (layerNormImageRep (A := A) hVU) n) :=
  coeffFiltHomologyCarrierTopology hlc U _ (layerNormImage_le_comap hVU) n

/-- The homology carrier of `N_{U/V} A^V` is compact. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, N_{U/V} A^V)` compact)
theorem layerNormImageHomologyCarrierTopology_compactSpace (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @CompactSpace _ (layerNormImageHomologyCarrierTopology hlc hVU n) :=
  coeffFiltHomologyCarrierTopology_compactSpace hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU) n

/-- The homology carrier of `N_{U/V} A^V` is Hausdorff. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, N_{U/V} A^V)` Hausdorff)
theorem layerNormImageHomologyCarrierTopology_t2Space (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @T2Space _ (layerNormImageHomologyCarrierTopology hlc hVU n) :=
  coeffFiltHomologyCarrierTopology_t2Space hlc U _ (layerNormImage_le_comap hVU)
    (layerNormImage_isClosed hlc hVU) n

/-- The homology carrier of `N_{U/V} A^V` is a topological additive group. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, N_{U/V} A^V)` topological add group)
theorem layerNormImageHomologyCarrierTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @IsTopologicalAddGroup _ (layerNormImageHomologyCarrierTopology hlc hVU n) _ :=
  coeffFiltHomologyCarrierTopology_isTopologicalAddGroup hlc U _ (layerNormImage_le_comap hVU) n

end NormImageTermInstantiation

section UniversalNormsTermInstantiation

variable {A : Rep k G}

/-- **Term topology on `tateComplex (layerUniversalNormsRep A U)`**, the
instantiation of `coeffFiltTermTopology` at the limit coefficient module
`\UN_U(A)`. -/
-- blueprint.tex cf:universal-norms-lc (product topology on Tate terms of `\UN_U(A)`)
@[reducible] noncomputable def layerUniversalNormsTermTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (layerUniversalNormsRep A U)).X j) :=
  coeffFiltTermTopology hlc U _ (layerUniversalNorms_le_comap A U)

/-- Each Tate term of `\UN_U(A)` is compact. -/
-- blueprint.tex cf:universal-norms-lc (Tate terms of `\UN_U(A)` compact)
theorem layerUniversalNormsTermTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ) :
    @CompactSpace _ (layerUniversalNormsTermTopology hlc U j) :=
  coeffFiltTermTopology_compactSpace hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U) j

/-- Each Tate term of `\UN_U(A)` is Hausdorff. -/
-- blueprint.tex cf:universal-norms-lc (Tate terms of `\UN_U(A)` Hausdorff)
theorem layerUniversalNormsTermTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ) :
    @T2Space _ (layerUniversalNormsTermTopology hlc U j) :=
  coeffFiltTermTopology_t2Space hlc U _ (layerUniversalNorms_le_comap A U) j

/-- Each Tate term of `\UN_U(A)` is a topological additive group. -/
-- blueprint.tex cf:universal-norms-lc (Tate terms of `\UN_U(A)` topological add group)
theorem layerUniversalNormsTermTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℤ) :
    @IsTopologicalAddGroup _ (layerUniversalNormsTermTopology hlc U j) _ :=
  coeffFiltTermTopology_isTopologicalAddGroup hlc U _ (layerUniversalNorms_le_comap A U) j

/-- The `G/U`-action on `\UN_U(A)` is continuous. -/
-- blueprint.tex cf:universal-norms-lc (`\UN_U(A)` residual action continuous)
theorem layerUniversalNormsCoeffTopology_continuous_rho (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (layerUniversalNormsCoeffTopology hlc U)
      (layerUniversalNormsCoeffTopology hlc U)
      ⇑((layerUniversalNormsRep A U).ρ h) :=
  coeffFiltCoeffTopology_continuous_rho hlc U _ (layerUniversalNorms_le_comap A U) h

/-- Every Tate differential of `\UN_U(A)` is continuous. -/
-- blueprint.tex cf:universal-norms-lc (Tate differentials of `\UN_U(A)` continuous)
theorem layerUniversalNormsTermTopology_continuous_d (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i j : ℤ) :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U i)
      (layerUniversalNormsTermTopology hlc U j)
      ⇑((tateComplex (layerUniversalNormsRep A U)).d i j).hom :=
  coeffFiltTermTopology_continuous_d hlc U _ (layerUniversalNorms_le_comap A U) i j

/-- **Abstract Tate-layer topology on the limit coefficient module**
`(tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)`, the instantiation
of `coeffFiltLayerTopology` at `\UN_U(A)`. -/
-- blueprint.tex cf:universal-norms-lc (abstract Tate layer topology on `\UN_U(A)`)
@[reducible] noncomputable def layerUniversalNormsLayerTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
  coeffFiltLayerTopology hlc U _ (layerUniversalNorms_le_comap A U) i

/-- The abstract Tate layer of `\UN_U(A)` is compact. -/
-- blueprint.tex cf:universal-norms-lc (Tate layer of `\UN_U(A)` compact)
theorem layerUniversalNormsLayerTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    @CompactSpace _ (layerUniversalNormsLayerTopology hlc U i) :=
  coeffFiltLayerTopology_compactSpace hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U) i

/-- The abstract Tate layer of `\UN_U(A)` is Hausdorff. -/
-- blueprint.tex cf:universal-norms-lc (Tate layer of `\UN_U(A)` Hausdorff)
theorem layerUniversalNormsLayerTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    @T2Space _ (layerUniversalNormsLayerTopology hlc U i) :=
  coeffFiltLayerTopology_t2Space hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U) i

/-- The abstract Tate layer of `\UN_U(A)` is a topological additive group. -/
-- blueprint.tex cf:universal-norms-lc (Tate layer of `\UN_U(A)` topological add group)
theorem layerUniversalNormsLayerTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    @IsTopologicalAddGroup _ (layerUniversalNormsLayerTopology hlc U i) _ :=
  coeffFiltLayerTopology_isTopologicalAddGroup hlc U _ (layerUniversalNorms_le_comap A U) i

/-- **Presentation `AddEquiv`** for the universal-norms carrier
`Hₙ(G/U, \UN_U(A))`, the instantiation of `coeffFiltHomologyCarrierEquiv` at
`layerUniversalNormsRep A U`. -/
-- blueprint.tex cf:flexibility (presentation for `Hₙ(G/U, \UN_U(A))`)
-- Transparent wrapper (an instantiation of `coeffFiltHomologyCarrierEquiv`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def layerUniversalNormsHomologyCarrierEquiv (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U) ≃+
      groupHomology (layerUniversalNormsRep A U) n :=
  coeffFiltHomologyCarrierEquiv U _ (layerUniversalNorms_le_comap A U) n

/-- **Homology-carrier topology on `Hₙ(G/U, \UN_U(A))`**, the instantiation of
`coeffFiltHomologyCarrierTopology` at `layerUniversalNormsRep A U`. -/
-- blueprint.tex cf:level-compact (homology carrier topology on `Hₙ(G/U, \UN_U(A))`)
@[reducible] noncomputable def layerUniversalNormsHomologyCarrierTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n] :
    TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
  coeffFiltHomologyCarrierTopology hlc U _ (layerUniversalNorms_le_comap A U) n

/-- The homology carrier of `\UN_U(A)` is compact. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, \UN_U(A))` compact)
theorem layerUniversalNormsHomologyCarrierTopology_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n] :
    @CompactSpace _ (layerUniversalNormsHomologyCarrierTopology hlc U n) :=
  coeffFiltHomologyCarrierTopology_compactSpace hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U) n

/-- The homology carrier of `\UN_U(A)` is Hausdorff. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, \UN_U(A))` Hausdorff)
theorem layerUniversalNormsHomologyCarrierTopology_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n] :
    @T2Space _ (layerUniversalNormsHomologyCarrierTopology hlc U n) :=
  coeffFiltHomologyCarrierTopology_t2Space hlc U _ (layerUniversalNorms_le_comap A U)
    (layerUniversalNorms_isClosed hlc U) n

/-- The homology carrier of `\UN_U(A)` is a topological additive group. -/
-- blueprint.tex cf:level-compact (`Hₙ(G/U, \UN_U(A))` topological add group)
theorem layerUniversalNormsHomologyCarrierTopology_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n] :
    @IsTopologicalAddGroup _ (layerUniversalNormsHomologyCarrierTopology hlc U n) _ :=
  coeffFiltHomologyCarrierTopology_isTopologicalAddGroup hlc U _
    (layerUniversalNorms_le_comap A U) n

end UniversalNormsTermInstantiation

section InclusionTateLayerContinuity

/-!
## Tate-layer continuity of the inclusion-induced maps (coefficient filtration)

For the FIXED deck group `G ⧸ U` and `[IsLevelCompact A]`, this section provides
the Tate-LAYER-level continuity of `(tateCohomologyFunctor i).map f` for the four
coefficient-inclusion morphisms of `Rep (G ⧸ U)` of the flexibility filtration
(`layerNormImageSubtype`, `layerUniversalNormsSubtype`, `layerNormImageTowerIncl`,
`layerUniversalNormsToNormImage`).

This is the analytic content, stripped of the presentation transport to the
homology carriers `Hₙ(G/U, …)` (done in the parent task `…-6`). The route
mirrors `NormImageTransitionContinuity.normImageLayer_continuous_tateMap`:
* each coefficient inclusion is `Subtype.val`/`Submodule.inclusion` of
  subspace-topologized closed submodules of the compact ambient layer `A^U`, so
  it is continuous for the coefficient subspace topologies
  (`coeffFiltCoeffTopology`), by `continuous_induced_dom`/`continuous_induced_rng`;
* the degree-`i` Tate term map `(tateComplex.map f).f i` is then continuous for
  the Pi/`Finsupp` term topologies (`coeffFiltTermTopology`), by the coefficient
  term-map engine `tateTermTopo_continuous_map`;
* the induced abstract Tate-layer map `(tateCohomologyFunctor i).map f` is the
  `ShortComplex.homologyMap` of the degree-`i` short-complex morphism, so it is
  continuous by the reusable engine `scLayer_continuous_homologyMap`, since every
  coefficient-filtration layer topology (`coeffFiltLayerTopology`) is
  definitionally the `scLayerTopology` of the relevant degree-`i` short complex.
-/

variable {A : Rep k G} (hlc : IsLevelCompact A)

-- blueprint.tex cf:flexibility (norm-image inclusion coefficient continuous, i ≤ -2)
/-- **Continuity of the norm-image coefficient inclusion** `N_{U/V}A^V ↪ A^U`
(`layerNormImageSubtype hVU`), for the coefficient subspace topologies: the
source `layerNormImageCoeffTopology` is by definition the `Subtype.val`-induced
topology from the ambient `wholeLayerCoeffTopology = hlc.topology U`, and the map
is that very `Subtype.val`; so it is `continuous_induced_dom`. -/
theorem layerNormImageCoeff_continuous_subtype {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @Continuous _ _ (layerNormImageCoeffTopology hlc hVU) (wholeLayerCoeffTopology hlc U)
      ⇑(layerNormImageSubtype (A := A) hVU).hom :=
  continuous_induced_dom

-- blueprint.tex cf:universal-norms-lc (UN inclusion coefficient continuous, i ≤ -2)
/-- **Continuity of the universal-norms coefficient inclusion** `\UN_U(A) ↪ A^U`
(`layerUniversalNormsSubtype A U`), same subspace-inclusion route as
`layerNormImageCoeff_continuous_subtype`. -/
theorem layerUniversalNormsCoeff_continuous_subtype (U : OpenNormalSubgroup G) :
    @Continuous _ _ (layerUniversalNormsCoeffTopology hlc U) (wholeLayerCoeffTopology hlc U)
      ⇑(layerUniversalNormsSubtype A U).hom :=
  continuous_induced_dom

-- blueprint.tex cf:flexibility (norm-image tower inclusion coefficient continuous, i ≤ -2)
/-- **Continuity of the norm-image tower coefficient inclusion**
`N_{U/W}A^W ↪ N_{U/V}A^V` (`layerNormImageTowerIncl hWV hVU`): both coefficient
topologies are `Subtype.val`-induced from the ambient `hlc.topology U`, and the
inclusion `Submodule.inclusion` composed with the target `Subtype.val` is the
source `Subtype.val`; so `continuous_induced_rng.mpr continuous_induced_dom`. -/
theorem layerNormImageCoeff_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @Continuous _ _ (layerNormImageCoeffTopology hlc (hWV.trans hVU))
      (layerNormImageCoeffTopology hlc hVU)
      ⇑(layerNormImageTowerIncl (A := A) hWV hVU).hom := by
  refine continuous_induced_rng.mpr ?_
  exact @continuous_induced_dom _ _
    (Subtype.val : ↥(layerNormImageRep (A := A) (hWV.trans hVU)) →
      ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

-- blueprint.tex cf:universal-norms-lc (UN-to-norm-image coefficient continuous, i ≤ -2)
/-- **Continuity of the universal-norms-to-norm-image coefficient inclusion**
`\UN_U(A) ↪ N_{U/V}A^V` (`layerUniversalNormsToNormImage hVU`), same
two-subspace-inclusion route as `layerNormImageCoeff_continuous_towerIncl`. -/
theorem layerUniversalNormsCoeff_continuous_toNormImage {V U : OpenNormalSubgroup G}
    (hVU : V ≤ U) :
    @Continuous _ _ (layerUniversalNormsCoeffTopology hlc U)
      (layerNormImageCoeffTopology hlc hVU)
      ⇑(layerUniversalNormsToNormImage (A := A) hVU).hom := by
  refine continuous_induced_rng.mpr ?_
  exact @continuous_induced_dom _ _
    (Subtype.val : ↥(layerUniversalNormsRep A U) → ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

-- blueprint.tex cf:flexibility (norm-image inclusion term map continuous, i ≤ -2)
/-- **Term-level continuity of the norm-image inclusion Tate chain map.** The
degree-`i` component `(tateComplex.map (layerNormImageSubtype hVU)).f i` is
continuous for the `coeffFiltTermTopology`/`wholeLayerTermTopology` term
topologies. Instance of `tateTermTopo_continuous_map` on the continuous
coefficient inclusion `layerNormImageCoeff_continuous_subtype`. -/
theorem layerNormImageTerm_continuous_subtype {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @Continuous _ _ (layerNormImageTermTopology hlc hVU i) (wholeLayerTermTopology hlc U i)
      ⇑((tateComplex.map (layerNormImageSubtype (A := A) hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (layerNormImageSubtype (A := A) hVU)
    (layerNormImageCoeffTopology hlc hVU) (wholeLayerCoeffTopology hlc U)
    (layerNormImageCoeffTopology_isTopologicalAddGroup hlc hVU)
    (wholeLayerCoeffTopology_isTopologicalAddGroup hlc U)
    (layerNormImageCoeff_continuous_subtype hlc hVU) i

-- blueprint.tex cf:universal-norms-lc (UN inclusion term map continuous, i ≤ -2)
/-- **Term-level continuity of the universal-norms inclusion Tate chain map.** -/
theorem layerUniversalNormsTerm_continuous_subtype (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U i) (wholeLayerTermTopology hlc U i)
      ⇑((tateComplex.map (layerUniversalNormsSubtype A U)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (layerUniversalNormsSubtype A U)
    (layerUniversalNormsCoeffTopology hlc U) (wholeLayerCoeffTopology hlc U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlc U)
    (wholeLayerCoeffTopology_isTopologicalAddGroup hlc U)
    (layerUniversalNormsCoeff_continuous_subtype hlc U) i

-- blueprint.tex cf:flexibility (norm-image tower inclusion term map continuous, i ≤ -2)
/-- **Term-level continuity of the norm-image tower inclusion Tate chain map.** -/
theorem layerNormImageTerm_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    @Continuous _ _ (layerNormImageTermTopology hlc (hWV.trans hVU) i)
      (layerNormImageTermTopology hlc hVU i)
      ⇑((tateComplex.map (layerNormImageTowerIncl (A := A) hWV hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (layerNormImageTowerIncl (A := A) hWV hVU)
    (layerNormImageCoeffTopology hlc (hWV.trans hVU)) (layerNormImageCoeffTopology hlc hVU)
    (layerNormImageCoeffTopology_isTopologicalAddGroup hlc (hWV.trans hVU))
    (layerNormImageCoeffTopology_isTopologicalAddGroup hlc hVU)
    (layerNormImageCoeff_continuous_towerIncl hlc hWV hVU) i

-- blueprint.tex cf:universal-norms-lc (UN-to-norm-image term map continuous, i ≤ -2)
/-- **Term-level continuity of the universal-norms-to-norm-image inclusion Tate
chain map.** -/
theorem layerUniversalNormsTerm_continuous_toNormImage {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : V ≤ U) (i : ℤ) :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U i)
      (layerNormImageTermTopology hlc hVU i)
      ⇑((tateComplex.map (layerUniversalNormsToNormImage (A := A) hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (layerUniversalNormsToNormImage (A := A) hVU)
    (layerUniversalNormsCoeffTopology hlc U) (layerNormImageCoeffTopology hlc hVU)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlc U)
    (layerNormImageCoeffTopology_isTopologicalAddGroup hlc hVU)
    (layerUniversalNormsCoeff_continuous_toNormImage hlc hVU) i

-- blueprint.tex cf:flexibility (norm-image inclusion Tate-layer map continuous, i ≤ -2)
/-- **Tate-layer continuity of the norm-image inclusion-induced map**
`(tateCohomologyFunctor i).map (layerNormImageSubtype hVU)`, from
`layerNormImageLayerTopology hlc hVU i` to `wholeLayerLayerTopology hlc U i`.
The functorial map is `ShortComplex.homologyMap` of the degree-`i` short-complex
morphism of `tateComplex.map (layerNormImageSubtype hVU)`, and both layer
topologies are `scLayerTopology`; apply `scLayer_continuous_homologyMap` with the
term-map continuity `layerNormImageTerm_continuous_subtype`. -/
theorem layerNormImageLayer_continuous_subtype {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    @Continuous _ _ (layerNormImageLayerTopology hlc hVU i) (wholeLayerLayerTopology hlc U i)
      ⇑((tateCohomologyFunctor i).map (layerNormImageSubtype (A := A) hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (layerNormImageSubtype (A := A) hVU)))
    (layerNormImageTerm_continuous_subtype hlc hVU i)

-- blueprint.tex cf:universal-norms-lc (UN inclusion Tate-layer map continuous, i ≤ -2)
/-- **Tate-layer continuity of the universal-norms inclusion-induced map**
`(tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)`, from
`layerUniversalNormsLayerTopology hlc U i` to `wholeLayerLayerTopology hlc U i`. -/
theorem layerUniversalNormsLayer_continuous_subtype (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    @Continuous _ _ (layerUniversalNormsLayerTopology hlc U i) (wholeLayerLayerTopology hlc U i)
      ⇑((tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (layerUniversalNormsSubtype A U)))
    (layerUniversalNormsTerm_continuous_subtype hlc U i)

-- blueprint.tex cf:flexibility (norm-image tower inclusion Tate-layer map continuous, i ≤ -2)
/-- **Tate-layer continuity of the norm-image tower inclusion-induced map**
`(tateCohomologyFunctor i).map (layerNormImageTowerIncl hWV hVU)`, from
`layerNormImageLayerTopology hlc (hWV.trans hVU) i` to
`layerNormImageLayerTopology hlc hVU i`. -/
theorem layerNormImageLayer_continuous_towerIncl {W V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    @Continuous _ _ (layerNormImageLayerTopology hlc (hWV.trans hVU) i)
      (layerNormImageLayerTopology hlc hVU i)
      ⇑((tateCohomologyFunctor i).map (layerNormImageTowerIncl (A := A) hWV hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (layerNormImageTowerIncl (A := A) hWV hVU)))
    (layerNormImageTerm_continuous_towerIncl hlc hWV hVU i)

-- blueprint.tex cf:universal-norms-lc (UN-to-norm-image Tate-layer map continuous, i ≤ -2)
/-- **Tate-layer continuity of the universal-norms-to-norm-image inclusion-induced
map** `(tateCohomologyFunctor i).map (layerUniversalNormsToNormImage hVU)`, from
`layerUniversalNormsLayerTopology hlc U i` to `layerNormImageLayerTopology hlc hVU i`. -/
theorem layerUniversalNormsLayer_continuous_toNormImage {V U : OpenNormalSubgroup G}
    [Finite (G ⧸ U.toSubgroup)]
    (hVU : V ≤ U) (i : ℤ) :
    @Continuous _ _ (layerUniversalNormsLayerTopology hlc U i)
      (layerNormImageLayerTopology hlc hVU i)
      ⇑((tateCohomologyFunctor i).map (layerUniversalNormsToNormImage (A := A) hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (layerUniversalNormsToNormImage (A := A) hVU)))
    (layerUniversalNormsTerm_continuous_toNormImage hlc hVU i)

end InclusionTateLayerContinuity

section InclusionHomologyContinuity

variable {A : Rep k G}

/-- **Continuity of the norm-image inclusion-induced homology map**
`Hₙ(𝟙, N_{U/V} A^V ↪ A^U)` (`cf:flexibility`, coefficient level, `n ≥ 1`).
The `G/U`-representation inclusion `layerNormImageSubtype hVU : N_{U/V} A^V ↪ A^U`
induces `groupHomology.map (𝟙 (G ⧸ U)) (layerNormImageSubtype hVU) n :
Hₙ(G/U, N_{U/V} A^V) ⟶ Hₙ(G/U, A^U)`, and this map is continuous from the
coefficient-level `layerNormImageHomologyCarrierTopology` on the source to the
whole-layer `homologyCarrierTopology` on the target `Hₙ(G/U, A^U)`.

Proof route (descent-plumbing/transport, deferred): the map is the transport,
across the presentation homeomorphisms `coeffFiltHomologyCarrierEquiv` (source)
and `homologyCarrierEquiv` (target, both inducing by `rfl`), of the Tate-layer
inclusion-induced map `(tateCohomologyFunctor (-(n+1))).map (layerNormImageSubtype hVU)`,
via the presentation naturality square `tateNegLayerPresentation_inclusion_conj`;
the Tate-layer continuity is the analytic content discharged by the helper task
via the reusable engine `scLayer_continuous_homologyMap` on the coordinatewise
subspace inclusion `Subtype.val` (`continuous_induced_dom`). -/
-- blueprint.tex cf:flexibility (norm-image inclusion homology map continuous, n ≥ 1)
theorem layerNormImageSubtype_homology_continuous (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @Continuous _ _ (layerNormImageHomologyCarrierTopology hlc hVU n)
      (homologyCarrierTopology hlc U n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageSubtype (A := A) hVU) n).hom := by
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) hVU)) :=
    layerNormImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    layerNormImageHomologyCarrierTopology hlc hVU n
  let tCU : TopologicalSpace (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
    homologyCarrierTopology hlc U n
  have heV : @Continuous _ _ tCV tLV ⇑(layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(homologyCarrierEquiv (A := A) U n) :=
    (Equiv.toHomeomorphOfIsInducing
      (homologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLV tLU
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map (layerNormImageSubtype (A := A) hVU)).hom :=
    layerNormImageLayer_continuous_subtype hlc hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (homologyCarrierEquiv (A := A) U n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map (layerNormImageSubtype (A := A) hVU)).hom
          ((layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm x))) :=
    (heU.comp hmid).comp heV
  have hconj := tateNegIsoHomology_hom_naturality (layerNormImageSubtype (A := A) hVU)
    (-((n : ℤ) + 1)) n rfl
  have coeU : ∀ z, (homologyCarrierEquiv (A := A) U n) z
      = (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup)
        (-((n : ℤ) + 1)) n rfl).hom.hom z :=
    fun _ => rfl
  have coeVsymm : ∀ x, (layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm x
      = (tateNegIsoHomology (layerNormImageRep (A := A) hVU)
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) hVU) ⟶
        groupHomology (Rep.quotientToInvariants A U.toSubgroup) n =>
      m.hom ((tateNegIsoHomology (layerNormImageRep (A := A) hVU)
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-- **Continuity of the universal-norms inclusion-induced homology map**
`Hₙ(𝟙, \UN_U(A) ↪ A^U)` (`cf:universal-norms-lc`, coefficient level, `n ≥ 1`).
The `G/U`-representation inclusion `layerUniversalNormsSubtype A U : \UN_U(A) ↪ A^U`
induces `groupHomology.map (𝟙 (G ⧸ U)) (layerUniversalNormsSubtype A U) n :
Hₙ(G/U, \UN_U(A)) ⟶ Hₙ(G/U, A^U)`, continuous from the coefficient-level
`layerUniversalNormsHomologyCarrierTopology` on the source to the whole-layer
`homologyCarrierTopology` on the target. Same transport route as
`layerNormImageSubtype_homology_continuous`. -/
-- blueprint.tex cf:universal-norms-lc (UN inclusion homology map continuous, n ≥ 1)
theorem layerUniversalNormsSubtype_homology_continuous (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    @Continuous _ _ (layerUniversalNormsHomologyCarrierTopology hlc U n)
      (homologyCarrierTopology hlc U n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsSubtype A U) n).hom := by
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    layerUniversalNormsLayerTopology hlc U (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace
      (groupHomology (layerUniversalNormsRep A U) n) :=
    layerUniversalNormsHomologyCarrierTopology hlc U n
  let tCU : TopologicalSpace (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
    homologyCarrierTopology hlc U n
  have heV : @Continuous _ _ tCV tLV
      ⇑(layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(homologyCarrierEquiv (A := A) U n) :=
    (Equiv.toHomeomorphOfIsInducing
      (homologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLV tLU
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map (layerUniversalNormsSubtype A U)).hom :=
    layerUniversalNormsLayer_continuous_subtype hlc U (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (homologyCarrierEquiv (A := A) U n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map (layerUniversalNormsSubtype A U)).hom
          ((layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm x))) :=
    (heU.comp hmid).comp heV
  have hconj := tateNegIsoHomology_hom_naturality (layerUniversalNormsSubtype A U)
    (-((n : ℤ) + 1)) n rfl
  have coeU : ∀ z, (homologyCarrierEquiv (A := A) U n) z
      = (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup)
        (-((n : ℤ) + 1)) n rfl).hom.hom z :=
    fun _ => rfl
  have coeVsymm : ∀ x, (layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm x
      = (tateNegIsoHomology (layerUniversalNormsRep A U)
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U) ⟶
        groupHomology (Rep.quotientToInvariants A U.toSubgroup) n =>
      m.hom ((tateNegIsoHomology (layerUniversalNormsRep A U)
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-- **Continuity of the intra-filtration norm-image tower inclusion homology map**
`Hₙ(𝟙, N_{U/W} A^W ↪ N_{U/V} A^V)` (`cf:flexibility`, coefficient level, `n ≥ 1`),
for `W ≤ V ≤ U`. The tower inclusion `layerNormImageTowerIncl hWV hVU` induces
`groupHomology.map (𝟙 (G ⧸ U)) (layerNormImageTowerIncl hWV hVU) n :
Hₙ(G/U, N_{U/W} A^W) ⟶ Hₙ(G/U, N_{U/V} A^V)`, continuous for the coefficient-level
`layerNormImageHomologyCarrierTopology` on source and target. Both carriers are
coefficient-level here (subspace embedding `N_{U/W} A^W ↪ N_{U/V} A^V`), so the
transport uses `coeffFiltHomologyCarrierEquiv` on both sides. -/
-- blueprint.tex cf:flexibility (norm-image tower inclusion homology map continuous, n ≥ 1)
theorem layerNormImageTowerIncl_homology_continuous (hlc : IsLevelCompact A)
    {W V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    @Continuous _ _ (layerNormImageHomologyCarrierTopology hlc (hWV.trans hVU) n)
      (layerNormImageHomologyCarrierTopology hlc hVU n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageTowerIncl (A := A) hWV hVU) n).hom := by
  let tLW : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) (hWV.trans hVU))) :=
    layerNormImageLayerTopology hlc (hWV.trans hVU) (-((n : ℤ) + 1))
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) hVU)) :=
    layerNormImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  let tCW : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) (hWV.trans hVU)) n) :=
    layerNormImageHomologyCarrierTopology hlc (hWV.trans hVU) n
  let tCV : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    layerNormImageHomologyCarrierTopology hlc hVU n
  have heW : @Continuous _ _ tCW tLW
      ⇑(layerNormImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (layerNormImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm.toEquiv ⟨rfl⟩).continuous
  have heV : @Continuous _ _ tLV tCV ⇑(layerNormImageHomologyCarrierEquiv (A := A) hVU n) :=
    (Equiv.toHomeomorphOfIsInducing
      (layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLW tLV
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map
          (layerNormImageTowerIncl (A := A) hWV hVU)).hom :=
    layerNormImageLayer_continuous_towerIncl hlc hWV hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCW tCV
      (fun x => (layerNormImageHomologyCarrierEquiv (A := A) hVU n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map
            (layerNormImageTowerIncl (A := A) hWV hVU)).hom
          ((layerNormImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm x))) :=
    (heV.comp hmid).comp heW
  have hconj := tateNegIsoHomology_hom_naturality (layerNormImageTowerIncl (A := A) hWV hVU)
    (-((n : ℤ) + 1)) n rfl
  have coeV : ∀ z, (layerNormImageHomologyCarrierEquiv (A := A) hVU n) z
      = (tateNegIsoHomology (layerNormImageRep (A := A) hVU)
          (-((n : ℤ) + 1)) n rfl).hom.hom z := fun _ => rfl
  have coeWsymm : ∀ x, (layerNormImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm x
      = (tateNegIsoHomology (layerNormImageRep (A := A) (hWV.trans hVU))
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeV, coeWsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj
          (layerNormImageRep (A := A) (hWV.trans hVU)) ⟶
        groupHomology (layerNormImageRep (A := A) hVU) n =>
      m.hom ((tateNegIsoHomology (layerNormImageRep (A := A) (hWV.trans hVU))
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-- **Continuity of the universal-norms-to-norm-image inclusion homology map**
`Hₙ(𝟙, \UN_U(A) ↪ N_{U/V} A^V)` (`cf:universal-norms-lc`, coefficient level,
`n ≥ 1`), for `V ≤ U`. The inclusion `layerUniversalNormsToNormImage hVU` induces
`groupHomology.map (𝟙 (G ⧸ U)) (layerUniversalNormsToNormImage hVU) n :
Hₙ(G/U, \UN_U(A)) ⟶ Hₙ(G/U, N_{U/V} A^V)`, continuous from
`layerUniversalNormsHomologyCarrierTopology` on the source to
`layerNormImageHomologyCarrierTopology` on the target. Both carriers are
coefficient-level. -/
-- blueprint.tex cf:universal-norms-lc (UN-to-norm-image inclusion homology map continuous, n ≥ 1)
theorem layerUniversalNormsToNormImage_homology_continuous (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
    (hVU : V ≤ U) (n : ℕ) [NeZero n] :
    @Continuous _ _ (layerUniversalNormsHomologyCarrierTopology hlc U n)
      (layerNormImageHomologyCarrierTopology hlc hVU n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) hVU) n).hom := by
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    layerUniversalNormsLayerTopology hlc U (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerNormImageRep (A := A) hVU)) :=
    layerNormImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  let tCV : TopologicalSpace
      (groupHomology (layerUniversalNormsRep A U) n) :=
    layerUniversalNormsHomologyCarrierTopology hlc U n
  let tCU : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    layerNormImageHomologyCarrierTopology hlc hVU n
  have heV : @Continuous _ _ tCV tLV
      ⇑(layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(layerNormImageHomologyCarrierEquiv (A := A) hVU n) :=
    (Equiv.toHomeomorphOfIsInducing
      (layerNormImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).symm.continuous
  have hmid : @Continuous _ _ tLV tLU
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map
          (layerUniversalNormsToNormImage (A := A) hVU)).hom :=
    layerUniversalNormsLayer_continuous_toNormImage hlc hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (layerNormImageHomologyCarrierEquiv (A := A) hVU n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map
            (layerUniversalNormsToNormImage (A := A) hVU)).hom
          ((layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm x))) :=
    (heU.comp hmid).comp heV
  have hconj := tateNegIsoHomology_hom_naturality (layerUniversalNormsToNormImage (A := A) hVU)
    (-((n : ℤ) + 1)) n rfl
  have coeU : ∀ z, (layerNormImageHomologyCarrierEquiv (A := A) hVU n) z
      = (tateNegIsoHomology (layerNormImageRep (A := A) hVU)
          (-((n : ℤ) + 1)) n rfl).hom.hom z := fun _ => rfl
  have coeVsymm : ∀ x, (layerUniversalNormsHomologyCarrierEquiv (A := A) U n).symm x
      = (tateNegIsoHomology (layerUniversalNormsRep A U)
          (-((n : ℤ) + 1)) n rfl).inv.hom x := fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U) ⟶
        groupHomology (layerNormImageRep (A := A) hVU) n =>
      m.hom ((tateNegIsoHomology (layerUniversalNormsRep A U)
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end InclusionHomologyContinuity

end CFT.ClassFormations
