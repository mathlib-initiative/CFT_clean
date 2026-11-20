/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationTermCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Part 9: continuity of the degree-`(-1)` deflation term map (`cf:universal-norms-lc`)

This module states the degree-`(-1)` case of the deflation term-continuity
deliverable (blueprint.tex 7268–7302, `\label{cf:universal-norms-lc}`), the
second of the three continuity lemmas of the parent
`class-formations-6-5-5-5-2-2-2`.

## The concrete term map, and why the statement differs from the `i = 0` / `i ≤ -2`
cases

Unlike degrees `i = 0` and `i ≤ -2`, the degree-`(-1)` deflation
`deflationTateNegOne` is **not** presented as a `ShortComplex` chain map on the
Tate complex terms `(Fin m → G ⧸ V) →₀ (A^V)`; it is defined directly on the
degree-`(-1)` *modified-homology* presentation
`Ĥ⁻¹(G/X, A^X) ≅ {}_{N_{G/X}}(A^X) / I_{G/X} A^X`
(`modifiedHomologyZeroIsoTateNegOne`).  Its conjugated form
`deflationTateNegOne_conj` (Deflation.lean:1563) cancels the two presentation
isos and exhibits the underlying arrow as the `Submodule.mapQ` induced by the
**coefficient norm on norm kernels**

  `coeffNormNormKer (Rep.quotientToInvariants A V) (quotOfQuot V U)`
    `: {}_{N_{G/V}}(A^V) →ₗ {}_{N_{(G/V)/(U/V)}}((A^V)^{U/V})`   (Deflation.lean:542),

i.e. `N_{U/V} = ∑_{σ ∈ U/V} ρ(σ)` restricted to the two norm kernels.  This is a
map between the **norm-kernel submodules** of the raw coefficient layers, *not*
between the Finsupp Tate terms carried by `wholeTermTopology`/`interTermTopology`.
Consequently the faithful continuity statement is for the natural per-layer
**subspace topologies** on the two norm kernels — the same subspace topologies
used throughout the universal-norm fibre systems
(`UNFibreSystem`, `NegOneFibreSystem`):

* **source**: subspace of `fixedRep A V` under `flexFactorTopology hlc V`
  (`= hlc.topology V.toOpenSubgroup`, the raw level-compact coefficient topology
  used by `interLevelCompact A V hlc`);
* **target**: subspace of `fixedRep (Rep.quotientToInvariants A V) (U/V)` under
  `flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U)`
  (`= interCoeffTopology`, the transported intermediate coefficient topology).

## Reuse

The source and target factor topologies are `flexFactorTopology`
(`FlexibilityProduct.lean`) at the base `hlc` and at the transferred
`interLevelCompact A V hlc` (`DeflationTermCompact.lean`); the intended proof
route reduces (via `continuous_induced_rng`) to continuity of the underlying norm
sum `normEndo = ∑_{σ ∈ U/V} ρ(σ)`, a finite sum of single-layer actions closed by
`continuous_layerAction` / `IsLevelCompact.continuous_sigmaMap` transported across
the `layerEquiv` identification of `interTopology`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A : Rep k G} (V U : OpenNormalSubgroup G)

-- Seam on `interLevelCompact` (verdict api-lemma, `dashboard/definitions/`): peeling its layer
-- topology needs the `topology` field unfolded; `rw [interLevelCompact_topology]` does not match
-- the goal's topology term (see `dashboard/annotations.json`).
set_option backward.isDefEq.respectTransparency false in
/-- **Continuity of the degree-`(-1)` deflation term map** (`cf:universal-norms-lc`,
blueprint.tex 7268–7302), the second of the three continuity lemmas of
`class-formations-6-5-5-5-2-2-2`.

The concrete degree-`(-1)` deflation term map is the coefficient norm on norm
kernels `coeffNormNormKer (Rep.quotientToInvariants A V) (U/V)` (from
`deflationTateNegOne_conj`).  It is continuous for the per-layer **subspace
topologies** on the two norm kernels: the source inherits `flexFactorTopology
hlc V` on `A^V`, the target inherits `flexFactorTopology (interLevelCompact A V
hlc) (U/V)` (`= interCoeffTopology`) on `(A^V)^{U/V}`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degree -1
-- Length (~70 lines): the degree-`(-1)` twin of `wholeCoeffTopology_continuous_deflCoeff`
-- with two extra peels (norm-kernel subtypes). The shared closed-embedding step was extracted as
-- `IsLevelCompact.isEmbedding_sigmaMap_one`; the rest is instance registration of bundled
-- topologies and the finite-sum rewrite. The strategy is direct (not circular); the seam on
-- `interLevelCompact` is the construction point recorded in `dashboard/annotations.json`.
theorem interTermTopology_continuous_coeffNormNormKer (hlc : IsLevelCompact A) :
    @Continuous _ _
      (TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc V))
      (TopologicalSpace.induced (Subtype.val)
        (flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U)))
      ⇑(coeffNormNormKer (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) := by
  classical
  -- Abbreviations for the intermediate representation, the layer subgroup, and
  -- the preimage layer `P = π⁻¹(U/V) ⊆ G`.
  set A' : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA'
  set W'op : OpenSubgroup (G ⧸ V.toSubgroup) := (quotOfQuotONS V U).toOpenSubgroup with hW'op
  set P : OpenSubgroup G := preimSub V W'op with hP
  -- The relevant per-layer level-compact topologies.
  let tCoV : TopologicalSpace A' := flexFactorTopology hlc V
  let tP : TopologicalSpace (invSub A P) := hlc.topology P
  have : T2Space A' := hlc.t2Space V.toOpenSubgroup
  have : IsTopologicalAddGroup A' := hlc.topologicalAddGroup V.toOpenSubgroup
  -- `V ⊆ P`, so the identity action `sigmaMap A 1` is the inclusion `A^P ↪ A^V`.
  have hVP : ∀ v : G, v ∈ V.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ P := by
    intro v hv
    have hmk : (QuotientGroup.mk' V.toSubgroup) v = 1 := (QuotientGroup.eq_one_iff _).2 hv
    rw [hP, mem_preimSub]
    simp only [inv_one, one_mul, mul_one, hmk]
    exact one_mem _
  set incl : invSub A P →ₗ[k] invSub A V.toOpenSubgroup :=
    sigmaMap A (1 : G) hVP with hincl
  have hemb : @Topology.IsEmbedding _ _ tP tCoV incl :=
    hlc.isEmbedding_sigmaMap_one P V.toOpenSubgroup hVP
  -- The conjugation hypothesis for the coset action maps `sigmaMap A (out τ)`.
  have hτ : ∀ τ : ↥(quotOfQuot V.toSubgroup U.toSubgroup), ∀ v : G,
      v ∈ V.toOpenSubgroup →
      ((τ.val : G ⧸ V.toSubgroup).out)⁻¹ * v * ((τ.val : G ⧸ V.toSubgroup).out)
        ∈ V.toOpenSubgroup :=
    fun _ v hv => (inferInstance : (V.toSubgroup).Normal).conj_mem' v hv _
  -- The finite sum of coset actions `N = ∑_{τ ∈ U/V} (out τ)·(-)` on `A^V`.
  have hΨcont : @Continuous _ _ tCoV tCoV
      (fun a : A' => ∑ τ : ↥(quotOfQuot V.toSubgroup U.toSubgroup),
        sigmaMap A ((τ.val : G ⧸ V.toSubgroup).out) (hτ τ) a) := by
    refine continuous_finsetSum Finset.univ (fun τ _ => ?_)
    exact hlc.continuous_sigmaMap V.toOpenSubgroup V.toOpenSubgroup _ (hτ τ)
  -- Peel the target norm-kernel subtype topology.
  refine continuous_induced_rng.2 ?_
  -- Peel the `layerEquiv`-induced intermediate layer topology.
  refine continuous_induced_rng.2 ?_
  -- Reduce along the closed embedding `incl : A^P ↪ A^V`.
  rw [hemb.continuous_iff]
  -- On underlying `A`-values, `incl ∘ layerEquiv ∘ N_{U/V}` is the finite sum of
  -- coset actions, precomposed with the norm-kernel inclusion.
  refine (hΨcont.comp (?_ : @Continuous _ _
      (TopologicalSpace.induced (Subtype.val) (flexFactorTopology hlc V)) tCoV
      (Subtype.val : ContinuousCohomology.normKer A' → A'))).congr ?_
  · exact continuous_induced_dom
  · intro c
    apply Subtype.ext
    -- Simplify the `incl ∘ layerEquiv ∘ coeffNormNormKer` side to
    -- `(normEndo A' (U/V) c.1).1`.
    simp only [Function.comp_apply, hincl, sigmaMap_apply, map_one,
      one_apply_eq_self]
    rw [layerEquiv_apply_coe]
    have hcoe := congrArg Subtype.val
      (coeffNormNormKer_coe A' (quotOfQuot V.toSubgroup U.toSubgroup) c)
    refine Eq.trans ?_ hcoe.symm
    rw [normEndo_apply]
    change ((∑ τ : ↥(quotOfQuot V.toSubgroup U.toSubgroup),
          sigmaMap A ((τ.val : G ⧸ V.toSubgroup).out) (hτ τ) (c.val)) :
            invSub A V.toOpenSubgroup).val
        = ((∑ τ : ↥(quotOfQuot V.toSubgroup U.toSubgroup),
            A'.ρ (τ.val) (c.val)) : A'.V).val
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [sigmaMap_apply]
    -- `(A'.ρ τ.1 c.1).1 = A.ρ (out τ.1) c.1.1` via `mk (out τ.1) = τ.1`.
    conv_rhs => rw [show (τ.val : G ⧸ V.toSubgroup)
        = QuotientGroup.mk ((τ.val : G ⧸ V.toSubgroup).out) from (Quotient.out_eq _).symm]
    rw [fixedRep_ρ_mk_coe]

end ClassFieldTheory
