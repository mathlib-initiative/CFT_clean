/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESDefs
import CFT.ClassFormations.FlexibilityProduct
import CFT.ClassFormations.FlexibilityLayerCompact
import CFT.Foundations.Annihilation

/-!
# Part 9: compact topology on the whole-layer Tate groups `Θⁱ(G/U, A^U)`

This module builds the compact Hausdorff topological-additive-group structure on
the **whole-layer** Tate groups of the flexibility lemma `\label{cf:flexibility}`
(blueprint.tex ~7353–7368):

  `Θⁱ(G/U, A^U) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)`.

It is the direct mirror of `CFT/ClassFormations/FlexibilityLayerCompact.lean`
(`flexCoeffTopology` / `flexTermTopology` / `flexLayerTopology` + their
`_compactSpace` / `_t2Space` / `_isTopologicalAddGroup`) and
`CFT/Duality/FiniteLayerCompact.lean`, but with the coefficient module the **full**
compact layer `A^U = Rep.quotientToInvariants A U.toSubgroup` rather than a flexibility submodule.

## Key simplification vs. the flexibility case

`A^U = Rep.quotientToInvariants A U.toSubgroup` is *directly* a level-compact layer, so its
coefficient topology is simply the bundled level-compact topology at `U`,

  `wholeCoeffTopology hlc U := hlc.topology U.toOpenSubgroup`

(as in `FiniteLayerCompact.coeffTopology`), with **no** closedness premise `hcl`
needed — it is the whole compact layer. Its `CompactSpace` / `T2Space` /
`IsTopologicalAddGroup` come straight from `hlc.compactSpace` / `hlc.t2Space` /
`hlc.topologicalAddGroup`, and the coefficient action is continuous by
`continuous_layerAction` directly (no subspace `continuous_induced_rng` bridge).

## Main definitions

* `wholeCoeffTopology hlc U` — the level-compact topology on `A^U`.
* `wholeTermTopology hlc U j` — the product / `Finsupp` topology on the degree-`j`
  term of `tateComplex (Rep.quotientToInvariants A U.toSubgroup)`.
* `wholeLayerTopology hlc U i` — the transported compact-Hausdorff
  topological-group topology on `Θⁱ(G/U, A^U)`.

with the accompanying `CompactSpace` / `T2Space` / `IsTopologicalAddGroup`
facts/instances. The homology-model construction is degree-uniform; the bound
`i ≤ -2` in the blueprint is not needed for the construction itself.
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations
universe u

/-- `Fintype` from `Finite`, local to this module: the presentation isos and finite sums
need an enumeration of the finite (quotient) groups the statements carry as `[Finite _]`. -/
noncomputable local instance instFintypeOfFiniteWholeLayerCompact (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section CoefficientTopology

variable {A : Rep k G}

/-- **Compact Hausdorff topology on the whole coefficient layer** `A^U`
(`cf:flexibility`, blueprint.tex ~7353). The carrier `↥(Rep.quotientToInvariants A U.toSubgroup)`
is (defeq) the level-compact layer `invSub A U.toOpenSubgroup`, so we reuse the
bundled level-compact topology `hlc.topology U.toOpenSubgroup` directly. Mirrors
`CFT.Duality.coeffTopology`; unlike `flexCoeffTopology` no `Subtype.val`-induced
subspace topology is needed. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
@[reducible] noncomputable def wholeCoeffTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
  hlc.topology U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is compact** for `wholeCoeffTopology`, straight from
`hlc.compactSpace U.toOpenSubgroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeCoeffTopology_compactSpace
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @CompactSpace _ (wholeCoeffTopology hlc U) :=
  hlc.compactSpace U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is Hausdorff** for `wholeCoeffTopology`, straight from
`hlc.t2Space U.toOpenSubgroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeCoeffTopology_t2Space
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @T2Space _ (wholeCoeffTopology hlc U) :=
  hlc.t2Space U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`A^U` is a topological additive group** for `wholeCoeffTopology`, straight
from `hlc.topologicalAddGroup U.toOpenSubgroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (wholeCoeffTopology hlc U) _ :=
  hlc.topologicalAddGroup U.toOpenSubgroup

end CoefficientTopology

section TermTopology

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

private abbrev wholeCoeffMod (A : Rep k G)
    (U : OpenNormalSubgroup G) := ↥(Rep.quotientToInvariants A U.toSubgroup)

/-- **Product topology on the terms of `tateComplex (Rep.quotientToInvariants A U.toSubgroup)`**
(`cf:flexibility`, blueprint.tex ~7353). Every term is a finite index set of
copies of the compact coefficient module `A^U` (topology `wholeCoeffTopology`):
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `((Fin m → G ⧸ U) → M)`, a genuine `Pi`, with the product topology;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `((Fin m → G ⧸ U) →₀ M)`, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology.

Mirrors `flexTermTopology` / `termTopology` with factor topology
`wholeCoeffTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
@[reducible] noncomputable def wholeTermTopology :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => wholeCoeffMod A U) (fun _ => wholeCoeffTopology hlc U)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCoeffMod A U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → wholeCoeffMod A U))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => wholeCoeffMod A U) (fun _ => wholeCoeffTopology hlc U))

/-- Each whole-layer Tate term is compact for `wholeTermTopology`: a product of
copies of the compact coefficient group (nonneg), or its homeomorphic `Finsupp`
image (neg). No closedness premise needed. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_compactSpace (j : ℤ) :
    @CompactSpace _ (wholeTermTopology hlc U j) := by
  let : TopologicalSpace (wholeCoeffMod A U) := wholeCoeffTopology hlc U
  let : CompactSpace (wholeCoeffMod A U) := wholeCoeffTopology_compactSpace hlc U
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCoeffMod A U) :=
        wholeTermTopology hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each whole-layer Tate term is Hausdorff for `wholeTermTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_t2Space (j : ℤ) :
    @T2Space _ (wholeTermTopology hlc U j) := by
  let : TopologicalSpace (wholeCoeffMod A U) := wholeCoeffTopology hlc U
  let : T2Space (wholeCoeffMod A U) := wholeCoeffTopology_t2Space hlc U
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCoeffMod A U) :=
        wholeTermTopology hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each whole-layer Tate term is a topological additive group for
`wholeTermTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (wholeTermTopology hlc U j) _ := by
  let : TopologicalSpace (wholeCoeffMod A U) := wholeCoeffTopology hlc U
  let : IsTopologicalAddGroup (wholeCoeffMod A U) :=
    wholeCoeffTopology_isTopologicalAddGroup hlc U
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
          (Int.negSucc m)) :=
        wholeTermTopology hlc U (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCoeffMod A U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → wholeCoeffMod A U)) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

private abbrev wholeCM (A : Rep k G) (U : OpenNormalSubgroup G) :=
  ↥(Rep.quotientToInvariants A U.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`.
Mirrors `flex_neg_one_pow_smul_eq_zsmul`. -/
private theorem whole_neg_one_pow_smul_eq_zsmul (n : ℕ)
    (y : ↥(Rep.quotientToInvariants A U.toSubgroup)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree whole-layer Tate differential**
(cochain coboundary), mirroring `flexTermTopology_continuous_cochain_d`. The
coefficient action `(Rep.quotientToInvariants A U.toSubgroup).ρ (g 0)` is continuous by
`continuous_layerAction hlc U (g 0)` directly. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (wholeTermTopology hlc U (n : ℤ)) (wholeTermTopology hlc U ((n : ℤ) + 1))
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace (wholeCM A U) := wholeCoeffTopology hlc U
  let : IsTopologicalAddGroup (wholeCM A U) :=
    wholeCoeffTopology_isTopologicalAddGroup hlc U
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → wholeCM A U)
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → wholeCM A U)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (Rep.quotientToInvariants A U.toSubgroup) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (continuous_layerAction hlc U (g 0)).comp (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) → wholeCM A U =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact whole_neg_one_pow_smul_eq_zsmul U _ (a (Fin.contractNth j (· * ·) g))

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the strictly-negative-degree whole-layer Tate differential**
(chain boundary), mirroring `flexTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
-- Long proof (≈72 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly bookkeeping: the topology `let`s pin the term topologies on
--   both spellings of the carriers (`tateComplex.X` vs the `Finsupp` model), then the chain
--   boundary is written coordinatewise and each summand is shown continuous.
-- * General lemma to extract, or a construction to fix?  The shared pieces (evaluation and
--   `whole_neg_one_pow_smul_eq_zsmul`) are already extracted; the `let` block is the cost of
--   `wholeTermTopology` being defined by cases on the degree.  Mirrors
--   `flexTermTopology_continuous_chain_d`.
-- * Strategy suboptimal or circular?  Not circular (only earlier continuity lemmas are used).
theorem wholeTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (wholeTermTopology hlc U (-(m + 2 : ℤ)))
      (wholeTermTopology hlc U (-(m + 1 : ℤ)))
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-(m + 2 : ℤ))
          (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace (wholeCM A U) := wholeCoeffTopology hlc U
  have : IsTopologicalAddGroup (wholeCM A U) :=
    wholeCoeffTopology_isTopologicalAddGroup hlc U
  let tDomX : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (-(m + 2 : ℤ))) :=
    wholeTermTopology hlc U (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (-(m + 1 : ℤ))) :=
    wholeTermTopology hlc U (-(m + 1 : ℤ))
  let tDom : TopologicalSpace ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) :=
    wholeTermTopology hlc U (-(m + 2 : ℤ))
  let tCod : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) :=
    wholeTermTopology hlc U (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d
            (Rep.quotientToInvariants A U.toSubgroup) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → wholeCM A U) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → wholeCM A U) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : wholeTermTopology hlc U (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : wholeTermTopology hlc U (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (wholeTermTopology hlc U (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ wholeCM A U => x g) := by
    intro g
    have he : @Continuous _ _ (wholeTermTopology hlc U (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  simp only [Function.comp_apply]
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ wholeCM A U =>
        (eC ((groupHomology.inhomogeneousChains.d
            (Rep.quotientToInvariants A U.toSubgroup) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d (Rep.quotientToInvariants A U.toSubgroup) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d
        (Rep.quotientToInvariants A U.toSubgroup) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d
      (Rep.quotientToInvariants A U.toSubgroup) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [h, ↓reduceIte]
      exact (continuous_layerAction hlc U (g 0)⁻¹).comp (hDomEval g)
    · simp only [h, ↓reduceIte]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [h, ↓reduceIte]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) => ?_)
      simp only [Function.comp_apply]
      exact (whole_neg_one_pow_smul_eq_zsmul U _ (x g)).symm
    · simp only [h, ↓reduceIte, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam whole-layer Tate differential** `d (-1) 0`,
the Tate norm, mirroring `flexTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the Tate norm is a finite sum of continuous `ρ g`; the length
--   is the carrier/topology identification at the norm seam (`d (-1) 0`) on both sides.
-- * General lemma to extract, or a construction to fix?  None beyond `continuous_layerAction`,
--   already a lemma; mirrors `flexTermTopology_continuous_tateNorm`.
-- * Strategy suboptimal or circular?  Neither.
theorem wholeTermTopology_continuous_tateNorm :
    @Continuous _ _ (wholeTermTopology hlc U (-1)) (wholeTermTopology hlc U 0)
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d (-1) 0).hom := by
  let : TopologicalSpace (wholeCM A U) := wholeCoeffTopology hlc U
  let : IsTopologicalAddGroup (wholeCM A U) :=
    wholeCoeffTopology_isTopologicalAddGroup hlc U
  have hnorm : @Continuous _ _ (wholeCoeffTopology hlc U) (wholeCoeffTopology hlc U)
      ⇑((Rep.quotientToInvariants A U.toSubgroup).ρ.norm) := by
    have hval : ⇑((Rep.quotientToInvariants A U.toSubgroup).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup, (Rep.quotientToInvariants A U.toSubgroup).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, (Rep.quotientToInvariants A U.toSubgroup).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => continuous_layerAction hlc U h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) :=
    wholeTermTopology hlc U (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ wholeCM A U) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → wholeCM A U)) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ wholeCM A U,
      ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom) f = fun _ : (Fin 0 →
          (G ⧸ U.toSubgroup)) =>
        (Rep.quotientToInvariants A U.toSubgroup).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → wholeCM A U =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (Rep.quotientToInvariants A U.toSubgroup).ρ.norm
            (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → wholeCM A U =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (Rep.quotientToInvariants A U.toSubgroup).ρ.norm
          (F' default)) (⇑e f)
    = ⇑((Rep.quotientToInvariants A U.toSubgroup).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every whole-layer Tate-complex differential**
(`cf:flexibility`, blueprint.tex ~7353). For all `i j : ℤ`, the differential
`(tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d i j` is continuous for the
`wholeTermTopology` term topologies. Dispatches on the successor relation to
`wholeTermTopology_continuous_cochain_d`, `wholeTermTopology_continuous_chain_d`,
and `wholeTermTopology_continuous_tateNorm`; off-relation differentials vanish. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (wholeTermTopology hlc U i) (wholeTermTopology hlc U j)
      ⇑((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact wholeTermTopology_continuous_cochain_d hlc U n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact wholeTermTopology_continuous_tateNorm hlc U
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact wholeTermTopology_continuous_chain_d hlc U m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (wholeTermTopology hlc U i) (wholeTermTopology hlc U j) 0

end DifferentialContinuity

section HomologyModel

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short complex of the whole-layer Tate complex at degree `i`**
(`cf:flexibility`, blueprint.tex ~7353). The degree-`i` short complex
`(tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc i`, whose homology *is* (defeq) the
whole-layer Tate group `(tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)`.
Mirrors `flexLayerSc`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
noncomputable abbrev wholeLayerSc (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) : ShortComplex (ModuleCat k) :=
  (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the whole-layer Tate group, a submodule of
the degree-`i` term. Mirrors `flexLayerCycles`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
noncomputable abbrev wholeLayerCycles (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    Submodule k ((wholeLayerSc A U i).X₂) :=
  LinearMap.ker (wholeLayerSc A U i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the whole-layer Tate group
(`cf:flexibility`, blueprint.tex ~7353): the Mathlib explicit homology model
`ker sc.g ⧸ range sc.moduleCatToCycles` (`ShortComplex.moduleCatHomologyIso`).
Mirrors `flexLayerQuot`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
noncomputable abbrev wholeLayerQuot (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) : Type u :=
  ↑(wholeLayerSc A U i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract whole-layer to the concrete model**
(`cf:flexibility`, blueprint.tex ~7353). The whole-layer Tate group
`(tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)` is (defeq) the homology
`sc.homology`, and `ShortComplex.moduleCatHomologyIso` identifies it linearly with
the concrete quotient `Zⁱ/Bⁱ`. Mirrors `flexLayerHomologyEquiv`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
@[implicit_reducible]
noncomputable def wholeLayerHomologyEquiv (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    (tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants A U.toSubgroup) ≃+ wholeLayerQuot A U i :=
  (ShortComplex.moduleCatHomologyIso (wholeLayerSc A U i)).toLinearEquiv.toAddEquiv

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term
(`cf:flexibility`, blueprint.tex ~7353). `Zⁱ = ker (sc.g)` is the preimage of
`{0}` under the continuous additive map `sc.g` (`wholeTermTopology_continuous_d`)
into the Hausdorff term `X₃` (`wholeTermTopology_t2Space`), hence closed. Mirrors
`flexTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_isClosed_cycles :
    @IsClosed _ (wholeTermTopology hlc U i)
      (wholeLayerCycles A U i : Set ((wholeLayerSc A U i).X₂)) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc A U i).X₂) := wholeTermTopology hlc U i
  let tX₃ : TopologicalSpace ((wholeLayerSc A U i).X₃) :=
    wholeTermTopology hlc U ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := wholeTermTopology_t2Space hlc U _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(wholeLayerSc A U i).g.hom :=
    wholeTermTopology_continuous_d hlc U i ((ComplexShape.up ℤ).next i)
  have hset : (wholeLayerCycles A U i : Set ((wholeLayerSc A U i).X₂)) =
      ⇑(wholeLayerSc A U i).g.hom ⁻¹' {0} := by
    ext x
    simp only [wholeLayerCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (wholeLayerSc A U i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = wholeLayerCycles`, induced from
`wholeTermTopology` on the degree-`i` term. Mirrors `flexCyclesTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
@[reducible] noncomputable def wholeCyclesTopology :
    TopologicalSpace ↥(wholeLayerCycles A U i) :=
  TopologicalSpace.induced Subtype.val (wholeTermTopology hlc U i)

/-- **`Zⁱ` is compact** for `wholeCyclesTopology`: a closed subset
(`wholeTermTopology_isClosed_cycles`) of the compact term `X₂`
(`wholeTermTopology_compactSpace`). Mirrors `flexTermTopology_cycles_compactSpace`
but with no closedness premise. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_cycles_compactSpace :
    @CompactSpace _ (wholeCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc A U i).X₂) := wholeTermTopology hlc U i
  have : @CompactSpace _ tX₂ := wholeTermTopology_compactSpace hlc U i
  have hcl' : @IsClosed _ tX₂ (wholeLayerCycles A U i : Set _) :=
    wholeTermTopology_isClosed_cycles hlc U i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `wholeCyclesTopology`: a subspace of the Hausdorff
term `X₂` (`wholeTermTopology_t2Space`). Mirrors `flexTermTopology_cycles_t2Space`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_cycles_t2Space :
    @T2Space _ (wholeCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((wholeLayerSc A U i).X₂) := wholeTermTopology hlc U i
  have : @T2Space _ tX₂ := wholeTermTopology_t2Space hlc U i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `wholeCyclesTopology`: a submodule
of the topological additive group term `X₂` (`wholeTermTopology_isTopologicalAddGroup`,
`Submodule.isTopologicalAddGroup`). Mirrors
`flexTermTopology_cycles_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_cycles_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (wholeCyclesTopology hlc U i) _ := by
  let tX₂ : TopologicalSpace ((wholeLayerSc A U i).X₂) := wholeTermTopology hlc U i
  have : @IsTopologicalAddGroup _ tX₂ _ := wholeTermTopology_isTopologicalAddGroup hlc U i
  exact Submodule.isTopologicalAddGroup (wholeLayerCycles A U i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**
(`cf:flexibility`, blueprint.tex ~7353). The `Bⁱ`-generator
`sc.moduleCatToCycles` from the degree-`(i-1)` term `X₁` into the cocycles `Zⁱ`
is continuous; the composite with `Subtype.val` is (defeq) `sc.f.hom`, continuous
by `wholeTermTopology_continuous_d`. Mirrors
`flexTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (wholeTermTopology hlc U ((ComplexShape.up ℤ).prev i))
      (wholeCyclesTopology hlc U i)
      ⇑(wholeLayerSc A U i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((wholeLayerSc A U i).X₁) :=
    wholeTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((wholeLayerSc A U i).X₂) := wholeTermTopology hlc U i
  refine continuous_induced_rng.mpr ?_
  exact wholeTermTopology_continuous_d hlc U ((ComplexShape.up ℤ).prev i) i

-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = wholeLayerCycles`. The explicit `(LinearMap.ker _).module` argument keeps the
module instance on the `ker`-carrier consistent with the `Submodule`-`.module` instance
used by `moduleCatToCycles`, matching `wholeLayerQuot`'s `moduleCatLeftHomologyData`
quotient. Mirrors `flexLayerBoundaries`. -/
noncomputable abbrev wholeLayerBoundaries (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (wholeLayerSc A U i).g.hom).module (RingHom.id k) _
    (wholeLayerSc A U i).moduleCatToCycles

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**
(`cf:flexibility`, blueprint.tex ~7353). `Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ`
is the continuous image (`wholeTermTopology_continuous_moduleCatToCycles`) of the
compact degree-`(i-1)` term `X₁` (`wholeTermTopology_compactSpace`), hence compact
(`isCompact_range`); a compact subset of the Hausdorff cocycles
(`wholeTermTopology_cycles_t2Space`) is closed. Mirrors
`flexTermTopology_isClosed_boundaries` but with no closedness premise. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeTermTopology_isClosed_boundaries :
    @IsClosed _ (wholeCyclesTopology hlc U i)
      (SetLike.coe (wholeLayerBoundaries A U i)) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles A U i) := wholeCyclesTopology hlc U i
  let tX₁ : TopologicalSpace ((wholeLayerSc A U i).X₁) :=
    wholeTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    wholeTermTopology_compactSpace hlc U ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := wholeTermTopology_cycles_t2Space hlc U i
  have hcont := wholeTermTopology_continuous_moduleCatToCycles hlc U i
  have hset : SetLike.coe (wholeLayerBoundaries A U i)
      = Set.range ⇑(wholeLayerSc A U i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (wholeLayerSc A U i).g.hom).module (RingHom.id k) _
      (wholeLayerSc A U i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
/-- **Quotient topology on the concrete whole-layer `Zⁱ/Bⁱ`**
(`cf:flexibility`, blueprint.tex ~7353). `wholeLayerQuot A U i` is defeq to the
`Submodule` quotient `↥(wholeLayerCycles A U i) ⧸ Bⁱ`; we give it the quotient
topology of `wholeCyclesTopology` via `QuotientModule.Quotient.topologicalSpace`.
Mirrors `flexQuotTopology`. -/
@[reducible] noncomputable def wholeQuotTopology :
    TopologicalSpace (wholeLayerQuot A U i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(wholeLayerCycles A U i) _ _
    (LinearMap.ker (wholeLayerSc A U i).g.hom).module
    (wholeCyclesTopology hlc U i) (wholeLayerBoundaries A U i)

/-- **The whole-layer `Zⁱ/Bⁱ` is compact** for `wholeQuotTopology`
(`cf:flexibility`): the quotient of the compact cocycles `Zⁱ`
(`wholeTermTopology_cycles_compactSpace`) by `Bⁱ`. Mirrors
`flexQuotTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeQuotTopology_compactSpace :
    @CompactSpace _ (wholeQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles A U i) := wholeCyclesTopology hlc U i
  have : @CompactSpace _ tCyc := wholeTermTopology_cycles_compactSpace hlc U i
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The whole-layer `Zⁱ/Bⁱ` is a topological additive group** for
`wholeQuotTopology` (`cf:flexibility`): the quotient of the topological additive
group `Zⁱ` (`wholeTermTopology_cycles_isTopologicalAddGroup`) by the submodule
`Bⁱ` (`Submodule.isTopologicalAddGroup_quotient`). Mirrors
`flexQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeQuotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (wholeLayerQuot A U i) (wholeQuotTopology hlc U i) _ := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles A U i) := wholeCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    wholeTermTopology_cycles_isTopologicalAddGroup hlc U i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(wholeLayerCycles A U i) _ _
      (LinearMap.ker (wholeLayerSc A U i).g.hom).module tCyc
      (wholeLayerBoundaries A U i) _

/-- **The whole-layer `Zⁱ/Bⁱ` is Hausdorff** for `wholeQuotTopology`
(`cf:flexibility`): the quotient of the Hausdorff topological additive group `Zⁱ`
by the **closed** submodule `Bⁱ` (`wholeTermTopology_isClosed_boundaries`) is
`T3Space` by `Submodule.t3_quotient_of_isClosed`, hence `T2Space`. Mirrors
`flexQuotTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeQuotTopology_t2Space :
    @T2Space (wholeLayerQuot A U i) (wholeQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(wholeLayerCycles A U i) := wholeCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    wholeTermTopology_cycles_isTopologicalAddGroup hlc U i
  have hcl' : IsClosed (SetLike.coe (wholeLayerBoundaries A U i)) :=
    wholeTermTopology_isClosed_boundaries hlc U i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(wholeLayerCycles A U i) _ _
      (LinearMap.ker (wholeLayerSc A U i).g.hom).module tCyc
      (wholeLayerBoundaries A U i) _ hcl'
  exact @T25Space.t2Space (wholeLayerQuot A U i) (wholeQuotTopology hlc U i)
    (@T3Space.t25Space (wholeLayerQuot A U i) (wholeQuotTopology hlc U i) h3)

/-- **Topology on the abstract whole-layer Tate group**
`Θⁱ(G/U, A^U) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)`
(`cf:flexibility`, blueprint.tex ~7353). Transported from the concrete
compact-Hausdorff topological-group model `Zⁱ/Bⁱ` (`wholeQuotTopology`) across the
additive equivalence `wholeLayerHomologyEquiv`, as the induced topology. With this
topology `wholeLayerHomologyEquiv` is inducing by `rfl`. Mirrors
`flexLayerTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
@[reducible] noncomputable def wholeLayerTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
  TopologicalSpace.induced ⇑(wholeLayerHomologyEquiv A U i) (wholeQuotTopology hlc U i)

/-- **The abstract whole-layer Tate group is compact** for `wholeLayerTopology`
(`cf:flexibility`). Transported across the homeomorphism
`wholeLayerHomologyEquiv : layer ≃ₜ Zⁱ/Bⁱ` (inducing by `rfl`) from the compact
concrete model (`wholeQuotTopology_compactSpace`). Mirrors
`flexLayerTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeLayerTopology_compactSpace :
    @CompactSpace _ (wholeLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (wholeLayerQuot A U i) := wholeQuotTopology hlc U i
  have : @CompactSpace _ tQ := wholeQuotTopology_compactSpace hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (wholeLayerHomologyEquiv A U i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract whole-layer Tate group is Hausdorff** for `wholeLayerTopology`
(`cf:flexibility`). Transported across `wholeLayerHomologyEquiv` (inducing by
`rfl`) from the Hausdorff concrete model (`wholeQuotTopology_t2Space`). Mirrors
`flexLayerTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeLayerTopology_t2Space :
    @T2Space _ (wholeLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (wholeLayerQuot A U i) := wholeQuotTopology hlc U i
  have : @T2Space _ tQ := wholeQuotTopology_t2Space hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (wholeLayerHomologyEquiv A U i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract whole-layer Tate group is a topological additive group** for
`wholeLayerTopology` (`cf:flexibility`). Transported across
`wholeLayerHomologyEquiv` (inducing by `rfl`) from the topological additive group
concrete model (`wholeQuotTopology_isTopologicalAddGroup`). Mirrors
`flexLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers, i ≤ -2)
theorem wholeLayerTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (wholeLayerTopology hlc U i) _ := by
  let tQ : TopologicalSpace (wholeLayerQuot A U i) := wholeQuotTopology hlc U i
  have : @IsTopologicalAddGroup _ tQ _ := wholeQuotTopology_isTopologicalAddGroup hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  exact Topology.IsInducing.isTopologicalAddGroup (wholeLayerHomologyEquiv A U i) ⟨rfl⟩

end HomologyModel

section HomologyMapConcrete

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes. Transporting a cocycle class
`mk z ∈ Zⁱ/Bⁱ` back to `S.homology` via `moduleCatHomologyIso.inv`, applying
`homologyMap γ`, and re-identifying with the concrete `S'` model via
`moduleCatHomologyIso.hom` yields the class of the corestricted term map
`γ.τ₂` on cocycles. This is the element-level `Submodule.mapQ` factorization of
the transported homology map, proved from the moduleCat cycles/homology iso
naturality lemmas (`π_moduleCatCyclesIso_hom`, `moduleCatCyclesIso_inv_π`,
`homologyπ_naturality`, `cyclesMap_i`). -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  -- (A) Cycle-level identity: `cyclesMap γ` sends the concrete cocycle `z` to
  -- `⟨γ.τ₂ z, hz⟩`, checked after applying the mono `iCycles`.
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  -- (B) `moduleCatHomologyIso.inv (mk z) = homologyπ (cyclesIso.inv z)`.
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  -- (C) Naturality of `homologyπ` along `homologyMap γ`.
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  -- (D) `homologyπ' (cyclesIso'.inv w) = moduleCatHomologyIso'.inv (mk w)`.
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

end HomologyMapConcrete

section GenericHomologyMapContinuity

/-!
## Reusable continuity engine

The following generalizes the transport machinery of `flexLayer_continuous_inclusion`
to an arbitrary morphism `γ : S ⟶ S'` of module short complexes carrying
compact-Hausdorff-style term topologies on `S.X₂` / `S'.X₂`. It packages the exact
reduction used in that proof:

* build the concrete `Zⁱ = ker g` subspace topology (`scCyclesTopology`), the
  `Zⁱ/Bⁱ` quotient topology (`scQuotTopology`, with `Bⁱ = range moduleCatToCycles`
  matching the `moduleCatLeftHomologyData.H` model), and the transported abstract
  layer topology on `S.homology` (`scLayerTopology`), induced across the
  homology-model add-equivalence `moduleCatHomologyIso`;
* from continuity of the *term* map `γ.τ₂` conclude continuity of the induced
  `ShortComplex.homologyMap γ` for the transported layer topologies
  (`scLayer_continuous_homologyMap`).

Cocycle preservation (`ker g ↦ ker g'`) is automatic from `γ.comm₂₃`, and the
concrete `Submodule.mapQ` factorization is supplied by
`moduleCatHomologyIso_hom_homologyMap_mkQ`. `flexLayer_continuous_inclusion`
is exactly this engine specialized to `γ = tateComplex.map (F.inclusion U)` and
the `flexTermTopology` / `wholeTermTopology` term topologies.
-/

-- `k` is the section's `CommRing`; the engine is stated for `ShortComplex (ModuleCat k)`.

/-- The cocycles `Zⁱ = ker g` of a module short complex, as a submodule of the
degree-`i` term. -/
noncomputable abbrev scCycles (S : ShortComplex (ModuleCat k)) : Submodule k S.X₂ :=
  LinearMap.ker S.g.hom

/-- Subspace (`Subtype.val`-induced) topology on `Zⁱ = ker g` from a term
topology on `S.X₂`. Mirrors `wholeCyclesTopology`. -/
@[reducible] noncomputable def scCyclesTopology (S : ShortComplex (ModuleCat k))
    (tX₂ : TopologicalSpace S.X₂) : TopologicalSpace ↥(scCycles S) :=
  TopologicalSpace.induced Subtype.val tX₂

/-- The coboundaries `Bⁱ = range moduleCatToCycles` as a submodule of the cocycles
`Zⁱ = ker g`, matching the `moduleCatLeftHomologyData.H = Zⁱ/Bⁱ` model. Mirrors
`wholeLayerBoundaries`. -/
noncomputable abbrev scBoundaries (S : ShortComplex (ModuleCat k)) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker S.g.hom).module (RingHom.id k) _ S.moduleCatToCycles

/-- Quotient topology on the concrete `Zⁱ/Bⁱ` model `S.moduleCatLeftHomologyData.H`
(defeq `ker g ⧸ range moduleCatToCycles`), from a term topology on `S.X₂`. Mirrors
`wholeQuotTopology`. -/
@[reducible] noncomputable def scQuotTopology (S : ShortComplex (ModuleCat k))
    (tX₂ : TopologicalSpace S.X₂) : TopologicalSpace ↑S.moduleCatLeftHomologyData.H :=
  @QuotientModule.Quotient.topologicalSpace k ↥(scCycles S) _ _
    (LinearMap.ker S.g.hom).module (scCyclesTopology S tX₂) (scBoundaries S)

/-- The homology-model add-equivalence `S.homology ≃+ Zⁱ/Bⁱ` from
`ShortComplex.moduleCatHomologyIso`. Mirrors `wholeLayerHomologyEquiv`. -/
@[implicit_reducible]
noncomputable def scHomologyEquiv (S : ShortComplex (ModuleCat k)) [S.HasHomology] :
    S.homology ≃+ ↑S.moduleCatLeftHomologyData.H :=
  S.moduleCatHomologyIso.toLinearEquiv.toAddEquiv

/-- Abstract layer topology on `S.homology`, transported from the concrete
`Zⁱ/Bⁱ` quotient topology across `scHomologyEquiv` (inducing by `rfl`). Mirrors
`wholeLayerTopology`. -/
@[reducible] noncomputable def scLayerTopology (S : ShortComplex (ModuleCat k))
    [S.HasHomology] (tX₂ : TopologicalSpace S.X₂) : TopologicalSpace S.homology :=
  TopologicalSpace.induced ⇑(scHomologyEquiv S) (scQuotTopology S tX₂)

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Reusable continuity engine** (blueprint.tex cf:flexibility, 7268–7302).
Given a morphism `γ : S ⟶ S'` of module short complexes and term topologies on
`S.X₂` / `S'.X₂` for which the degree-`X₂` term map `γ.τ₂` is continuous, the
induced homology map `ShortComplex.homologyMap γ` is continuous for the
transported abstract layer topologies `scLayerTopology`.

This is the degree-uniform extraction of `flexLayer_continuous_inclusion`'s
transport machinery: cocycle preservation is automatic from `γ.comm₂₃`, the
cocycles map is continuous by `continuous_induced_rng`, the descended quotient
map is continuous by the quotient universal property + `continuous_mkQ`, its
formula on classes is `moduleCatHomologyIso_hom_homologyMap_mkQ`, and both
homology-model equivalences are homeomorphisms (inducing by `rfl`). -/
-- blueprint.tex cf:flexibility (reusable continuity engine, 7268–7302)
-- Long proof (≈67 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: six topology `let`s, then one `have` per step — cocycle
--   preservation, cocycle-map continuity, the class formula, quotient descent, and transport
--   through the two homology-model equivalences.
-- * General lemma to extract, or a construction to fix?  This *is* the extracted engine (the class
--   formula is `moduleCatHomologyIso_hom_homologyMap_mkQ`).  The construction point: the layer
--   topologies `flexLayerTopology`/`wholeLayerTopology` are not defined as `scLayerTopology`, so
--   `flexLayer_continuous_inclusion` and `wholeLayerTopology_continuous_of_lift` repeat this glue.
-- * Strategy suboptimal or circular?  Neither.
theorem scLayer_continuous_homologyMap
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    {tX₂ : TopologicalSpace S.X₂} {tX₂' : TopologicalSpace S'.X₂}
    (γ : S ⟶ S') (hγ : @Continuous _ _ tX₂ tX₂' ⇑γ.τ₂.hom) :
    @Continuous _ _ (scLayerTopology S tX₂) (scLayerTopology S' tX₂')
      ⇑(ShortComplex.homologyMap γ).hom := by
  let tQf : TopologicalSpace ↑S.moduleCatLeftHomologyData.H := scQuotTopology S tX₂
  let tQw : TopologicalSpace ↑S'.moduleCatLeftHomologyData.H := scQuotTopology S' tX₂'
  let tLf : TopologicalSpace S.homology := scLayerTopology S tX₂
  let tLw : TopologicalSpace S'.homology := scLayerTopology S' tX₂'
  let tCf : TopologicalSpace ↥(scCycles S) := scCyclesTopology S tX₂
  let tCw : TopologicalSpace ↥(scCycles S') := scCyclesTopology S' tX₂'
  -- Cocycle preservation `ker g ↦ ker g'`, automatic from `γ.comm₂₃`.
  have hmaps : ∀ z ∈ scCycles S, γ.τ₂.hom z ∈ scCycles S' := by
    intro z hz
    simp only [scCycles, LinearMap.mem_ker] at hz ⊢
    have hc := congrArg (fun f : S.X₂ ⟶ S'.X₃ => f.hom z) γ.comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [hc, hz, map_zero]
  -- The concrete cocycles map `ψ_Z : Zⁱ → Zⁱ'`, corestriction of `γ.τ₂`.
  set ψ_Z : ↥(scCycles S) → ↥(scCycles S') :=
    fun z => ⟨γ.τ₂.hom z.val, hmaps z.val z.property⟩ with hψZ
  have hψc : @Continuous _ _ tCf tCw ψ_Z := by
    refine continuous_induced_rng.mpr ?_
    have hsub : @Continuous _ _ tCf tX₂ (fun z : ↥(scCycles S) => z.val) :=
      continuous_induced_dom
    exact hγ.comp hsub
  -- Formula for the transported homology map on classes.
  have hid : ∀ z : ↥(scCycles S),
      scHomologyEquiv S'
          ((ShortComplex.homologyMap γ).hom ((scHomologyEquiv S).symm (Submodule.Quotient.mk z)))
        = Submodule.Quotient.mk (ψ_Z z) := by
    intro z
    exact moduleCatHomologyIso_hom_homologyMap_mkQ γ z (hmaps z.val z.property)
  -- Continuity of the concrete transported quotient map, via the quotient
  -- universal property + `continuous_mkQ`.
  have hmkw : @Continuous _ _ tCw tQw ⇑(scBoundaries S').mkQ :=
    (scBoundaries S').continuous_mkQ
  have key : @Continuous _ _ tCf tQw (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmkw.comp hψc
  have hφc : @Continuous _ _ tQf tQw
      (fun q => scHomologyEquiv S'
        ((ShortComplex.homologyMap γ).hom ((scHomologyEquiv S).symm q))) := by
    refine ((scBoundaries S).isQuotientMap_mkQ).continuous_iff.mpr (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (hid z).symm
  -- Both homology-model add-equivalences are homeomorphisms (inducing by `rfl`).
  have hef : @Continuous _ _ tLf tQf ⇑(scHomologyEquiv S) :=
    (Equiv.toHomeomorphOfIsInducing (scHomologyEquiv S).toEquiv ⟨rfl⟩).continuous
  have hew : @Continuous _ _ tQw tLw ⇑(scHomologyEquiv S').symm :=
    (Equiv.toHomeomorphOfIsInducing (scHomologyEquiv S').toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tLf tLw
      (fun x => (scHomologyEquiv S').symm
        ((fun q => scHomologyEquiv S'
          ((ShortComplex.homologyMap γ).hom ((scHomologyEquiv S).symm q)))
          (scHomologyEquiv S x))) :=
    (hew.comp hφc).comp hef
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

/-!
### Generic separation facts for the source-homology layer

The following package, for a module short complex `S` with a term topology `tX₂`
on `S.X₂` (compact-Hausdorff-topological-add-group, as produced by
`wholeTermTopology`), the two separation facts consumed by the section-free
`tateδ` continuity descent (`class-formations-…-3`): the coboundaries
`Bⁱ = range moduleCatToCycles` are **closed** in the cocycles `Zⁱ = ker g`, and
the abstract layer `S.homology` is **Hausdorff** for `scLayerTopology`. They are
the degree-uniform extraction of `wholeTermTopology_isClosed_boundaries` /
`wholeQuotTopology_t2Space` / `wholeLayerTopology_t2Space`, keyed to the reusable
`scCycles` / `scBoundaries` / `scQuotTopology` / `scLayerTopology` engine, so they
apply verbatim to the SES source homology `(S.map (tateComplexFunctor k G)).X₃.sc i`
under the compact `wholeTermTopology`.
-/

/-- **Continuity of the coboundary corestriction `moduleCatToCycles`** into the
cocycles `Zⁱ = ker g` for the generic engine. `S.moduleCatToCycles` is the
corestriction `S.f.hom.codRestrict`, so its composite with `Subtype.val` is
(defeq) `S.f.hom`; continuity for the subspace `scCyclesTopology` follows from
`continuous_induced_rng`. Mirrors `wholeTermTopology_continuous_moduleCatToCycles`. -/
theorem scCyclesTopology_continuous_moduleCatToCycles
    (S : ShortComplex (ModuleCat k)) (tX₁ : TopologicalSpace S.X₁)
    (tX₂ : TopologicalSpace S.X₂)
    (hf : @Continuous _ _ tX₁ tX₂ ⇑S.f.hom) :
    @Continuous _ _ tX₁ (scCyclesTopology S tX₂) ⇑S.moduleCatToCycles := by
  let tCyc : TopologicalSpace ↥(scCycles S) := scCyclesTopology S tX₂
  refine continuous_induced_rng.mpr ?_
  exact hf

/-- **The coboundaries `Bⁱ` are closed in the cocycles `Zⁱ`** for the generic
engine. `Bⁱ = range S.moduleCatToCycles` is the continuous image
(`scCyclesTopology_continuous_moduleCatToCycles`) of the compact previous term
`S.X₁` (`tX₁` compact), hence compact (`isCompact_range`); a compact subset of the
Hausdorff cocycles (subspace of the Hausdorff `tX₂`) is closed. Mirrors
`wholeTermTopology_isClosed_boundaries`. -/
theorem scCyclesTopology_isClosed_boundaries
    (S : ShortComplex (ModuleCat k)) {tX₁ : TopologicalSpace S.X₁}
    {tX₂ : TopologicalSpace S.X₂} [hcp : @CompactSpace _ tX₁] [hT2 : @T2Space _ tX₂]
    (hf : @Continuous _ _ tX₁ tX₂ ⇑S.f.hom) :
    @IsClosed _ (scCyclesTopology S tX₂) (SetLike.coe (scBoundaries S)) := by
  let tCyc : TopologicalSpace ↥(scCycles S) := scCyclesTopology S tX₂
  have : @T2Space _ tCyc := by
    let := tX₂; exact inferInstance
  have hcont := scCyclesTopology_continuous_moduleCatToCycles S tX₁ tX₂ hf
  have hset : SetLike.coe (scBoundaries S) = Set.range ⇑S.moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker S.g.hom).module (RingHom.id k) _ S.moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcp _ hcont).isClosed

/-- **The cocycles `Zⁱ` are a topological additive group** for the generic engine:
a submodule (`scCycles S = ker g`) of the topological additive group term `S.X₂`
(`Submodule.isTopologicalAddGroup`). -/
theorem scCyclesTopology_isTopologicalAddGroup
    (S : ShortComplex (ModuleCat k)) (tX₂ : TopologicalSpace S.X₂)
    [@IsTopologicalAddGroup _ tX₂ _] :
    @IsTopologicalAddGroup _ (scCyclesTopology S tX₂) _ := by
  let := tX₂
  exact Submodule.isTopologicalAddGroup (scCycles S)

/-- **The concrete `Zⁱ/Bⁱ` model is Hausdorff** for `scQuotTopology` in the
generic engine: the quotient of the Hausdorff topological additive group `Zⁱ` by
the **closed** submodule `Bⁱ` (`scCyclesTopology_isClosed_boundaries`) is `T3Space`
by `Submodule.t3_quotient_of_isClosed`, hence `T2Space`. Mirrors
`wholeQuotTopology_t2Space`. -/
theorem scQuotTopology_t2Space
    (S : ShortComplex (ModuleCat k)) {tX₁ : TopologicalSpace S.X₁}
    {tX₂ : TopologicalSpace S.X₂} [@CompactSpace _ tX₁] [@T2Space _ tX₂]
    [@IsTopologicalAddGroup _ tX₂ _]
    (hf : @Continuous _ _ tX₁ tX₂ ⇑S.f.hom) :
    @T2Space _ (scQuotTopology S tX₂) := by
  let tCyc : TopologicalSpace ↥(scCycles S) := scCyclesTopology S tX₂
  have : @IsTopologicalAddGroup _ tCyc _ :=
    scCyclesTopology_isTopologicalAddGroup S tX₂
  have hcl' : IsClosed (SetLike.coe (scBoundaries S)) :=
    scCyclesTopology_isClosed_boundaries S hf
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(scCycles S) _ _
      (LinearMap.ker S.g.hom).module tCyc (scBoundaries S) _ hcl'
  exact @T25Space.t2Space _ (scQuotTopology S tX₂)
    (@T3Space.t25Space _ (scQuotTopology S tX₂) h3)

/-- **The abstract layer `S.homology` is Hausdorff** for `scLayerTopology` in the
generic engine. Transported across the homology-model equivalence
`scHomologyEquiv S : S.homology ≃+ Zⁱ/Bⁱ` (inducing by `rfl`) from the Hausdorff
concrete model (`scQuotTopology_t2Space`). Mirrors `wholeLayerTopology_t2Space`.

This is the exact source-homology separation fact consumed by the section-free
`tateδ` continuity descent: it makes a compact→Hausdorff continuous surjection
onto `S.homology` a quotient map. -/
theorem scLayerTopology_t2Space
    (S : ShortComplex (ModuleCat k)) [S.HasHomology] {tX₁ : TopologicalSpace S.X₁}
    {tX₂ : TopologicalSpace S.X₂} [@CompactSpace _ tX₁] [@T2Space _ tX₂]
    [@IsTopologicalAddGroup _ tX₂ _]
    (hf : @Continuous _ _ tX₁ tX₂ ⇑S.f.hom) :
    @T2Space _ (scLayerTopology S tX₂) := by
  let tQ : TopologicalSpace ↑S.moduleCatLeftHomologyData.H := scQuotTopology S tX₂
  have : @T2Space _ tQ := scQuotTopology_t2Space S hf
  let : TopologicalSpace S.homology := scLayerTopology S tX₂
  exact (Equiv.toHomeomorphOfIsInducing
    (scHomologyEquiv S).toEquiv ⟨rfl⟩).symm.t2Space

end GenericHomologyMapContinuity

section InclusionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) (i : ℤ)

/-- **Continuity of the coefficient inclusion** `A(U) ↪ A^U`
(`cf:flexibility`, blueprint.tex ~7353). The map `(F.inclusion U).hom`
(`= Rep.subtype`, coordinatewise `Subtype.val`) is continuous from the subspace
topology `flexCoeffTopology` — which is by definition the `Subtype.val`-induced
topology from `hlc.topology U.toOpenSubgroup = wholeCoeffTopology` — to
`wholeCoeffTopology`; this is `continuous_induced_dom`. -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
theorem flexCoeff_continuous_inclusion :
    @Continuous _ _ (flexCoeffTopology hlc F U) (wholeCoeffTopology hlc U)
      ⇑(F.inclusion U).hom :=
  continuous_induced_dom

/-- **Continuity of the degree-`Int.negSucc m` Tate term map** induced by the
coefficient inclusion `A(U) ↪ A^U` (`cf:flexibility`, blueprint.tex ~7353). In
strictly negative degree the term map of `tateComplex.map (F.inclusion U)` is
`mapRange.linearMap (F.inclusion U).hom.toLinearMap` on the `Finsupp` terms;
coordinatewise it is the (continuous) coefficient inclusion, so it is continuous
from `flexTermTopology` to `wholeTermTopology`. -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
-- Long proof (≈53 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the term map is identified with `mapRange.linearMap`
--   (`groupHomology.chainsMap_id_f_hom_eq_mapRange`), then continuity is read coordinatewise
--   through the `Finsupp ≃+ Pi` transports on both sides — the `let`s pin those topologies.
-- * General lemma to extract, or a construction to fix?  A generic "`mapRange` of a continuous
--   map is continuous for the `Finsupp ≃+ Pi`-induced topology" would shorten this and its
--   `FlexibilityLayerCompact` siblings; it is the same coordinate argument as
--   `flexTermTopology_continuous_chain_d`'s evaluation step.
-- * Strategy suboptimal or circular?  Neither.
theorem flexTermTopology_continuous_inclusion_negSucc (m : ℕ) :
    @Continuous _ _ (flexTermTopology hlc F U (Int.negSucc m))
      (wholeTermTopology hlc U (Int.negSucc m))
      ⇑((tateComplex.map (F.inclusion U)).f (Int.negSucc m)).hom := by
  classical
  let τF : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  let τW : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) := wholeCoeffTopology hlc U
  set L := (F.inclusion U).hom.toLinearMap with hL
  have hcoeff : @Continuous _ _ τF τW ⇑L := flexCoeff_continuous_inclusion hlc F U
  -- The term map is `mapRange.linearMap L`.
  have hmap : ((tateComplex.map (F.inclusion U)).f (Int.negSucc m)).hom
      = Finsupp.mapRange.linearMap L := by
    rw [hL]
    simp only [CochainComplex.ConnectData.map_f]
    exact groupHomology.chainsMap_id_f_hom_eq_mapRange m (F.inclusion U)
  rw [hmap]
  -- Set up the `Finsupp ≃+ Pi` transport equivalences on both sides.
  set eF : ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(F.residualRep U)) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → ↥(F.residualRep U)) :=
    Finsupp.addEquivFunOnFinite with hEF
  set eW : ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(Rep.quotientToInvariants A U.toSubgroup)) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → ↥(Rep.quotientToInvariants A U.toSubgroup)) :=
    Finsupp.addEquivFunOnFinite with hEW
  let tDom : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(F.residualRep U)) :=
    flexTermTopology hlc F U (Int.negSucc m)
  let tCod : TopologicalSpace ((Fin m →
      (G ⧸ U.toSubgroup)) →₀ ↥(Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeTermTopology hlc U (Int.negSucc m)
  let tDomX : TopologicalSpace ((tateComplex (F.residualRep U)).X (Int.negSucc m)) :=
    flexTermTopology hlc F U (Int.negSucc m)
  let tCodX : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (Int.negSucc m)) :=
    wholeTermTopology hlc U (Int.negSucc m)
  have hDomEq : flexTermTopology hlc F U (Int.negSucc m)
      = TopologicalSpace.induced eF (@Pi.topologicalSpace _ _ (fun _ => τF)) := rfl
  have hCodEq : wholeTermTopology hlc U (Int.negSucc m)
      = TopologicalSpace.induced eW (@Pi.topologicalSpace _ _ (fun _ => τW)) := rfl
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  -- Evaluation at `t` after transport: continuous domain-side.
  have hDomEval : @Continuous ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(F.residualRep U)) _
      (flexTermTopology hlc F U (Int.negSucc m)) τF
      (fun x => x t) := by
    have he : @Continuous ((Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(F.residualRep U)) _
        (flexTermTopology hlc F U (Int.negSucc m))
        (@Pi.topologicalSpace _ _ (fun _ => τF)) (⇑eF) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply t).comp he
  -- The `t`-coordinate of `eW ∘ mapRange` is `(F.inclusion U).hom ∘ (· t)`.
  have hcoord : (fun x : (Fin m → (G ⧸ U.toSubgroup)) →₀ ↥(F.residualRep U) =>
        (eW (Finsupp.mapRange.linearMap L x)) t)
      = fun x => L (x t) := by
    funext x
    change (Finsupp.mapRange.linearMap L x) t = _
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
  refine (hcoeff.comp hDomEval).congr (fun x => ?_)
  exact (congrFun hcoord x).symm

/-- The degree-`i` term map of `tateComplex.map (F.inclusion U)` carries the flexibility
cocycles `Zⁱ(A(U))` into the whole-layer cocycles `Zⁱ(A^U)` (chain-map commutativity).
Extracted from `flexLayer_continuous_inclusion`. -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
theorem flexLayerCycles_map_inclusion_mem : ∀ z ∈ flexLayerCycles F U i,
    ((tateComplex.map (F.inclusion U)).f i).hom z ∈ wholeLayerCycles A U i := by
  intro z hz
  simp only [flexLayerCycles, LinearMap.mem_ker] at hz
  -- `hz : (flexLayerSc F U i).g.hom z = 0`, i.e. `X.d i (next i) z = 0`.
  have hzd : ((tateComplex (F.residualRep U)).d i ((ComplexShape.up ℤ).next i)).hom z = 0 :=
    hz
  -- `goal : (wholeLayerSc A U i).g.hom (((map).f i).hom z) = 0`, i.e. `(f ≫ Y.d) z = 0`;
  -- chain-map commutativity of `tateComplex.map (F.inclusion U)` moves `d` to the source.
  change ((tateComplex.map (F.inclusion U)).f i ≫
      (tateComplex (Rep.quotientToInvariants A U.toSubgroup)).d i
        ((ComplexShape.up ℤ).next i)).hom z = 0
  rw [(tateComplex.map (F.inclusion U)).comm, ModuleCat.hom_comp, LinearMap.coe_comp]
  change ((tateComplex.map (F.inclusion U)).f ((ComplexShape.up ℤ).next i)).hom
    (((tateComplex (F.residualRep U)).d i ((ComplexShape.up ℤ).next i)).hom z) = 0
  rw [hzd, map_zero]

/-- **Continuity of the cocycle map** `Zⁱ(A(U)) → Zⁱ(A^U)` induced by the coefficient
inclusion, for `i ≤ -1`, from `flexCyclesTopology` to `wholeCyclesTopology`: both are
`Subtype.val`-induced, so this is `flexTermTopology_continuous_inclusion_negSucc`.
Extracted from `flexLayer_continuous_inclusion`. -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
theorem flexLayer_continuous_inclusion_cycles (hi2 : i ≤ -1) :
    @Continuous _ _ (flexCyclesTopology hlc F U i) (wholeCyclesTopology hlc U i)
      (fun z : ↥(flexLayerCycles F U i) =>
        (⟨((tateComplex.map (F.inclusion U)).f i).hom z.val,
          flexLayerCycles_map_inclusion_mem F U i z.val z.property⟩ :
            ↥(wholeLayerCycles A U i))) := by
  -- `i ≤ -1 < 0`, so `i = Int.negSucc m` (for `i = -1`, `m = 0`).
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = Int.negSucc m := by
    rcases i with n | m
    · have hn : (n : ℤ) ≤ -1 := hi2
      omega
    · exact ⟨m, rfl⟩
  -- The corestricted map is continuous iff its composite with `Subtype.val` is, into the
  -- degree-`i` term topology (`wholeCyclesTopology` is `Subtype.val`-induced).
  let : TopologicalSpace ↥(flexLayerCycles F U (Int.negSucc m)) :=
    flexCyclesTopology hlc F U (Int.negSucc m)
  let : TopologicalSpace ((tateComplex (F.residualRep U)).X (Int.negSucc m)) :=
    flexTermTopology hlc F U (Int.negSucc m)
  let : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A U.toSubgroup)).X
      (Int.negSucc m)) :=
    wholeTermTopology hlc U (Int.negSucc m)
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val` on the cocycles subspace is continuous (`flexCyclesTopology` is induced).
  have hsub : @Continuous ↥(flexLayerCycles F U (Int.negSucc m))
      ((flexLayerSc F U (Int.negSucc m)).X₂) (flexCyclesTopology hlc F U (Int.negSucc m))
      (flexTermTopology hlc F U (Int.negSucc m))
      (fun z => z.val) := continuous_induced_dom
  exact (flexTermTopology_continuous_inclusion_negSucc hlc F U m).comp hsub

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the layerwise inclusion** `Θⁱ(G/U, A(U)) ⟶ Θⁱ(G/U, A^U)`
(`cf:flexibility`, blueprint.tex ~7353), for `i ≤ -2`. The coefficient inclusion
`F.inclusion U : F.residualRep U ⟶ Rep.quotientToInvariants A U.toSubgroup` (`Rep.subtype`, the
coordinatewise `A(U) ↪ A^U`) induces
`(tateCohomologyFunctor i).map (F.inclusion U)`, and this map is continuous from
the source `flexLayerTopology` to the target `wholeLayerTopology`.

Stated for `i ≤ -1` (the whole strictly-negative Tate range): the reduction below
is degree-uniform in `i = Int.negSucc m` (including `m = 0`, i.e. `i = -1`), so
the original `i ≤ -2` restriction was not needed.

Proof skeleton (machine-checked reduction): both `flexLayerTopology` and
`wholeLayerTopology` are the topologies induced by the homology-model
add-equivalences `flexLayerHomologyEquiv` / `wholeLayerHomologyEquiv` (each
inducing by `rfl`, hence a homeomorphism onto its concrete `Zⁱ/Bⁱ` model). We
transport the map across both homeomorphisms, reducing the goal to continuity of
the concrete transported map `φ : flexLayerQuot → wholeLayerQuot`
(`class-formations-5-2-2-1-3-2-5-2-1`): the `Submodule.mapQ` descended from the
coordinatewise inclusion `Subtype.val` on the Tate terms. -/
-- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
-- Long proof (≈69 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  It was 115 lines at port-source; the cocycle preservation and the
--   cocycle-map continuity were extracted (`flexLayerCycles_map_inclusion_mem`,
--   `flexLayer_continuous_inclusion_cycles`).  What remains is the quotient descent and the
--   transport through `flexLayerHomologyEquiv`/`wholeLayerHomologyEquiv`.
-- * General lemma to extract, or a construction to fix?  The remaining glue is
--   `scLayer_continuous_homologyMap`'s; reusing it needs the layer topologies to be *defined* as
--   `scLayerTopology` (construction change in `FlexibilityLayerCompact`, out of this task).
-- * Strategy suboptimal or circular?  Not circular: only earlier lemmas are used.
theorem flexLayer_continuous_inclusion (hi2 : i ≤ -1) :
    @Continuous _ _ (flexLayerTopology hlc F U i) (wholeLayerTopology hlc U i)
      ⇑((tateCohomologyFunctor i).map (F.inclusion U)).hom := by
  let tQf : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  let tQw : TopologicalSpace (wholeLayerQuot A U i) := wholeQuotTopology hlc U i
  let tLf : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  let tLw : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  -- the concrete transported map on the `Zⁱ/Bⁱ` models
  have hφc : @Continuous _ _ tQf tQw
      (fun q => wholeLayerHomologyEquiv A U i
        (((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((flexLayerHomologyEquiv F U i).symm q))) := by
    -- Machine-checked reduction of `hφc` to two strictly smaller obligations:
    -- (1) continuity of the concrete cocycles map `ψ_Z : Zⁱ_flex → Zⁱ_whole`
    --     (child `class-formations-5-2-2-1-3-2-5-2-1-1`), and
    -- (2) the algebraic factorization `φ (mkQ z) = mkQ (ψ_Z z)`
    --     (child `class-formations-5-2-2-1-3-2-5-2-1-2`).
    -- The glue below (quotient universal property + `mkQ` continuity) is
    -- discharged here; only those two placeholders remain.
    -- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
    let tCf : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
    let tCw : TopologicalSpace ↥(wholeLayerCycles A U i) := wholeCyclesTopology hlc U i
    -- ψ_Z is the corestriction to cocycles of the degree-`i` term map of the
    -- chain map `tateComplex.map (F.inclusion U)` (coordinatewise `Subtype.val`).
    have hmaps := flexLayerCycles_map_inclusion_mem F U i
    set ψ_Z : ↥(flexLayerCycles F U i) → ↥(wholeLayerCycles A U i) :=
      fun z => ⟨((tateComplex.map (F.inclusion U)).f i).hom z.val, hmaps z.val z.property⟩
      with hψZ
    -- (1) continuity of `ψ_Z` (child `-1-1`)
    have hψc : @Continuous _ _ tCf tCw ψ_Z := flexLayer_continuous_inclusion_cycles hlc F U i hi2
    -- (2) algebraic factorization `φ (mkQ z) = mkQ (ψ_Z z)` (child `-1-2`)
    have hid : ∀ z : ↥(flexLayerCycles F U i),
        wholeLayerHomologyEquiv A U i
          (((tateCohomologyFunctor i).map (F.inclusion U)).hom
            ((flexLayerHomologyEquiv F U i).symm (Submodule.Quotient.mk z)))
          = Submodule.Quotient.mk (ψ_Z z) := by
      intro z
      -- `(tateCohomologyFunctor i).map φ = homologyMap (tateComplex.map φ) i`
      -- `= ShortComplex.homologyMap γ` (defeq), and both homology-model
      -- equivs are the `moduleCatHomologyIso` (`.hom` / `.inv`). Apply the
      -- concrete `Zⁱ/Bⁱ` description of `homologyMap`.
      -- blueprint.tex cf:flexibility (inclusion continuous, i ≤ -2)
      exact moduleCatHomologyIso_hom_homologyMap_mkQ
        ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
          (tateComplex.map (F.inclusion U))) z (hmaps z.val z.property)
    -- GLUE: `mkQ_whole ∘ ψ_Z` is continuous, and `φ` descends it through the
    -- quotient universal property (`isQuotientMap_mkQ.continuous_iff`).
    have hmkw : @Continuous _ _ tCw tQw
        ⇑(wholeLayerBoundaries A U i).mkQ := (wholeLayerBoundaries A U i).continuous_mkQ
    have key : @Continuous _ _ tCf tQw (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
      hmkw.comp hψc
    refine ((flexLayerBoundaries F U i).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (hid z).symm
  -- both homology-model add-equivalences are homeomorphisms (inducing by `rfl`)
  have hef : @Continuous _ _ tLf tQf ⇑(flexLayerHomologyEquiv F U i) :=
    (Equiv.toHomeomorphOfIsInducing (flexLayerHomologyEquiv F U i).toEquiv ⟨rfl⟩).continuous
  have hew : @Continuous _ _ tQw tLw ⇑(wholeLayerHomologyEquiv A U i).symm :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A U i).toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tLf tLw
      (fun x => (wholeLayerHomologyEquiv A U i).symm
        ((fun q => wholeLayerHomologyEquiv A U i
          (((tateCohomologyFunctor i).map (F.inclusion U)).hom
            ((flexLayerHomologyEquiv F U i).symm q)))
          (flexLayerHomologyEquiv F U i x))) :=
    (hew.comp hφc).comp hef
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

end InclusionContinuity

section GenericDescentPlumbing

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Reusable descent-plumbing lemma for the `wholeTermTopology`/`wholeLayerTopology`
stack** (`cf:flexibility`, whole layer, generic quotient/subspace descent).  The
exact analogue of `WholeLayerHomologyCompact.lean`'s
`wholeLayerLayer_continuous_transition_of_lift`, but for the DeflationTermCompact
topology stack (`wholeTermTopology`/`wholeCyclesTopology`/`wholeQuotTopology`/
`wholeLayerTopology`) and for a *generic* layer map `g` (not tied to
`tateProfiniteTransition`).

Given a term-level lift `φ` of `g` on the degree-`i` whole-layer Tate terms,
continuous for `wholeTermTopology`, that carries cocycles to cocycles (`hZ`) and
whose induced cocycle map descends across the quotient maps to the conjugate of
`g` by `wholeLayerHomologyEquiv` (`hdesc`), `g.hom` is continuous for
`wholeLayerTopology` on source and target.

This discharges the genuine quotient/subspace descent content (subspace
continuity of the restricted cocycle map via `Continuous.subtype_mk`, the
quotient universal property `isQuotientMap_mkQ.continuous_iff`, and `mkQ`
continuity) — it does **not** touch the internals of `g`.  The explicit
continuous lift `φ` together with its cocycle preservation (`hZ`) and descent
identity (`hdesc`) are the remaining analytic content. -/
-- blueprint.tex cf:flexibility (whole-layer generic descent plumbing)
-- Long proof (≈44 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: ten topology `let`s (terms, cycles, quotients, Tate groups on
--   both layers), then continuity of the cocycle map, of its quotient descent and of the
--   transport through the two homology-model equivalences — one step per `have`.
-- * General lemma to extract, or a construction to fix?  The lift hypothesis (`hdesc`) is already
--   the abstraction (mirrors `flexLayer_continuous_transition_of_lift`).
-- * Strategy suboptimal or circular?  Neither; continuity is read off the lift, not assumed.
theorem wholeLayerTopology_continuous_of_lift
    {A₁ A₂ : Rep k G} (hlc₁ : IsLevelCompact A₁) (hlc₂ : IsLevelCompact A₂)
    (V₁ V₂ : OpenNormalSubgroup G) [Finite (G ⧸ V₁.toSubgroup)]
    [Finite (G ⧸ V₂.toSubgroup)] (i : ℤ)
    (g : (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A₁ V₁.toSubgroup) ⟶
         (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A₂ V₂.toSubgroup))
    (φ : (wholeLayerSc A₁ V₁ i).X₂ →ₗ[k] (wholeLayerSc A₂ V₂ i).X₂)
    (hcont : @Continuous _ _ (wholeTermTopology hlc₁ V₁ i)
      (wholeTermTopology hlc₂ V₂ i) ⇑φ)
    (hZ : ∀ x ∈ wholeLayerCycles A₁ V₁ i, φ x ∈ wholeLayerCycles A₂ V₂ i)
    (hdesc : ∀ z : ↥(wholeLayerCycles A₁ V₁ i),
        wholeLayerHomologyEquiv A₂ V₂ i
            (g.hom ((wholeLayerHomologyEquiv A₁ V₁ i).symm
              (Submodule.Quotient.mk z)))
          = Submodule.Quotient.mk
              (⟨φ z.val, hZ z.val z.property⟩ : ↥(wholeLayerCycles A₂ V₂ i))) :
    @Continuous _ _ (wholeLayerTopology hlc₁ V₁ i) (wholeLayerTopology hlc₂ V₂ i)
      ⇑g.hom := by
  let tT₁ : TopologicalSpace ((wholeLayerSc A₁ V₁ i).X₂) := wholeTermTopology hlc₁ V₁ i
  let tT₂ : TopologicalSpace ((wholeLayerSc A₂ V₂ i).X₂) := wholeTermTopology hlc₂ V₂ i
  let tC₁ : TopologicalSpace ↥(wholeLayerCycles A₁ V₁ i) := wholeCyclesTopology hlc₁ V₁ i
  let tC₂ : TopologicalSpace ↥(wholeLayerCycles A₂ V₂ i) := wholeCyclesTopology hlc₂ V₂ i
  let tQ₁ : TopologicalSpace (wholeLayerQuot A₁ V₁ i) := wholeQuotTopology hlc₁ V₁ i
  let tQ₂ : TopologicalSpace (wholeLayerQuot A₂ V₂ i) := wholeQuotTopology hlc₂ V₂ i
  let tL₁ : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A₁ V₁.toSubgroup)) :=
    wholeLayerTopology hlc₁ V₁ i
  let tL₂ : TopologicalSpace ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A₂ V₂.toSubgroup)) :=
    wholeLayerTopology hlc₂ V₂ i
  -- The restricted cocycle map `ψ_Z : Zⁱ_1 → Zⁱ_2`.
  set ψ_Z : ↥(wholeLayerCycles A₁ V₁ i) → ↥(wholeLayerCycles A₂ V₂ i) :=
    fun z => ⟨φ z.val, hZ z.val z.property⟩ with hψZ
  have hval₁ : @Continuous _ _ tC₁ tT₁ (Subtype.val : ↥(wholeLayerCycles A₁ V₁ i) → _) :=
    @continuous_induced_dom _ _ (Subtype.val : ↥(wholeLayerCycles A₁ V₁ i) → _) tT₁
  have hφval : @Continuous _ _ tC₁ tT₂ (fun z : ↥(wholeLayerCycles A₁ V₁ i) => φ z.val) :=
    @Continuous.comp _ _ _ tC₁ tT₁ tT₂ _ _ hcont hval₁
  have hψc : @Continuous _ _ tC₁ tC₂ ψ_Z :=
    hφval.subtype_mk (fun z => hZ z.val z.property)
  have hmk₂ : @Continuous _ _ tC₂ tQ₂ ⇑(wholeLayerBoundaries A₂ V₂ i).mkQ :=
    (wholeLayerBoundaries A₂ V₂ i).continuous_mkQ
  have key : @Continuous _ _ tC₁ tQ₂ (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmk₂.comp hψc
  have hφq : @Continuous _ _ tQ₁ tQ₂
      (fun q => wholeLayerHomologyEquiv A₂ V₂ i
        (g.hom ((wholeLayerHomologyEquiv A₁ V₁ i).symm q))) := by
    refine ((wholeLayerBoundaries A₁ V₁ i).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (hdesc z).symm
  have he₁ : @Continuous _ _ tL₁ tQ₁ ⇑(wholeLayerHomologyEquiv A₁ V₁ i) :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A₁ V₁ i).toEquiv ⟨rfl⟩).continuous
  have he₂ : @Continuous _ _ tQ₂ tL₂ ⇑(wholeLayerHomologyEquiv A₂ V₂ i).symm :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A₂ V₂ i).toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tL₁ tL₂
      (fun x => (wholeLayerHomologyEquiv A₂ V₂ i).symm
        ((fun q => wholeLayerHomologyEquiv A₂ V₂ i
          (g.hom ((wholeLayerHomologyEquiv A₁ V₁ i).symm q)))
          (wholeLayerHomologyEquiv A₁ V₁ i x))) :=
    (he₂.comp hφq).comp he₁
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

end GenericDescentPlumbing

section ShortComplexDifferentialContinuity

/-!
## Continuity of the Tate coboundary `d` on the SES compact layer terms

For the Tate connecting-map (snake) continuity engine, we need the term-level
continuity of the Tate-complex differential `d` on the *middle* term `S.X₂` of a
short exact sequence `S : ShortComplex (Rep k G)` of level-compact reps, keyed to
the compact `wholeTermTopology` term topologies used by
`scCyclesTopology`/`scQuotTopology`. In the snake zig-zag
(`HomologicalComplex.HomologySequence.δ_eq`) the coboundary is applied to a lift
`x₂` of a cocycle representative through `S.g`, so it is exactly the differential
of `tateComplex (Rep.quotientToInvariants S.X₂ U)` that is used. This just packages the fully
general `wholeTermTopology_continuous_d` at the coefficient rep `A = S.X₂`, in the
form the assembly task consumes.
-/

/-- **Continuity of the Tate coboundary `d` on the SES middle-term compact layer**
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7250–7356). For a short exact
sequence `S : ShortComplex (Rep k G)` with level-compact middle term
`S.X₂` at a finite layer `U`, every differential `(tateComplex
    (Rep.quotientToInvariants S.X₂ U)).d i j`
is continuous for the compact `wholeTermTopology` term topologies. Specialization of
`wholeTermTopology_continuous_d` to the SES middle term. -/
-- blueprint.tex cf:tate-les-lc (i) (term-level coboundary continuity for the snake)
theorem wholeTermTopology_continuous_scX₂_d (S : ShortComplex (Rep k G))
    (hlc : IsLevelCompact S.X₂) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i j : ℤ) :
    @Continuous _ _ (wholeTermTopology hlc U i) (wholeTermTopology hlc U j)
      ⇑((tateComplex (Rep.quotientToInvariants S.X₂ U.toSubgroup)).d i j).hom :=
  wholeTermTopology_continuous_d hlc U i j

end ShortComplexDifferentialContinuity

end CFT.ClassFormations
