/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# For Mathlib: the term topologies of the Tate complex of a topological coefficient

For a finite group `Q` and a representation `M : Rep R Q` whose carrier carries a topology `τ`,
every term of `tateComplex M` is a finite power of `M`:
* in degree `(m : ℕ)` it is (definitionally) `(Fin m → Q) → M`, a genuine `Pi`;
* in degree `Int.negSucc m` it is (definitionally) `(Fin m → Q) →₀ M`, a `Finsupp` over a finite
  index type.

`tateComplex.termTopology M τ j` is the product topology in the first case, transported through
`Finsupp.addEquivFunOnFinite` in the second.  We prove that the terms inherit compactness,
the Hausdorff property and the topological-additive-group structure from `M`, and that every
differential of `tateComplex M` is continuous as soon as `M` is a topological additive group on
which every `M.ρ g` acts continuously (`tateComplex.termTopology_continuous_d`).

Candidate for `Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean` (no PR yet).
In this repository it is the common core of the four compact-coefficient term topologies
`TateCohomology.termTopology`, `ClassFieldTheory.flexTermTopology`,
`ClassFieldTheory.wholeTermTopology` and `ClassFieldTheory.normImageTermTopology`, which are
its instances.
-/

@[expose] public section

open CategoryTheory

universe u

namespace tateComplex

variable {R Q : Type u} [CommRing R] [Group Q] [Fintype Q] (M : Rep R Q)
  (τ : TopologicalSpace M)

/-- **The term topologies of `tateComplex M`** for a topology `τ` on the coefficient `M`: the
product topology on `(tateComplex M).X m = (Fin m → Q) → M` in nonnegative degree, and the
product topology transported through `Finsupp.addEquivFunOnFinite` on
`(tateComplex M).X (Int.negSucc m) = (Fin m → Q) →₀ M` in negative degree. -/
@[reducible] noncomputable def termTopology : ∀ j : ℤ, TopologicalSpace ((tateComplex M).X j)
  | (m : ℕ) => @Pi.topologicalSpace (Fin m → Q) (fun _ => M) (fun _ => τ)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite : ((Fin m → Q) →₀ M) ≃+ ((Fin m → Q) → M))
        (@Pi.topologicalSpace (Fin m → Q) (fun _ => M) (fun _ => τ))

/-- The terms of `tateComplex M` are compact when the coefficient is. -/
theorem termTopology_compactSpace (hc : @CompactSpace M τ) (j : ℤ) :
    @CompactSpace _ (termTopology M τ j) := by
  let := τ
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → Q) →₀ M) := termTopology M τ (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- The terms of `tateComplex M` are Hausdorff when the coefficient is. -/
theorem termTopology_t2Space (hT : @T2Space M τ) (j : ℤ) :
    @T2Space _ (termTopology M τ j) := by
  let := τ
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → Q) →₀ M) := termTopology M τ (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- The terms of `tateComplex M` are topological additive groups when the coefficient is. -/
theorem termTopology_isTopologicalAddGroup (hτ : @IsTopologicalAddGroup M τ _) (j : ℤ) :
    @IsTopologicalAddGroup _ (termTopology M τ j) _ := by
  let := τ
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace ((tateComplex M).X (Int.negSucc m)) :=
        termTopology M τ (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite : ((Fin m → Q) →₀ M) ≃+ ((Fin m → Q) → M)) ⟨rfl⟩

omit [Fintype Q] in
/-- Bridge: the module `(-1 : R) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`. -/
theorem neg_one_pow_smul_eq_zsmul (n : ℕ) (y : M) :
    ((-1 : R) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

variable {M τ}

/-- **Continuity of the nonnegative-degree Tate differential** (the inhomogeneous-cochain
coboundary, a finite alternating sum of reindexed evaluations and the action `M.ρ (g 0)`). -/
theorem termTopology_continuous_cochain_d (hτ : @IsTopologicalAddGroup M τ _)
    (hρ : ∀ g : Q, @Continuous M M τ τ (M.ρ g)) (n : ℕ) :
    @Continuous _ _ (termTopology M τ (n : ℤ)) (termTopology M τ ((n : ℤ) + 1))
      ⇑((tateComplex M).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let := τ
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → Q) → M) ((Fin (n + 1) → Q) → M)
      Pi.topologicalSpace Pi.topologicalSpace ⇑(inhomogeneousCochains.d M n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ((hρ (g 0)).comp (continuous_apply _))
    (continuous_finsetSum _ (fun j _ => ?_))
  have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp
    (continuous_apply (Fin.contractNth j (· * ·) g) : Continuous fun a : (Fin n → Q) → M => _)
  exact hz.congr fun a => (neg_one_pow_smul_eq_zsmul M _ _).symm

-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the negative-degree terms are `Finsupp`s whose topology is
--   transported through `Finsupp.addEquivFunOnFinite`, so continuity goes coordinatewise, through
--   the singleton decomposition of `x` (`Finsupp.univ_sum_single`), then summand by summand of
--   `d_single` (the inverse-action face and the alternating `contractNth` faces).
-- * General lemma to extract, or a construction to fix?  This *is* the extracted lemma (four
--   former copies, task port-classformations-l13-2-1); the `zsmul` bridge is extracted as
--   `neg_one_pow_smul_eq_zsmul`.
-- * Strategy suboptimal or circular?  Neither.
/-- **Continuity of the strictly-negative-degree Tate differential** (the inhomogeneous-chain
boundary, a finite alternating sum of reindexed coordinates and the inverse action). -/
theorem termTopology_continuous_chain_d (hτ : @IsTopologicalAddGroup M τ _)
    (hρ : ∀ g : Q, @Continuous M M τ τ (M.ρ g)) (m : ℕ) :
    @Continuous _ _ (termTopology M τ (-(m + 2 : ℤ))) (termTopology M τ (-(m + 1 : ℤ)))
      ⇑((tateComplex M).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let := τ
  let tDomX : TopologicalSpace ((tateComplex M).X (-(m + 2 : ℤ))) := termTopology M τ _
  let tCodX : TopologicalSpace ((tateComplex M).X (-(m + 1 : ℤ))) := termTopology M τ _
  let tDom : TopologicalSpace ((Fin (m + 1) → Q) →₀ M) := termTopology M τ (-(m + 2 : ℤ))
  have hdhom : ⇑((tateComplex M).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
      = ⇑(groupHomology.inhomogeneousChains.d M m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → Q) →₀ M) ≃+ ((Fin (m + 1) → Q) → M) := Finsupp.addEquivFunOnFinite
  set eC : ((Fin m → Q) →₀ M) ≃+ ((Fin m → Q) → M) := Finsupp.addEquivFunOnFinite
  have hCodEq : termTopology M τ (-(m + 1 : ℤ)) = TopologicalSpace.induced eC Pi.topologicalSpace :=
    rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  -- Coordinate evaluations `x ↦ x g` on the induced domain topology are continuous.
  have hDomEval : ∀ g : Fin (m + 1) → Q, Continuous (fun x : (Fin (m + 1) → Q) →₀ M => x g) :=
    fun g => (continuous_apply g).comp (continuous_induced_dom (f := ⇑eD))
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  -- Reduce `(d x) t` to a finite sum of singleton contributions.
  have hcoord : (fun x : (Fin (m + 1) → Q) →₀ M =>
        (eC ((groupHomology.inhomogeneousChains.d M m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → Q,
          ((groupHomology.inhomogeneousChains.d M m).hom (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d M m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d M m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (hρ (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      exact ((continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)).congr
        fun x => (neg_one_pow_smul_eq_zsmul M _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam Tate differential** `d (-1) 0 = Rep.tateNorm M`: the norm
`∑_{g ∈ Q} M.ρ g` is a finite sum of continuous maps. -/
theorem termTopology_continuous_tateNorm (hτ : @IsTopologicalAddGroup M τ _)
    (hρ : ∀ g : Q, @Continuous M M τ τ (M.ρ g)) :
    @Continuous _ _ (termTopology M τ (-1)) (termTopology M τ 0)
      ⇑((tateComplex M).d (-1) 0).hom := by
  let := τ
  have hnorm : Continuous ⇑(M.ρ.norm) := by
    have hval : ⇑(M.ρ.norm) = fun x => ∑ h : Q, M.ρ h x := by
      funext x
      change (∑ g : Q, M.ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ (fun h _ => hρ h)
  let tD : TopologicalSpace ((Fin 0 → Q) →₀ M) := termTopology M τ (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑(M.tateNorm.hom)
  -- Value of the Tate norm on a chain over the singleton index `Fin 0 → Q`.
  have hval : ∀ f : (Fin 0 → Q) →₀ M,
      ⇑(M.tateNorm.hom) f = fun _ : (Fin 0 → Q) => M.ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => _root_.map_zero _), Fintype.sum_unique,
      LinearMap.pi_apply]
  have hψ : Continuous
      (fun F : (Fin 0 → Q) → M => fun _ : (Fin 0 → Q) => M.ρ.norm (F default)) :=
    continuous_pi fun _ => hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  rw [Function.comp_apply, hval]
  rfl

/-- **Continuity of every Tate differential** for the term topologies, as soon as the
coefficient is a topological additive group with continuous action.  Off the successor relation
the differential vanishes; on it, it is the cochain coboundary (nonnegative degrees), the chain
boundary (degrees `≤ -2`) or the Tate norm (`d (-1) 0`). -/
theorem termTopology_continuous_d (hτ : @IsTopologicalAddGroup M τ _)
    (hρ : ∀ g : Q, @Continuous M M τ τ (M.ρ g)) (i j : ℤ) :
    @Continuous _ _ (termTopology M τ i) (termTopology M τ j) ⇑((tateComplex M).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) => exact termTopology_continuous_cochain_d hτ hρ n
    | Int.negSucc 0 => exact termTopology_continuous_tateNorm hτ hρ
    | Int.negSucc (m + 1) =>
        rw [show Int.negSucc (m + 1) = -(m + 2 : ℤ) from rfl,
          show (-(m + 2 : ℤ) + 1) = -(m + 1 : ℤ) by ring]
        exact termTopology_continuous_chain_d hτ hρ m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (termTopology M τ i) (termTopology M τ j) 0

end tateComplex
