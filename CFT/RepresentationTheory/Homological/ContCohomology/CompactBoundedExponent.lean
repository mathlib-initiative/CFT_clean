/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UrysohnsLemma

/-!
# Compact abelian groups of bounded exponent are profinite

This module proves the general-topology lemma that the blueprint proof of
`dual:topological-pairing`(a) relies on (blueprint.tex lines ~8235–8248):

> A compact Hausdorff abelian group `M` of finite exponent `n` is totally
> disconnected, hence profinite.

The deep content is that the identity component `connectedComponent (0 : M)` is
trivial (`connectedComponent_zero_eq_of_compact_boundedExponent`). The blueprint
derives it from the divisibility of connected compact abelian groups
(Hewitt–Ross, AHA I, Thm 24.25), which needs Pontryagin duality and is not in
Mathlib. We avoid duality with a direct Peter–Weyl-type argument that only uses
the spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`):

* `M` acts isometrically on `L²(M, Haar)` by translations `τ g`, and `τ g ^ n = 1`.
* For a continuous `φ`, the correlation operator `B v = (x ↦ ⟪φ(· - x), v⟫)` is compact
  (Arzelà–Ascoli), commutes with translations, and `‖τ g (B v) - B v‖ ≤ ε ‖v‖` for `g`
  near `0` (uniformly in `v`).
* An eigenvector of `B† B` for a nonzero eigenvalue is therefore moved by little by the
  translations near `0`; a finite-order isometry that moves a vector by little fixes it
  (`eq_of_pow_eq_one_of_norm_sub_le`), so the stabiliser of the eigenvector is an open,
  hence clopen, subgroup and contains the identity component.
* By the spectral theorem, `B` is then invariant under translation by the identity
  component (`compact_comp_translate_eq_of_mem_connectedComponent`), which a bump function
  `φ` with `φ · φ(x₀ + ·) = 0` contradicts for any `x₀ ≠ 0`.

Everything downstream — the passage to `TotallyDisconnectedSpace` and to a
`ProfiniteGrp` — follows from that one lemma.

-- blueprint.tex dual:topological-pairing (a)
-/

@[expose] public section

namespace ContinuousCohomology.CompactBoundedExponent

open Topology

section Spectral

open ContinuousLinearMap

variable {M : Type*} [AddCommGroup M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A norm-preserving linear operator of finite order that moves a vector `A v - v` by at most
`δ` times its length, with `n * δ < 1`, fixes `v`. -/
theorem eq_of_pow_eq_one_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (hA : ∀ w, ‖A w‖ = ‖w‖) {n : ℕ} (hn : 0 < n) (hAn : ∀ w, (A ^ n) w = w)
    {δ : ℝ} (hδ : n * δ < 1) (v : E) (hsmall : ‖A (A v - v) - (A v - v)‖ ≤ δ * ‖A v - v‖) :
    A v = v := by
  have hpow : ∀ k w, ‖(A ^ k) w‖ = ‖w‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro w; rw [pow_succ', mul_apply_eq_comp, hA, ih]
  have hk : ∀ (k : ℕ) (w : E), ‖(A ^ k) w - w‖ ≤ k * ‖A w - w‖ := by
    intro k w; induction k with
    | zero => simp
    | succ k ih =>
      have : (A ^ (k + 1)) w - w = (A ^ k) (A w - w) + ((A ^ k) w - w) := by
        rw [pow_succ, mul_apply_eq_comp, map_sub]; abel
      rw [this]
      calc _ ≤ ‖(A ^ k) (A w - w)‖ + ‖(A ^ k) w - w‖ := norm_add_le _ _
        _ ≤ ‖A w - w‖ + k * ‖A w - w‖ := by rw [hpow]; gcongr
        _ = _ := by push_cast; ring
  have hsum : ∑ k ∈ Finset.range n, (A ^ k) (A v - v) = 0 := by
    have h := Finset.sum_range_sub (fun k => (A ^ k) v) n
    simp only [pow_zero, one_apply_eq_self, hAn, sub_self] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sub, pow_succ, mul_apply_eq_comp]
  rw [← sub_eq_zero, ← norm_eq_zero]
  generalize A v - v = w at hsum hsmall ⊢
  have hn' : (n : ℝ) * ‖w‖ ≤ n * (n * δ) * ‖w‖ := by
    calc (n : ℝ) * ‖w‖ = ‖∑ k ∈ Finset.range n, (w - (A ^ k) w)‖ := by
          rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range,
            ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      _ ≤ ∑ k ∈ Finset.range n, ‖(A ^ k) w - w‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
          rw [norm_sub_rev]
      _ ≤ ∑ _k ∈ Finset.range n, n * (δ * ‖w‖) := by
          refine Finset.sum_le_sum fun k hk' => (hk k w).trans ?_
          have : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk').le
          exact mul_le_mul this hsmall (norm_nonneg _) (Nat.cast_nonneg _)
      _ = n * (n * δ) * ‖w‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hw : ‖w‖ = 0 := by
    by_contra hne
    have hpos : 0 < (n : ℝ) * ‖w‖ :=
      mul_pos (by exact_mod_cast hn) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    nlinarith
  exact hw

/-- An operator commuting with an isometric group action has an adjoint commuting with it. -/
theorem translate_adjoint_comm (T : M → E →ₗᵢ[ℝ] E) (hT0 : ∀ v, T 0 v = v)
    (hTadd : ∀ a b v, T a (T b v) = T (a + b) v)
    (B : E →L[ℝ] E) (hTB : ∀ g v, T g (B v) = B (T g v)) (g : M) (w : E) :
    T g ((adjoint B) w) = (adjoint B) (T g w) := by
  have hTneg : ∀ v, T g (T (-g) v) = v := fun v => by rw [hTadd, add_neg_cancel, hT0]
  refine ext_inner_left ℝ fun u => ?_
  calc inner ℝ u (T g ((adjoint B) w))
      = inner ℝ (T g (T (-g) u)) (T g ((adjoint B) w)) := by rw [hTneg]
    _ = inner ℝ (T (-g) u) ((adjoint B) w) := (T g).inner_map_map _ _
    _ = inner ℝ (B (T (-g) u)) w := adjoint_inner_right _ _ _
    _ = inner ℝ (T g (T (-g) (B u))) (T g w) := by rw [← hTB, (T g).inner_map_map]
    _ = inner ℝ u ((adjoint B) (T g w)) := by rw [hTneg, adjoint_inner_right]

omit [CompleteSpace E] in
/-- Powers of the action operator `T g` are the action of the multiples of `g`. -/
theorem translate_pow_apply (T : M → E →ₗᵢ[ℝ] E) (hT0 : ∀ v, T 0 v = v)
    (hTadd : ∀ a b v, T a (T b v) = T (a + b) v) (g : M) (k : ℕ) (w : E) :
    ((T g).toLinearMap ^ k) w = T (k • g) w := by
  induction k with
  | zero => simp [hT0]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearIsometry.coe_toLinearMap, hTadd,
      succ_nsmul']

/-- Eigenvectors of `B† B` for a nonzero eigenvalue are fixed by translations close to `0`. -/
theorem eventually_translate_eigen_eq [TopologicalSpace M] (T : M → E →ₗᵢ[ℝ] E)
    (hT0 : ∀ v, T 0 v = v)
    (hTadd : ∀ a b v, T a (T b v) = T (a + b) v)
    {n : ℕ} (hn : 0 < n) (hexp : ∀ g : M, n • g = 0)
    (B : E →L[ℝ] E) (hTB : ∀ g v, T g (B v) = B (T g v))
    (hmod : ∀ ε > 0, ∀ᶠ g in 𝓝 (0 : M), ∀ v, ‖T g (B v) - B v‖ ≤ ε * ‖v‖)
    {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ g in 𝓝 (0 : M), ∀ v, (adjoint B) (B v) = r • v → T g v = v := by
  have hC : 0 ≤ ‖(adjoint B)‖ := norm_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : 0 < |r| / (2 * n * (‖(adjoint B)‖ + 1)) := by positivity
  filter_upwards [hmod _ hε] with g hg v hv
  have hK : ∀ w, (adjoint B) (B w) = r • w → (adjoint B) (B (T g w)) = r • T g w := fun w hw => by
    rw [← hTB, ← translate_adjoint_comm T hT0 hTadd B hTB, hw, map_smul]
  have hstep : ∀ w, (adjoint B) (B w) = r • w → ‖T g w - w‖ ≤ 1 / (2 * n) * ‖w‖ := by
    intro w hw
    have key : r • (T g w - w) = (adjoint B) (T g (B w) - B w) := by
      rw [map_sub, ← translate_adjoint_comm T hT0 hTadd B hTB, hw, map_smul, smul_sub]
    have h1 : |r| * ‖T g w - w‖ ≤ ‖(adjoint B)‖ * (|r| / (2 * n * (‖(adjoint B)‖ + 1)) * ‖w‖) := by
      rw [← Real.norm_eq_abs, ← norm_smul, key]
      exact (le_opNorm _ _).trans (by gcongr; exact hg w)
    have hr' : 0 < |r| := abs_pos.mpr hr
    have h2 : ‖(adjoint B)‖ * (|r| / (2 * n * (‖(adjoint B)‖ + 1)) * ‖w‖)
        ≤ |r| * (1 / (2 * n) * ‖w‖) := by
      have : ‖(adjoint B)‖ / (‖(adjoint B)‖ + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have e : ‖(adjoint B)‖ * (|r| / (2 * n * (‖(adjoint B)‖ + 1)) * ‖w‖)
          = |r| * (‖(adjoint B)‖ / (‖(adjoint B)‖ + 1) * (1 / (2 * n)) * ‖w‖) := by
        field_simp
      rw [e]; gcongr
      calc ‖(adjoint B)‖ / (‖(adjoint B)‖ + 1) * (1 / (2 * n)) ≤ 1 * (1 / (2 * n)) := by gcongr
        _ = _ := one_mul _
    exact le_of_mul_le_mul_left (h1.trans h2) hr'
  refine eq_of_pow_eq_one_of_norm_sub_le (T g).toLinearMap (T g).norm_map hn
    (fun w => by rw [translate_pow_apply T hT0 hTadd, hexp, hT0]) (δ := 1 / (2 * n))
    (by field_simp; norm_num) v (hstep _ ?_)
  simp only [LinearIsometry.coe_toLinearMap, map_sub, hv, hK v hv, smul_sub]

/-- Eigenvectors of `B† B` for a nonzero eigenvalue are fixed by the identity component: their
stabiliser is an open, hence clopen, subgroup. -/
theorem translate_eigen_eq_of_mem_connectedComponent [TopologicalSpace M]
    [IsTopologicalAddGroup M] (T : M → E →ₗᵢ[ℝ] E) (hT0 : ∀ v, T 0 v = v)
    (hTadd : ∀ a b v, T a (T b v) = T (a + b) v)
    {n : ℕ} (hn : 0 < n) (hexp : ∀ g : M, n • g = 0)
    (B : E →L[ℝ] E) (hTB : ∀ g v, T g (B v) = B (T g v))
    (hmod : ∀ ε > 0, ∀ᶠ g in 𝓝 (0 : M), ∀ v, ‖T g (B v) - B v‖ ≤ ε * ‖v‖)
    {r : ℝ} (hr : r ≠ 0) {v : E} (hv : (adjoint B) (B v) = r • v)
    {c : M} (hc : c ∈ connectedComponent (0 : M)) : T c v = v := by
  let H : AddSubgroup M :=
    { carrier := {g | T g v = v}
      zero_mem' := hT0 v
      add_mem' := fun {a b} (ha : T a v = v) (hb : T b v = v) => by
        change T (a + b) v = v
        rw [← hTadd, hb, ha]
      neg_mem' := fun {g} (hg : T g v = v) => by
        change T (-g) v = v
        conv_lhs => rw [← hg]
        rw [hTadd, neg_add_cancel, hT0] }
  have hH : (H : Set M) ∈ 𝓝 (0 : M) :=
    (eventually_translate_eigen_eq T hT0 hTadd hn hexp B hTB hmod hr).mono fun g hg => hg v hv
  have hopen : IsOpen (H : Set M) := H.isOpen_of_mem_nhds hH
  exact (IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen hopen, hopen⟩ H.zero_mem) hc

/-- **The compact-operator step.** Let `T` be an isometric action of a topological abelian group
`M` of exponent `n` on a real Hilbert space, and `B` a compact operator commuting with `T` whose
composite with the action is uniformly continuous at `0`. Then `B` is invariant under translation
by every element of the identity component of `M`. -/
theorem compact_comp_translate_eq_of_mem_connectedComponent [TopologicalSpace M]
    [IsTopologicalAddGroup M] (T : M → E →ₗᵢ[ℝ] E) (hT0 : ∀ v, T 0 v = v)
    (hTadd : ∀ a b v, T a (T b v) = T (a + b) v)
    {n : ℕ} (hn : 0 < n) (hexp : ∀ g : M, n • g = 0)
    (B : E →L[ℝ] E) (hB : IsCompactOperator B) (hTB : ∀ g v, T g (B v) = B (T g v))
    (hmod : ∀ ε > 0, ∀ᶠ g in 𝓝 (0 : M), ∀ v, ‖T g (B v) - B v‖ ≤ ε * ‖v‖)
    {c : M} (hc : c ∈ connectedComponent (0 : M)) (u : E) : B (T c u) = B u := by
  set K : E →L[ℝ] E := (adjoint B).comp B with hKdef
  have hKc : IsCompactOperator K := hB.clm_comp (adjoint B)
  have hKs : (K : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
    simp only [hKdef, coe_coe, comp_apply, adjoint_inner_left, adjoint_inner_right]
  -- the closed subspace of vectors whose `K`-image is fixed by `T c`
  let P : Submodule ℝ E :=
    LinearMap.ker (((T c).toContinuousLinearMap.comp K - K : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hP : IsClosed (P : Set E) := ContinuousLinearMap.isClosed_ker _
  have hmemP : ∀ w, w ∈ P ↔ T c (K w) = K w := fun w => by
    simp [P, sub_eq_zero]
  have hle : (⨆ r, Module.End.eigenspace (K : Module.End ℝ E) r) ≤ P := by
    refine iSup_le fun r w hw => ?_
    rw [Module.End.mem_eigenspace_iff] at hw
    have hw' : K w = r • w := hw
    rw [hmemP, hw']
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [map_smul, translate_eigen_eq_of_mem_connectedComponent T hT0 hTadd hn hexp B hTB hmod hr
        (v := w) (by rw [← comp_apply, ← hKdef]; exact hw') hc]
  have htop : P = ⊤ := by
    have h1 := Submodule.topologicalClosure_eq_top_iff.mpr
      (orthogonalComplement_iSup_eigenspaces_eq_bot hKc hKs)
    exact top_le_iff.mp (h1 ▸ Submodule.topologicalClosure_minimal _ hle hP)
  have hfix : ∀ w, T c (K w) = K w := fun w => (hmemP w).mp (htop ▸ Submodule.mem_top)
  -- `f = u - T c u` is orthogonal to the `T c`-fixed vectors, `K f` is one of them
  have horth : inner ℝ (K (u - T c u)) (u - T c u) = 0 := by
    rw [inner_sub_right, ← hfix, (T c).inner_map_map, hfix, sub_self]
  have hBf : B (u - T c u) = 0 := by
    rw [hKdef, comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq] at horth
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp horth)
  rw [map_sub, sub_eq_zero] at hBf
  exact hBf.symm

end Spectral

section Translation

open MeasureTheory BoundedContinuousFunction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [μ.IsAddLeftInvariant]

/-- Translation by `0` on `L²` is the identity. -/
theorem translate_zero (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => 0 + x) (measurePreserving_add_left μ 0) v = v :=
  Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans
    (Filter.EventuallyEq.of_eq (by funext x; simp)))

/-- Translation on `L²` is an action: `τ a ∘ τ b = τ (a + b)`. -/
theorem translate_add (a b : M) (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => a + x) (measurePreserving_add_left μ a)
      (Lp.compMeasurePreservingₗᵢ ℝ (fun x => b + x) (measurePreserving_add_left μ b) v) =
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => (a + b) + x) (measurePreserving_add_left μ (a + b))
      v := by
  refine Lp.ext ?_
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  refine ((measurePreserving_add_left μ a).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving _ _)).trans ?_
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq ?_)
    (Lp.coeFn_compMeasurePreserving _ _).symm
  funext x; simp [Function.comp_def, add_left_comm, add_comm]

variable [IsFiniteMeasure μ]

/-- Translation on `L²` of a bounded continuous function is the class of its translate. -/
theorem translate_toLp (g : M) (u : M →ᵇ ℝ) :
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x) (measurePreserving_add_left μ g)
      (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ u) =
    BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (u.compContinuous (ContinuousMap.addLeft g)) := by
  refine Lp.ext ?_
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  refine ((measurePreserving_add_left μ g).quasiMeasurePreserving.ae_eq_comp
    (BoundedContinuousFunction.coeFn_toLp _ _ _ _)).trans ?_
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq ?_)
    (BoundedContinuousFunction.coeFn_toLp _ _ _ _).symm
  funext x; simp


omit [IsTopologicalAddGroup M] [μ.IsAddLeftInvariant] in
/-- For a continuous family `ψ` of bounded continuous functions, `v ↦ (x ↦ ⟪ψ x, v⟫)` is a
continuous linear map `L² → (M →ᵇ ℝ)`. -/
theorem exists_innerCLM [CompactSpace M] (ψ : M → M →ᵇ ℝ) (hψ : Continuous ψ) :
    ∃ B₀ : Lp ℝ 2 μ →L[ℝ] (M →ᵇ ℝ), ∀ v x,
      B₀ v x = inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v := by
  have hΦ : Continuous fun x => BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x) :=
    (ContinuousLinearMap.continuous _).comp hψ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Set.mem_univ _))
  let L : Lp ℝ 2 μ →ₗ[ℝ] (M →ᵇ ℝ) :=
    { toFun := fun v => mkOfCompact ⟨fun x => inner ℝ
          (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v, hΦ.inner continuous_const⟩
      map_add' := fun v w => by ext x; simp [inner_add_right]
      map_smul' := fun r v => by ext x; simp [inner_smul_right] }
  refine ⟨L.mkContinuous C fun v => ?_, fun v x => rfl⟩
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x trivial) (norm_nonneg _))

omit [AddCommGroup M] [IsTopologicalAddGroup M] [μ.IsAddLeftInvariant] in
/-- The operator `v ↦ (x ↦ ⟪ψ x, v⟫)` is compact (Arzelà–Ascoli). -/
theorem isCompactOperator_innerCLM [CompactSpace M] (ψ : M → M →ᵇ ℝ) (hψ : Continuous ψ)
    (B₀ : Lp ℝ 2 μ →L[ℝ] (M →ᵇ ℝ))
    (hB₀ : ∀ v x, B₀ v x = inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v) :
    IsCompactOperator B₀ := by
  have hΦ : Continuous fun x => BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x) :=
    (ContinuousLinearMap.continuous _).comp hψ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ one_pos, _, ?_, subset_closure⟩
  refine arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall 0 C) _ ?_ ?_
  · rintro _ x ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [hB₀]
    calc _ ≤ _ := norm_inner_le_norm _ _
      _ ≤ C * 1 :=
        mul_le_mul (hC x trivial) hv (norm_nonneg _) ((norm_nonneg _).trans (hC x trivial))
      _ = C := mul_one C
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hΦ.tendsto x₀) ε hε] with x hx
    rintro ⟨_, v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    simp only [Real.dist_eq, hB₀, ← inner_sub_left]
    calc _ ≤ _ := abs_real_inner_le_norm _ _
      _ ≤ ‖_‖ * 1 := by gcongr
      _ < ε := by rw [mul_one, ← dist_eq_norm, dist_comm]; exact hx

/-- The correlation operator commutes with translations when `ψ` is translation-covariant. -/
theorem translate_innerCLM [CompactSpace M] (ψ : M → M →ᵇ ℝ)
    (hψt : ∀ g x, (ψ x).compContinuous (ContinuousMap.addLeft g) = ψ (x - g))
    (B₀ : Lp ℝ 2 μ →L[ℝ] (M →ᵇ ℝ))
    (hB₀ : ∀ v x, B₀ v x = inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v)
    (g : M) (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x) (measurePreserving_add_left μ g)
      (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (B₀ v)) =
    BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (B₀
      (Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x) (measurePreserving_add_left μ g) v)) := by
  rw [translate_toLp]
  congr 1
  ext x
  rw [compContinuous_apply, ContinuousMap.coe_addLeft, hB₀, hB₀,
    ← (Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x)
      (measurePreserving_add_left μ g)).inner_map_map,
    translate_toLp, hψt, add_sub_cancel_left]

/-- The image of the correlation operator is uniformly continuous under translation:
`‖τ g (B v) - B v‖ ≤ ε ‖v‖` for `g` near `0`, uniformly in `v`. -/
theorem translate_innerCLM_sub_le [CompactSpace M] (ψ : M → M →ᵇ ℝ) (hψ : Continuous ψ)
    (hψt : ∀ g x, (ψ x).compContinuous (ContinuousMap.addLeft g) = ψ (x - g))
    (B₀ : Lp ℝ 2 μ →L[ℝ] (M →ᵇ ℝ))
    (hB₀ : ∀ v x, B₀ v x = inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ g in 𝓝 (0 : M), ∀ v : Lp ℝ 2 μ,
      ‖Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x) (measurePreserving_add_left μ g)
        (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (B₀ v)) -
        BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (B₀ v)‖ ≤ ε * ‖v‖ := by
  set ι := BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (α := M) with hι
  have hη : 0 < ε / (‖ι‖ ^ 2 + 1) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (hψ.tendsto 0) _ hη] with g hg v
  have hshift : ∀ x, ‖ψ (g + x) - ψ x‖ ≤ ‖ψ g - ψ 0‖ := fun x => by
    have : ψ (g + x) - ψ x = (ψ g - ψ 0).compContinuous (ContinuousMap.addLeft (-x)) := by
      ext y
      simp only [FunLike.coe_sub, Pi.sub_apply, compContinuous_apply]
      rw [← compContinuous_apply (ψ g), ← compContinuous_apply (ψ 0), hψt, hψt, sub_neg_eq_add,
        zero_sub, neg_neg]
    rw [this]
    exact norm_compContinuous_le _ _
  rw [translate_toLp, ← map_sub]
  have hD : ‖(B₀ v).compContinuous (ContinuousMap.addLeft g) - B₀ v‖ ≤
      ‖ι‖ * ‖ψ g - ψ 0‖ * ‖v‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, compContinuous_apply, ContinuousMap.coe_addLeft,
      hB₀, ← inner_sub_left, ← map_sub]
    calc _ ≤ _ := norm_inner_le_norm _ _
      _ ≤ ‖ι‖ * ‖ψ (g + x) - ψ x‖ * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr; exact hshift x
  have hg' : ‖ψ g - ψ 0‖ ≤ ε / (‖ι‖ ^ 2 + 1) := by
    rw [← dist_eq_norm]; exact hg.le
  calc _ ≤ ‖ι‖ * ‖(B₀ v).compContinuous (ContinuousMap.addLeft g) - B₀ v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖ι‖ * (‖ι‖ * (ε / (‖ι‖ ^ 2 + 1)) * ‖v‖) := by gcongr; exact hD.trans (by gcongr)
    _ = (‖ι‖ ^ 2 / (‖ι‖ ^ 2 + 1)) * ε * ‖v‖ := by ring
    _ ≤ 1 * ε * ‖v‖ := by
        gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
    _ = ε * ‖v‖ := by rw [one_mul]

omit [AddCommGroup M] [IsTopologicalAddGroup M] [μ.IsAddLeftInvariant] in
/-- The `L²` inner product of two bounded continuous functions. -/
theorem inner_toLp_toLp (a b : M →ᵇ ℝ) :
    inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ a)
      (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ b) = ∫ y, a y * b y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ a,
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ b] with y ha hb
  rw [ha, hb, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- The correlation operator `B = ι ∘ B₀` separates `ψ 0` from its translate by `x₀` when
`ψ 0` and `ψ 0 (x₀ + ·)` have disjoint supports. -/
theorem toLp_innerCLM_translate_ne [CompactSpace M] [μ.IsOpenPosMeasure] (ψ : M → M →ᵇ ℝ)
    (B₀ : Lp ℝ 2 μ →L[ℝ] (M →ᵇ ℝ))
    (hB₀ : ∀ v x, B₀ v x = inner ℝ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ x)) v)
    {x₀ : M} (hsupp : ∀ y, ψ 0 y * ψ 0 (x₀ + y) = 0) (hne : ψ 0 ≠ 0) :
    BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (B₀
      (Lp.compMeasurePreservingₗᵢ ℝ (fun x => x₀ + x) (measurePreserving_add_left μ x₀)
        (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ 0)))) ≠
    BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ
      (B₀ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ 0))) := by
  intro h
  have h0 := congrArg (fun f : M →ᵇ ℝ => f 0) (BoundedContinuousFunction.toLp_injective μ h)
  simp only [hB₀] at h0
  rw [translate_toLp, inner_toLp_toLp, real_inner_self_eq_norm_sq] at h0
  have hz : ∫ y, ψ 0 y * (ψ 0).compContinuous (ContinuousMap.addLeft x₀) y ∂μ = 0 := by
    simp [compContinuous_apply, hsupp]
  rw [hz] at h0
  have : BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ 0) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0.symm)
  exact hne (BoundedContinuousFunction.toLp_injective μ (this.trans (map_zero _).symm))

end Translation

/-- A continuous bump `φ` with `φ 0 = 1` whose support is disjoint from its translate by
`-x₀`, for `x₀ ≠ 0` in a compact Hausdorff group. -/
theorem exists_bump_mul_translate_eq_zero {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] {x₀ : M} (hne : x₀ ≠ 0) :
    ∃ φ : C(M, ℝ), φ 0 = 1 ∧ ∀ y, φ y * φ (x₀ + y) = 0 := by
  have hev : ∀ᶠ p : M × M in 𝓝 (0, 0), p.2 - p.1 ≠ x₀ :=
    (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (by simpa using hne.symm)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := Filter.eventually_prod_iff.mp hev
  have h0V : (0 : M) ∈ interior ({a | pa a} ∩ {b | pb b}) :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hpa hpb)
  obtain ⟨f, hfs, hft, -⟩ := exists_continuous_zero_one_of_isClosed
    (s := (interior ({a | pa a} ∩ {b | pb b}))ᶜ) (t := {(0 : M)})
    isOpen_interior.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr fun h => h h0V)
  refine ⟨f, hft rfl, fun y => ?_⟩
  by_cases hy : y ∈ interior ({a | pa a} ∩ {b | pb b})
  · by_cases hy' : x₀ + y ∈ interior ({a | pa a} ∩ {b | pb b})
    · exact absurd (add_sub_cancel_right x₀ y) (hp (interior_subset hy).1 (interior_subset hy').2)
    · simp [hfs hy']
  · simp [hfs hy]

end ContinuousCohomology.CompactBoundedExponent

/-!
## Compact abelian groups of bounded exponent are totally disconnected

The blueprint statements, deduced from the compact-operator
lemma. -/

open Topology

namespace ContinuousCohomology

/-- **Deep content (blueprint.tex dual:topological-pairing (a)).** A compact
Hausdorff abelian topological group of finite exponent has trivial identity
component: `connectedComponent (0 : M) = {0}`.

The blueprint argument: the identity component `M⁰ = connectedComponent 0` is a
connected compact abelian group killed by `n`; a connected compact abelian group
is divisible (Hewitt–Ross, AHA I, Thm 24.25), so `n • ·` is surjective on `M⁰`,
forcing `M⁰ = n • M⁰ = 0`. Divisibility needs Pontryagin duality, which Mathlib
lacks, so we argue directly instead (see the module docstring): for `x₀ ≠ 0` in the
identity component, the compact correlation operator `B` of a bump function
separating `x₀` from `0` on `L²(M, Haar)` would have to be invariant under
translation by `x₀` (`compact_comp_translate_eq_of_mem_connectedComponent`), which
the bump forbids (`toLp_innerCLM_translate_ne`). -/
theorem connectedComponent_zero_eq_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    connectedComponent (0 : M) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun x₀ hx₀ => ?_⟩
  by_contra hne
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨φ, hφ0, hsupp⟩ := CompactBoundedExponent.exists_bump_mul_translate_eq_zero hne
  let F : C(M × M, ℝ) := φ.comp ⟨fun p => p.2 - p.1, by fun_prop⟩
  let ψ : M → BoundedContinuousFunction M ℝ := fun b =>
    BoundedContinuousFunction.mkOfCompact (F.curry b)
  have hψ : Continuous ψ :=
    (ContinuousMap.isometryEquivBoundedOfCompact M ℝ).continuous.comp F.curry.continuous
  have hψv : ∀ b y, ψ b y = φ (y - b) := fun _ _ => rfl
  have hψt : ∀ g x, (ψ x).compContinuous (ContinuousMap.addLeft g) = ψ (x - g) := fun g x => by
    ext y
    rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addLeft, hψv, hψv,
      show g + y - x = y - (x - g) by abel]
  let μ : MeasureTheory.Measure M := MeasureTheory.Measure.addHaar
  obtain ⟨B₀, hB₀⟩ := CompactBoundedExponent.exists_innerCLM (μ := μ) ψ hψ
  have hBc : IsCompactOperator ((BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ).comp B₀) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (CompactBoundedExponent.isCompactOperator_innerCLM ψ hψ B₀ hB₀).clm_comp _
  let T : M → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ := fun g =>
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (fun x => g + x)
      (MeasureTheory.measurePreserving_add_left μ g)
  have h1 : ∀ v, T 0 v = v := fun v => CompactBoundedExponent.translate_zero v
  have h2 : ∀ a b v, T a (T b v) = T (a + b) v := fun a b v =>
    CompactBoundedExponent.translate_add a b v
  let B := (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ).comp B₀
  have h3 : ∀ g v, T g (B v) = B (T g v) := fun g v =>
    CompactBoundedExponent.translate_innerCLM ψ hψt B₀ hB₀ g v
  have h4 : ∀ ε > 0, ∀ᶠ g in 𝓝 (0 : M), ∀ v, ‖T g (B v) - B v‖ ≤ ε * ‖v‖ :=
    fun ε hε => CompactBoundedExponent.translate_innerCLM_sub_le ψ hψ hψt B₀ hB₀ ε hε
  have key := CompactBoundedExponent.compact_comp_translate_eq_of_mem_connectedComponent
    T h1 h2 hn hexp B hBc h3 h4 hx₀ (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ (ψ 0))
  simp only [B, T, ContinuousLinearMap.comp_apply] at key
  refine CompactBoundedExponent.toLp_innerCLM_translate_ne ψ B₀ hB₀ (x₀ := x₀)
    (fun y => ?_) (fun h => ?_) key
  · simp only [hψv, sub_zero, hsupp]
  · have := congrArg (fun f : BoundedContinuousFunction M ℝ => f 0) h
    simp [hψv, hφ0] at this

/-- A compact Hausdorff abelian topological group of finite exponent is totally
disconnected. Immediate from `connectedComponent_zero_eq_of_compact_boundedExponent`
via `totallyDisconnectedSpace_iff_connectedComponent_zero`.

-- blueprint.tex dual:topological-pairing (a) -/
theorem totallyDisconnectedSpace_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    TotallyDisconnectedSpace M :=
  totallyDisconnectedSpace_iff_connectedComponent_zero.mpr
    (connectedComponent_zero_eq_of_compact_boundedExponent M hn hexp)

/-- **Blueprint dual:topological-pairing (a).** A compact Hausdorff abelian
topological group `M` of finite exponent is profinite: there is a `ProfiniteGrp`
whose underlying additive group is additively isomorphic to `M`.

We package `M` multiplicatively as `Multiplicative M`, which is a compact
Hausdorff totally disconnected topological group (the last from
`totallyDisconnectedSpace_of_compact_boundedExponent`), hence a `ProfiniteGrp` via
`ProfiniteGrp.of`. Its additive shadow `Additive (Multiplicative M)` is `M`. -/
theorem exists_profiniteGrp_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    ∃ P : ProfiniteGrp.{0}, Nonempty (Additive ↥P ≃+ M) := by
  have : TotallyDisconnectedSpace M :=
    totallyDisconnectedSpace_of_compact_boundedExponent M hn hexp
  have : TotallyDisconnectedSpace (Multiplicative M) := ‹TotallyDisconnectedSpace M›
  have : CompactSpace (Multiplicative M) := ‹CompactSpace M›
  refine ⟨ProfiniteGrp.of (Multiplicative M), ⟨?_⟩⟩
  -- `Additive ↥(ProfiniteGrp.of (Multiplicative M))` is `Additive (Multiplicative M) = M`.
  exact AddEquiv.refl M

end ContinuousCohomology
