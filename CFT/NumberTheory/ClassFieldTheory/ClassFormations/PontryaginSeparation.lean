/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UrysohnsLemma

/-!
# Character separation for compact Hausdorff abelian groups (Pontryagin faithfulness)

This module proves the **character-separation** fact for compact Hausdorff
abelian topological groups: continuous characters into the circle separate a
point from a closed subgroup that does not contain it.  This is the faithfulness
half of Pontryagin duality, the abelian case of the Peter–Weyl theorem.

It is the deep analytic input to the profiniteness argument for the finite-layer
Tate groups (`CFT/ClassFormations/LayerTateCompact.lean`): a compact connected
abelian group is divisible, because its character group is torsion-free, and
faithfulness is what makes "no nontrivial characters obstruct `n`-divisibility"
force `n`-divisibility.

## Proof

Mathlib has neither Peter–Weyl nor Pontryagin faithfulness, but it now has the spectral
theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`,
`ContinuousLinearMap.finite_dimensional_eigenspace`) and simultaneous diagonalisation of
commuting symmetric families in finite dimension
(`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`).  The proof runs as follows.

* *Abstract part* (`exists_character_of_compactOperator`): let `τ` be a strongly continuous
  unitary representation of an abelian topological group `G` on a Hilbert space and `T` a
  compact self-adjoint operator commuting with `τ` such that `τ y` does not fix the range of
  `T`.  Each eigenspace of `T` with nonzero eigenvalue is finite-dimensional and
  `τ`-invariant, hence spanned by joint eigenvectors of the `τ a`, and a joint eigenvector
  is a continuous character.  If every character were trivial at `y`, `τ y` would fix every
  eigenspace, hence the dense span of the eigenspaces, hence the range of `T`.
* *Compactness* (`isCompactOperator_coeffCLM`): pairing with a continuous family
  `k : X → E` on a compact space is a compact operator `E →L[ℂ] (X →ᵇ ℂ)` (Arzelà–Ascoli).
* *Analytic part* (`exists_compactOperator_translateL2`): on `L²(G, μ)` for a Haar measure,
  with `v` not fixed by translation by `y`, the operator `A w = (a ↦ ⟪τ (-a) v, w⟫)` is
  compact and translation-equivariant, and `T = A† A` has range not fixed by `τ y`.  No
  Fubini theorem is needed, so no second-countability assumption either.
-/

@[expose] public section

open scoped BigOperators

namespace ClassFieldTheory

universe u

namespace PontryaginSeparation

open Module End

universe v

section Abstract

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [TopologicalSpace G] in
theorem apply_zero_of_add (τ : G → E →ₗᵢ[ℂ] E) (hmul : ∀ a b w, τ (a + b) w = τ a (τ b w))
    (w : E) : τ 0 w = w :=
  (τ 0).injective (by rw [← hmul, add_zero])

omit [TopologicalSpace G] in
theorem inner_apply_left_of_add (τ : G → E →ₗᵢ[ℂ] E)
    (hmul : ∀ a b w, τ (a + b) w = τ a (τ b w)) (a : G) (u w : E) :
    inner ℂ (τ a u) w = inner ℂ u (τ (-a) w) := by
  conv_lhs => rw [← apply_zero_of_add τ hmul w, ← add_neg_cancel a, hmul]
  exact (τ a).inner_map_map u _

/-- A joint eigenvector of a strongly continuous unitary representation of an abelian group
gives a continuous character. -/
theorem exists_character_of_eigenvector (τ : G → E →ₗᵢ[ℂ] E)
    (hmul : ∀ a b w, τ (a + b) w = τ a (τ b w))
    (hcont : ∀ w, Continuous fun a => τ a w) {w : E} (hw : w ≠ 0)
    (hc : ∀ a, ∃ c : ℂ, τ a w = c • w) :
    ∃ χ : ContinuousMonoidHom (Multiplicative G) Circle,
      ∀ a, τ a w = ((χ (Multiplicative.ofAdd a) : Circle) : ℂ) • w := by
  choose c hc using hc
  have hinj : Function.Injective fun z : ℂ => z • w := smul_left_injective ℂ hw
  have hcmul : ∀ a b, c (a + b) = c a * c b := by
    intro a b
    apply hinj
    simp only
    rw [← hc, hmul, hc b, map_smul, hc a, smul_smul, mul_comm]
  have hnorm : ∀ a, ‖c a‖ = 1 := by
    intro a
    have h := (τ a).norm_map w
    rw [hc, norm_smul] at h
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    exact (mul_eq_right₀ hw').mp h
  have hcform : ∀ a, c a = inner ℂ w (τ a w) / inner ℂ w w := by
    intro a
    rw [hc, inner_smul_right, mul_div_assoc, div_self (inner_self_ne_zero.mpr hw), mul_one]
  have hccont : Continuous c := by
    have : c = fun a => inner ℂ w (τ a w) / inner ℂ w w := funext hcform
    rw [this]
    exact (continuous_const.inner (hcont w)).div_const _
  refine ⟨{ toFun := fun m => ⟨c m.toAdd, by simp [Submonoid.unitSphere, hnorm]⟩
            map_one' := ?_
            map_mul' := ?_
            continuous_toFun := ?_ }, fun a => ?_⟩
  · apply Subtype.ext
    change c 0 = 1
    have h := hnorm 0
    have h2 : c 0 * c 0 = c 0 := by rw [← hcmul, add_zero]
    have h0 : c 0 ≠ 0 := by intro h'; rw [h'] at h; simp at h
    exact (mul_eq_left₀ h0).mp h2
  · intro m n
    apply Subtype.ext
    change c (m.toAdd + n.toAdd) = c m.toAdd * c n.toAdd
    exact hcmul _ _
  · exact Continuous.subtype_mk (hccont.comp continuous_toAdd) _
  · exact hc a


omit [TopologicalSpace G] in
/-- A finite-dimensional unitary representation `ρ` of an abelian group is spanned by joint
eigenvectors: a submodule containing every joint eigenvector is everything. -/
-- Length (~50 lines): the unitary family is replaced by the commuting symmetric family
-- `ρ a + ρ (-a)`, `I • (ρ a - ρ (-a))` so that Mathlib's simultaneous diagonalisation applies;
-- the symmetry, commutation and eigenvalue-recovery computations are each short and used once,
-- so extracting them would only add statement overhead.  Not circular: no character appears.
theorem eq_top_of_jointEigenvectors_mem {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : G → Module.End ℂ V)
    (hmul : ∀ a b x, ρ (a + b) x = ρ a (ρ b x))
    (hadj : ∀ a x z, inner ℂ (ρ a x) z = inner ℂ x (ρ (-a) z)) (F : Submodule ℂ V)
    (hF : ∀ x : V, (∀ a, ∃ c : ℂ, ρ a x = c • x) → x ∈ F) : F = ⊤ := by
  have hρc : ∀ a b, Commute (ρ a) (ρ b) := by
    intro a b
    ext x
    simp only [Module.End.mul_apply]
    rw [← hmul, ← hmul, add_comm]
  let S : Bool × G → Module.End ℂ V := fun i =>
    if i.1 then ρ i.2 + ρ (-i.2) else Complex.I • (ρ i.2 - ρ (-i.2))
  have hS : ∀ i, (S i).IsSymmetric := by
    rintro ⟨b, a⟩ x z
    cases b
    · simp only [S, Bool.false_eq_true, ite_false, LinearMap.smul_apply, LinearMap.sub_apply,
        inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hadj, neg_neg,
        Complex.conj_I]
      ring
    · simp only [S, ite_true, LinearMap.add_apply, inner_add_left, inner_add_right, hadj, neg_neg]
      ring
  have hSc : Pairwise fun i j => Commute (S i) (S j) := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ -
    cases b <;> cases b' <;>
      simp only [S, Bool.false_eq_true, ite_false, ite_true] <;>
      first
      | exact (((hρc _ _).sub_left (hρc _ _)).sub_right
          ((hρc _ _).sub_left (hρc _ _))).smul_left _ |>.smul_right _
      | exact (((hρc _ _).sub_left (hρc _ _)).add_right
          ((hρc _ _).sub_left (hρc _ _))).smul_left _
      | exact (((hρc _ _).add_left (hρc _ _)).sub_right
          ((hρc _ _).add_left (hρc _ _))).smul_right _
      | exact ((hρc _ _).add_left (hρc _ _)).add_right ((hρc _ _).add_left (hρc _ _))
  rw [eq_top_iff, ← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hS hSc]
  refine iSup_le fun χ x hx => hF x fun a => ?_
  rw [Submodule.mem_iInf] at hx
  have h1 := mem_eigenspace_iff.mp (hx (true, a))
  have h2 := mem_eigenspace_iff.mp (hx (false, a))
  simp only [S, ite_true, Bool.false_eq_true, ite_false, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply] at h1 h2
  refine ⟨(χ (true, a) - Complex.I * χ (false, a)) / 2, ?_⟩
  have h2x : (2 : ℂ) • ρ a x = (χ (true, a) - Complex.I * χ (false, a)) • x := by
    rw [sub_smul, ← h1, mul_smul, ← h2]
    simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    module
  rw [div_eq_inv_mul, mul_smul, ← h2x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- If every continuous character is trivial at `y`, then `τ y` fixes every finite-dimensional
`τ`-invariant subspace pointwise. -/
theorem fixed_of_finiteDimensional (τ : G → E →ₗᵢ[ℂ] E)
    (hmul : ∀ a b w, τ (a + b) w = τ a (τ b w))
    (hcont : ∀ w, Continuous fun a => τ a w) {y : G}
    (hchar : ∀ χ : ContinuousMonoidHom (Multiplicative G) Circle, χ (Multiplicative.ofAdd y) = 1)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hW : ∀ a, ∀ w ∈ W, τ a w ∈ W) :
    ∀ w ∈ W, τ y w = w := by
  let ρ : G → Module.End ℂ W := fun a => (τ a).toLinearMap.restrict (hW a)
  have hρ : ∀ a (x : W), ((ρ a x : W) : E) = τ a x := fun _ _ => rfl
  have hF := eq_top_of_jointEigenvectors_mem ρ
    (fun a b x => Subtype.ext (by simp only [hρ, hmul]))
    (fun a x z => by
      simp only [Submodule.coe_inner, hρ, inner_apply_left_of_add τ hmul])
    (LinearMap.ker (ρ y - 1)) (fun x hx => by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      by_cases hx0 : x = 0
      · rw [hx0, map_zero]
      have hc : ∀ a, ∃ c : ℂ, τ a x = c • (x : E) := fun a =>
        (hx a).imp fun c hc => by rw [← hρ, hc, Submodule.coe_smul]
      obtain ⟨χ, hχ⟩ :=
        exists_character_of_eigenvector τ hmul hcont (by simpa using hx0) hc
      apply Subtype.ext
      rw [hρ, hχ, hchar χ]
      simp)
  intro w hw
  have : (⟨w, hw⟩ : W) ∈ LinearMap.ker (ρ y - 1) := hF ▸ Submodule.mem_top
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
  exact congrArg Subtype.val this

theorem exists_character_of_compactOperator [CompleteSpace E]
    (τ : G → E →ₗᵢ[ℂ] E) (hmul : ∀ a b w, τ (a + b) w = τ a (τ b w))
    (hcont : ∀ w, Continuous fun a => τ a w)
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hTs : (T : E →ₗ[ℂ] E).IsSymmetric)
    (hcomm : ∀ a w, T (τ a w) = τ a (T w)) {y : G} (hy : ∃ w, τ y (T w) ≠ T w) :
    ∃ χ : ContinuousMonoidHom (Multiplicative G) Circle, χ (Multiplicative.ofAdd y) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w₀, hw₀⟩ := hy
  let D : E →L[ℂ] E := (τ y).toContinuousLinearMap.comp T - T
  have hD : ∀ μ, ∀ w ∈ eigenspace (T : Module.End ℂ E) μ, D w = 0 := by
    intro μ w hw
    have hTw : T w = μ • w := mem_eigenspace_iff.mp hw
    simp only [D, sub_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, sub_eq_zero]
    by_cases hμ : μ = 0
    · rw [hTw, hμ, zero_smul, map_zero]
    have := ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ
    have hW : ∀ a, ∀ v ∈ eigenspace (T : Module.End ℂ E) μ,
        τ a v ∈ eigenspace (T : Module.End ℂ E) μ := by
      intro a v hv
      rw [mem_eigenspace_iff] at hv ⊢
      change T (τ a v) = μ • τ a v
      rw [hcomm, show T v = μ • v from hv, map_smul]
    have hfix := fixed_of_finiteDimensional τ hmul hcont hcon _ hW
    rw [hTw, map_smul, hfix w hw]
  have hker : (⨆ μ, eigenspace (T : Module.End ℂ E) μ) ≤ LinearMap.ker (D : E →ₗ[ℂ] E) :=
    iSup_le fun μ w hw => hD μ w hw
  have hclosed : IsClosed ((LinearMap.ker (D : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    D.isClosed_ker
  have hcl := Submodule.topologicalClosure_minimal _ hker hclosed
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTs,
    Submodule.bot_orthogonal_eq_top, top_le_iff] at hcl
  have : D w₀ = 0 := by
    have : w₀ ∈ LinearMap.ker (D : E →ₗ[ℂ] E) := hcl ▸ Submodule.mem_top
    exact this
  apply hw₀
  simpa [D, sub_eq_zero] using this

end Abstract

section Coeff

open Metric
open scoped BoundedContinuousFunction

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pairing with a continuous family `k : X → E` on a compact space, as a continuous linear map
`E →L[ℂ] (X →ᵇ ℂ)`. -/
noncomputable def coeffCLM (k : C(X, E)) : E →L[ℂ] (X →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => BoundedContinuousFunction.mkOfCompact
        ⟨fun a => inner ℂ (k a) w, continuous_inner.comp (k.continuous.prodMk continuous_const)⟩
      map_add' := fun w w' => by ext a; simp [inner_add_right]
      map_smul' := fun c w => by ext a; simp [inner_smul_right] }
    (⨆ a, ‖k a‖) (fun w => by
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (Real.iSup_nonneg fun a => norm_nonneg _) (norm_nonneg _))).mpr fun a => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk]
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact le_ciSup (f := fun a => ‖k a‖)
        ((isCompact_range (by fun_prop)).bddAbove) a)

theorem coeffCLM_apply (k : C(X, E)) (w : E) (a : X) : coeffCLM k w a = inner ℂ (k a) w := rfl

/-- Pairing with a continuous family on a compact space is a compact operator (Arzelà–Ascoli). -/
theorem isCompactOperator_coeffCLM (k : C(X, E)) : IsCompactOperator (coeffCLM k) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨ball 0 1, ball_mem_nhds 0 one_pos, ?_⟩
  obtain ⟨R, hR⟩ := (isCompact_range k.continuous).isBounded.subset_closedBall 0
  refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 R) (isCompact_closedBall 0 R) _
    ?_ ?_
  · intro f a hf
    obtain ⟨w, hw, rfl⟩ := (Set.mem_image _ _ _).mp hf
    rw [mem_closedBall_zero_iff, coeffCLM_apply]
    have hkR : ‖k a‖ ≤ R := mem_closedBall_zero_iff.mp (hR ⟨a, rfl⟩)
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    calc ‖inner ℂ (k a) w‖ ≤ ‖k a‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ R * 1 := by gcongr; exact (norm_nonneg _).trans hkR
      _ = R := mul_one R
  · intro a₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hk : ∀ᶠ x in nhds a₀, dist (k a₀) (k x) < ε := by
      have := (Metric.tendsto_nhds.mp (k.continuous.tendsto a₀)) ε hε
      filter_upwards [this] with x hx
      rwa [dist_comm]
    filter_upwards [hk] with x hx
    rintro ⟨f, hf⟩
    obtain ⟨w, hw, rfl⟩ := (Set.mem_image _ _ _).mp hf
    rw [coeffCLM_apply, coeffCLM_apply, dist_eq_norm]
    rw [← inner_sub_left]
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    calc ‖inner ℂ (k a₀ - k x) w‖ ≤ ‖k a₀ - k x‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖k a₀ - k x‖ * 1 := by gcongr
      _ < ε := by rw [mul_one, ← dist_eq_norm]; exact hx

end Coeff

section L2

open MeasureTheory
open scoped BoundedContinuousFunction

theorem compMeasurePreserving_congr {G : Type u} [MeasurableSpace G] {μ : Measure G}
    {f g : G → G} (h : f = g) (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (w : Lp ℂ 2 μ) : Lp.compMeasurePreserving f hf w = Lp.compMeasurePreserving g hg w := by
  subst h; rfl

/-- A vector whose inner product with its image under a linear isometry is its squared norm
is fixed by that isometry. -/
theorem eq_of_inner_apply_eq {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : E →ₗᵢ[ℂ] E) {u : E} (h : inner ℂ u (τ u) = inner ℂ u u) : τ u = u := by
  have h2 : ‖τ u - u‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, τ.norm_map, ← inner_conj_symm, h, RCLike.conj_re, inner_self_eq_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

section Haar

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem measurePreserving_addRight (a : G) :
    MeasurePreserving (ContinuousMap.addRight a) μ μ := by
  simpa using measurePreserving_add_right μ a

/-- Translation `w ↦ w (· + a)` on `L²(G, μ)`, as a linear isometry. -/
noncomputable def translateL2 (a : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (ContinuousMap.addRight a) (measurePreserving_addRight μ a)

theorem translateL2_apply (a : G) (w : Lp ℂ 2 μ) :
    translateL2 μ a w =
      Lp.compMeasurePreserving (ContinuousMap.addRight a) (measurePreserving_addRight μ a) w :=
  rfl

theorem translateL2_add (a b : G) (w : Lp ℂ 2 μ) :
    translateL2 μ (a + b) w = translateL2 μ a (translateL2 μ b w) := by
  rw [translateL2_apply, translateL2_apply, translateL2_apply]
  exact (compMeasurePreserving_congr (funext fun x => by simp [add_assoc]) _ _ w).trans
    (Lp.compMeasurePreserving_comp_apply w (measurePreserving_addRight μ b)
      (measurePreserving_addRight μ a))

theorem continuous_translateL2 [CompactSpace G] [μ.Regular] (w : Lp ℂ 2 μ) :
    Continuous fun a => translateL2 μ a w := by
  have hc : Continuous fun a : G => ContinuousMap.addRight a :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      simp only [ContinuousMap.coe_addRight]
      fun_prop)
  exact (Continuous.compMeasurePreservingLp (f := fun _ => w) continuous_const hc
    (fun a => measurePreserving_addRight μ a) ENNReal.ofNat_ne_top).congr
    fun a => (translateL2_apply μ a w).symm

theorem translateL2_toLp [CompactSpace G] (c : G) (u : G →ᵇ ℂ) :
    translateL2 μ c (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ u) =
      BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
        (u.compContinuous (ContinuousMap.addRight c)) := by
  apply Lp.ext
  rw [translateL2_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ u) (measurePreserving_addRight μ c),
    (measurePreserving_addRight μ c).quasiMeasurePreserving.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) u),
    BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (u.compContinuous (ContinuousMap.addRight c))] with x h1 h2 h3
  rw [h1, h3]
  exact h2

/-- Some vector of `L²(G, μ)` is moved by translation by `y ≠ 0` (Urysohn). -/
theorem exists_translateL2_ne [CompactSpace G] [T2Space G] {y : G} (hy : y ≠ 0) :
    ∃ v : Lp ℂ 2 μ, translateL2 μ y v ≠ v := by
  obtain ⟨f₀, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (0 : G))) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hy.symm)
  let f : G →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ((f₀ x : ℝ) : ℂ), by fun_prop⟩
  refine ⟨BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ f, fun h => ?_⟩
  rw [translateL2_toLp] at h
  have := congrArg (fun g : G →ᵇ ℂ => g 0) (BoundedContinuousFunction.toLp_injective μ h)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight,
    zero_add, f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at this
  rw [hf1 (Set.mem_singleton y), hf0 (Set.mem_singleton 0)] at this
  simp at this

/-- **The analytic input.** For `v` moved by translation by `y`, the operator
`T = A† A`, where `A w = (a ↦ ⟪τ (-a) v, w⟫)` viewed in `L²`, is compact, self-adjoint,
translation-equivariant, and its range is not fixed by translation by `y`. -/
-- Length (~65 lines): four properties of one operator, each 6–15 lines; the equivariance of
-- `A` and of `A†` are used only here.  The construction (`A` through `coeffCLM`) is the
-- right one: it needs no Fubini theorem, hence no second countability.  Not circular.
theorem exists_compactOperator_translateL2 [CompactSpace G] [T2Space G] {y : G}
    {v : Lp ℂ 2 μ} (hv : translateL2 μ y v ≠ v) [μ.Regular] :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧
      (T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric ∧
      (∀ c w, T (translateL2 μ c w) = translateL2 μ c (T w)) ∧
      ∃ w, translateL2 μ y (T w) ≠ T w := by
  have hmul := translateL2_add μ
  have hadj := inner_apply_left_of_add (translateL2 μ) hmul
  let ι : (G →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
  let k : C(G, Lp ℂ 2 μ) :=
    ⟨fun a => translateL2 μ (-a) v, (continuous_translateL2 μ v).comp continuous_neg⟩
  have hK : ∀ w a, coeffCLM k w a = inner ℂ (translateL2 μ (-a) v) w := fun w a => by
    rw [coeffCLM_apply, ContinuousMap.coe_mk]
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ι.comp (coeffCLM k)
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (ContinuousLinearMap.adjoint A).comp A
  have hKτ : ∀ c w, coeffCLM k (translateL2 μ c w) =
      (coeffCLM k w).compContinuous (ContinuousMap.addRight c) := by
    intro c w
    ext a
    simp only [hK, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight]
    rw [← neg_neg c, ← hadj, ← hmul, neg_neg, show -c + -a = -(a + c) by abel]
  have hAτ : ∀ c w, A (translateL2 μ c w) = translateL2 μ c (A w) := by
    intro c w
    simp only [A, ι, ContinuousLinearMap.comp_apply, hKτ, translateL2_toLp]
  have hAdτ : ∀ c u, ContinuousLinearMap.adjoint A (translateL2 μ c u) =
      translateL2 μ c (ContinuousLinearMap.adjoint A u) := by
    intro c u
    refine ext_inner_right ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hadj, ← hAτ,
      ← ContinuousLinearMap.adjoint_inner_left, hadj]
  refine ⟨T, ?_, fun x z => ?_, fun c w => ?_, ?_⟩
  · have := ((isCompactOperator_coeffCLM k).clm_comp ι).clm_comp (ContinuousLinearMap.adjoint A)
    rwa [← ContinuousLinearMap.coe_comp, ← ContinuousLinearMap.coe_comp] at this
  · simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · simp only [T, ContinuousLinearMap.comp_apply, hAτ, hAdτ]
  by_contra hcon
  push Not at hcon
  have hu : translateL2 μ (-y) (A v) = A v := by
    apply eq_of_inner_apply_eq
    rw [← hAτ, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← hadj]
    change inner ℂ (translateL2 μ y (T v)) v = _
    rw [hcon v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hKv : (coeffCLM k v).compContinuous (ContinuousMap.addRight (-y)) = coeffCLM k v := by
    apply (show Function.Injective ι from BoundedContinuousFunction.toLp_injective μ)
    rw [← translateL2_toLp]
    exact hu
  have h1 := congrArg (fun g : G →ᵇ ℂ => g y) hKv
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight,
    add_neg_cancel, hK, neg_zero, apply_zero_of_add _ hmul] at h1
  have h2 : translateL2 μ (-y) v = v := by
    apply eq_of_inner_apply_eq
    rw [← inner_conj_symm, ← h1, inner_conj_symm]
  apply hv
  conv_lhs => rw [← h2, ← hmul, add_neg_cancel, apply_zero_of_add _ hmul]

end Haar

/-- **Pontryagin faithfulness, point version.** Continuous characters separate the points of a
compact Hausdorff abelian group. -/
theorem exists_character_ne_one {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] {y : G} (hy : y ≠ 0) :
    ∃ χ : ContinuousMonoidHom (Multiplicative G) Circle, χ (Multiplicative.ofAdd y) ≠ 1 := by
  borelize G
  obtain ⟨v, hv⟩ := exists_translateL2_ne (Measure.addHaar : Measure G) hy
  obtain ⟨T, hT, hTs, hcomm, hTy⟩ := exists_compactOperator_translateL2 _ hv
  exact exists_character_of_compactOperator (translateL2 _) (translateL2_add _)
    (continuous_translateL2 _) T hT hTs hcomm hTy

end L2

end PontryaginSeparation

/-- **Character separation for compact Hausdorff abelian groups (Pontryagin
faithfulness / Peter–Weyl).**

For `H` a compact Hausdorff abelian topological group, a closed subgroup
`K : AddSubgroup H`, and a point `x ∉ K`, there is a continuous character
`χ : ContinuousMonoidHom (Multiplicative H) Circle` that is trivial on `K` and
nontrivial at `x`.  Equivalently, continuous characters into `Circle` separate
the points of the compact Hausdorff abelian quotient `H ⧸ K`.

This is the faithfulness half of Pontryagin duality: apply
`PontryaginSeparation.exists_character_ne_one` to `H ⧸ K` and pull back along the
quotient map. -/
-- blueprint.tex cf:universal-norms-lc / foundations:annihilation
--   (Pontryagin faithfulness / Peter–Weyl for compact abelian groups)
theorem exists_character_separating_closed_subgroup
    {H : Type u} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [CompactSpace H] [T2Space H] (K : AddSubgroup H) (hK : IsClosed (K : Set H))
    {x : H} (hx : x ∉ K) :
    ∃ χ : ContinuousMonoidHom (Multiplicative H) Circle,
      (∀ k ∈ K, χ (Multiplicative.ofAdd k) = 1) ∧
      χ (Multiplicative.ofAdd x) ≠ 1 := by
  have : IsClosed (K : Set H) := hK
  have hy : (x : H ⧸ K) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨χ, hχ⟩ := PontryaginSeparation.exists_character_ne_one hy
  let π : ContinuousMonoidHom (Multiplicative H) (Multiplicative (H ⧸ K)) :=
    { toMonoidHom := (QuotientAddGroup.mk' K).toMultiplicative
      continuous_toFun := continuous_quotient_mk' }
  refine ⟨χ.comp π, fun k hk => ?_, hχ⟩
  change χ (Multiplicative.ofAdd ((k : H ⧸ K))) = 1
  rw [(QuotientAddGroup.eq_zero_iff k).mpr hk]
  exact map_one χ

end ClassFieldTheory
