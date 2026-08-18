/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.TateConnectingReprNeg
import CFT.Foundations.TateNegModel

attribute [local instance] Fintype.ofFinite

/-!
# Seam-shifted complete-resolution cochain at general negative degree

This module builds the arbitrary-negative-degree analogue of the degree-`-1`
seam construction `CFT.Foundations.negSeamSection` / `negSeamNorm` /
`negSeamPullback` (`CFT/Foundations/TateConnectingReprNeg.lean`), phrased in the
value-function complete-resolution model of `CFT/Foundations/TateNegModel.lean`
(`Rep.EquivariantValueFun`, `IsCompleteResolutionCocycle`).

For a short exact sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k G` and a
degree-`-(n+2)` representative
`x : Rep.EquivariantValueFun S.X₃ (Fin (n + 2) → G)` satisfying
`IsCompleteResolutionCocycle S.X₃ (n + 1) x`, the connecting-map (dimension-shift)
recipe produces a degree-`-(n+1)` value function
`x' : Rep.EquivariantValueFun S.X₁ (Fin (n + 1) → G)`
on `S.X₁` by the standard snake chase, carried out pointwise on value functions:

1. **Equivariant lift** (`negDegSeamLift`): choose a set-theoretic section `σ` of
   the epi `S.g` (`negSeamSection`) and lift `x` to a `G`-equivariant value
   function on `S.X₂` by `τ ↦ ρ_{X₂}(τ 0) · σ(x((τ 0)⁻¹ • τ))`.  This lifts `x`
   (`negDegSeamLift_g`) and is equivariant (`negDegSeamLift_equivariant`).
2. **Seam differential** (`negDegSeamDiff`): apply the complete-resolution dual
   differential in its explicit alternating `insertNth` form
   `∑ p, ∑ h, (-1)^p • xLift(insertNth p h c)` (the value-level transpose recorded by
   `IsCompleteResolutionCocycle.insertNth_sum`).  Because `x` is a cocycle this
   value maps to `0` under `S.g` (`negDegSeamDiff_g_eq_zero`) and is equivariant
   (`negDegSeamDiff_equivariant`).
3. **Pull-back** (`negDegSeamPullback`): being killed by `S.g`, the seam value
   lies in the image of the mono `S.f` (exactness `negSeam_exact`); pull it back
   to `S.X₁`.  Injectivity of `S.f` transports equivariance to `x'`
   (`negDegSeamPullback_spec`, `negDegSeamPullback_equivariant`).

The cocycle property `IsCompleteResolutionCocycle S.X₁ n x'` and the class-level
`TateCohomology.δ` identity are handled in the sibling tasks
`profinite-cup-1-1-1-1-3-2-2-1-2` and `-1-3`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, case `p ≤ -2`);
`foundations:dim-shift`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.Foundations

open Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

/-- Diagonal-action compatibility of `Fin.insertNth`:
`g • insertNth p h c = insertNth p (g * h) (g • c)`. -/
lemma smul_insertNth {G : Type u} [Group G] (n : ℕ)
    (g : G) (p : Fin (n + 2)) (h : G) (c : Fin (n + 1) → G) :
    g • Fin.insertNth p h c = Fin.insertNth p (g * h) (g • c) := by
  funext j
  refine Fin.succAboveCases p ?_ (fun i => ?_) j
  · simp only [Pi.smul_apply, Fin.insertNth_apply_same, smul_eq_mul]
  · simp only [Pi.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]

/-- **Value of a value-function cochain precomposed with a coefficient morphism.**
The value function of `F ≫ φ` (for `F : X n ⟶ A`, `φ : A ⟶ B`) is `φ.hom` applied
to the value function of `F`, pointwise.  Pure naturality of
`dualStandardComplexValueEquiv` in the coefficient object. -/
lemma dualStandardComplexValueEquiv_comp_apply (A B : Rep k G) (n : ℕ)
    (F : (dualStandardComplex k G).X n ⟶ A) (φ : A ⟶ B) (c : Fin (n + 1) → G) :
    (dualStandardComplexValueEquiv B n (F ≫ φ) : (Fin (n + 1) → G) → B) c
      = φ.hom ((dualStandardComplexValueEquiv A n F : (Fin (n + 1) → G) → A) c) := by
  change (Linear.homCongr k (dualStandardComplex_xIso k G n) (Iso.refl B) (F ≫ φ)).hom
        (MonoidAlgebra.single c 1)
      = φ.hom ((Linear.homCongr k (dualStandardComplex_xIso k G n) (Iso.refl A) F).hom
        (MonoidAlgebra.single c 1))
  rw [Linear.homCongr_apply, Linear.homCongr_apply]
  simp only [Iso.refl_hom, Category.comp_id]
  rw [← Category.assoc, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]

/-- **Value of the incoming dual differential applied to a value-function cochain.**
For a degree-`(n+1)` value function `y` on `A`, the value function of the composite
`d n (n+1) ≫ (valueEquiv A (n+1)).symm y` is the explicit alternating `insertNth`
sum `c ↦ ∑ p, ∑ h, (-1)^p • y (insertNth p h c)`.  This is the differential-level
companion of `IsCompleteResolutionCocycle.insertNth_sum` (which is the special case
where this value vanishes), proved by the same `dualStandardComplex_xIso_conj_d`
coface computation. -/
lemma dualStandardComplexValueEquiv_d_apply (A : Rep k G) (n : ℕ)
    (y : Rep.EquivariantValueFun A (Fin (n + 2) → G)) (c : Fin (n + 1) → G) :
    (dualStandardComplexValueEquiv A n
        ((dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplexValueEquiv A (n + 1)).symm y)
      : (Fin (n + 1) → G) → A) c
      = ∑ p : Fin (n + 2), ∑ h : G,
          (-1 : k) ^ (p : ℕ) • (y : (Fin (n + 2) → G) → A) (Fin.insertNth p h c) := by
  set g₀ := (Rep.ofMulActionValueEquiv A (Fin (n + 1 + 1) → G)).symm y with hg₀
  have hf : (dualStandardComplexValueEquiv A (n + 1)).symm y
      = (dualStandardComplex_xIso k G (n + 1)).hom ≫ g₀ := by
    rw [dualStandardComplexValueEquiv, LinearEquiv.symm_trans_apply,
      Linear.homCongr_symm_apply]
    simp [hg₀]
  change (Linear.homCongr k (dualStandardComplex_xIso k G n) (Iso.refl A)
        ((dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplexValueEquiv A (n + 1)).symm y)).hom (MonoidAlgebra.single c 1)
      = _
  rw [hf, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  have hcompose : ((dualStandardComplex_xIso k G n).inv ≫
        (dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplex_xIso k G (n + 1)).hom ≫ g₀).hom
        (MonoidAlgebra.single c 1)
      = g₀.hom (((dualStandardComplex_xIso k G n).inv ≫
          (dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplex_xIso k G (n + 1)).hom).hom (MonoidAlgebra.single c 1)) := by
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [hcompose, dualStandardComplex_xIso_conj_d, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  set s : Fin (n + 2) → G := Fin.insertNth p h c with hs_def
  have hs : MonoidAlgebra.single s ((-1 : k) ^ (p : ℕ))
      = (-1 : k) ^ (p : ℕ) • MonoidAlgebra.single s (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hs, map_smul, hg₀, Rep.ofMulActionValueEquiv_symm_hom_single]
section NegDegSeam

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℕ)
  (x : Rep.EquivariantValueFun S.X₃ (Fin (n + 2) → G))

include hS

/-- **Equivariant lift of the representative** (blueprint.tex `foundations:dim-shift`).
Using the set-theoretic section `negSeamSection` of the epi `S.g`, lift the
value function `x` on `S.X₃` to a `G`-equivariant value function on `S.X₂`:
`τ ↦ ρ_{X₂}(τ 0) · σ(x((τ 0)⁻¹ • τ))`.  The `τ 0`-normalisation forces
equivariance (the diagonal `G`-action on `Fin (n+2) → G` is free, with
`(τ 0)⁻¹ • τ` the orbit representative whose `0`-th coordinate is `1`).

This is the general-degree analogue of `negSeamLift`. -/
noncomputable def negDegSeamLift (τ : Fin (n + 2) → G) : S.X₂ :=
  S.X₂.ρ (τ 0)
    (negSeamSection hS ((x : (Fin (n + 2) → G) → S.X₃) ((τ 0)⁻¹ • τ)))

omit [Finite G] [DecidableEq G] in
/-- The lift covers `x`: `S.g (xLift τ) = x τ` (blueprint.tex `foundations:dim-shift`).
Analogue of `negSeamSection_spec`. -/
lemma negDegSeamLift_g (τ : Fin (n + 2) → G) :
    S.g.hom (negDegSeamLift hS n x τ) = (x : (Fin (n + 2) → G) → S.X₃) τ := by
  rw [negDegSeamLift, Rep.hom_comm_apply, negSeamSection_spec,
    show (x : (Fin (n + 2) → G) → S.X₃) ((τ 0)⁻¹ • τ)
        = S.X₃.ρ (τ 0)⁻¹ ((x : (Fin (n + 2) → G) → S.X₃) τ) from x.2 (τ 0)⁻¹ τ,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

omit [Finite G] [DecidableEq G] in
/-- The lift is `G`-equivariant (blueprint.tex `foundations:dim-shift`). -/
lemma negDegSeamLift_equivariant (g : G) (τ : Fin (n + 2) → G) :
    negDegSeamLift hS n x (g • τ) = S.X₂.ρ g (negDegSeamLift hS n x τ) := by
  have h0 : (g • τ) 0 = g * τ 0 := by rw [Pi.smul_apply, smul_eq_mul]
  have hτ : ((g • τ) 0)⁻¹ • (g • τ) = (τ 0)⁻¹ • τ := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    group
  rw [negDegSeamLift, negDegSeamLift, hτ, h0, map_mul, Module.End.mul_apply]

/-- **Value-level seam differential of the lift** (blueprint.tex
`foundations:dim-shift`).  The complete-resolution dual differential applied to
the lifted cochain `xLift`, written in the explicit alternating `insertNth` form
`∑ p, ∑ h, (-1)^p • xLift(insertNth p h c)` (the value-level transpose of the
standard-resolution differential, cf.
`IsCompleteResolutionCocycle.insertNth_sum`).  Analogue of `negSeamNorm`. -/
noncomputable def negDegSeamDiff (c : Fin (n + 1) → G) : S.X₂ :=
  ∑ p : Fin (n + 2), ∑ h : G,
    (-1 : k) ^ (p : ℕ) • negDegSeamLift hS n x (Fin.insertNth p h c)

/-- The seam differential is killed by `S.g` (blueprint.tex `foundations:dim-shift`).
This is the cocycle chase: `S.g` commutes past the lift onto `x`, and the
alternating `insertNth` sum of the cocycle `x` vanishes
(`IsCompleteResolutionCocycle.insertNth_sum`).  Analogue of
`negSeamNorm_g_eq_zero`. -/
lemma negDegSeamDiff_g_eq_zero
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) (c : Fin (n + 1) → G) :
    S.g.hom (negDegSeamDiff hS n x c) = 0 := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  rw [negDegSeamDiff]
  simp_rw [map_sum, map_smul, negDegSeamLift_g]
  exact IsCompleteResolutionCocycle.insertNth_sum S.X₃ (n + 1) x hx c

omit [DecidableEq G] in
/-- The seam differential is `G`-equivariant (blueprint.tex `foundations:dim-shift`). -/
lemma negDegSeamDiff_equivariant (g : G) (c : Fin (n + 1) → G) :
    negDegSeamDiff hS n x (g • c) = S.X₂.ρ g (negDegSeamDiff hS n x c) := by
  rw [negDegSeamDiff, negDegSeamDiff, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_sum]
  have hre : ∀ h : G, negDegSeamLift hS n x (Fin.insertNth p h (g • c))
      = S.X₂.ρ g (negDegSeamLift hS n x (Fin.insertNth p (g⁻¹ * h) c)) := by
    intro h
    rw [← negDegSeamLift_equivariant, smul_insertNth n, mul_inv_cancel_left]
  simp_rw [hre, map_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    (fun h => (-1 : k) ^ (p : ℕ) •
      S.X₂.ρ g (negDegSeamLift hS n x (Fin.insertNth p (g⁻¹ * h) c)))
    (fun h => (-1 : k) ^ (p : ℕ) •
      S.X₂.ρ g (negDegSeamLift hS n x (Fin.insertNth p h c)))
    (fun h => rfl)

/-- **Pull-back of the seam differential along the mono `S.f`** (blueprint.tex
`foundations:dim-shift`).  As `S.g` kills `negDegSeamDiff`, exactness
(`negSeam_exact`) provides a preimage in `S.X₁`.  Analogue of `negSeamPullback`. -/
noncomputable def negDegSeamPullbackFun
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) (c : Fin (n + 1) → G) : S.X₁ :=
  (negSeam_exact hS (negDegSeamDiff_g_eq_zero hS n x hx c)).choose

lemma negDegSeamPullbackFun_spec
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) (c : Fin (n + 1) → G) :
    S.f.hom (negDegSeamPullbackFun hS n x hx c) = negDegSeamDiff hS n x c :=
  (negSeam_exact hS (negDegSeamDiff_g_eq_zero hS n x hx c)).choose_spec

/-- **The seam-shifted complete-resolution value function `x'` on `S.X₁`**
(blueprint.tex `cup:tate-explicit` Prop. 2.14 case `p ≤ -2`;
`foundations:dim-shift`).  The pull-back value function is `G`-equivariant
(injectivity of `S.f` transports `negDegSeamDiff_equivariant`), so it lands in
`Rep.EquivariantValueFun S.X₁ (Fin (n + 1) → G)`.  This is the general-degree
analogue of `negSeamPullback`. -/
noncomputable def negDegSeamPullback
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) :
    Rep.EquivariantValueFun S.X₁ (Fin (n + 1) → G) :=
  ⟨fun c => negDegSeamPullbackFun hS n x hx c, by
    intro g c
    have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
    apply hinj
    rw [negDegSeamPullbackFun_spec, Rep.hom_comm_apply, negDegSeamPullbackFun_spec,
      negDegSeamDiff_equivariant]⟩

/-- `S.f (x' c) = negDegSeamDiff c` (blueprint.tex `foundations:dim-shift`).
Analogue of `negSeamPullback_spec`. -/
lemma negDegSeamPullback_spec
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) (c : Fin (n + 1) → G) :
    S.f.hom ((negDegSeamPullback hS n x hx : (Fin (n + 1) → G) → S.X₁) c)
      = negDegSeamDiff hS n x c :=
  negDegSeamPullbackFun_spec hS n x hx c

/-- `x'` is `G`-equivariant (blueprint.tex `foundations:dim-shift`).  This is the
subtype membership witness of `negDegSeamPullback`, the general-degree analogue of
`negSeamPullback_mem_invariants`. -/
lemma negDegSeamPullback_equivariant
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) (g : G) (c : Fin (n + 1) → G) :
    (negDegSeamPullback hS n x hx : (Fin (n + 1) → G) → S.X₁) (g • c)
      = S.X₁.ρ g ((negDegSeamPullback hS n x hx : (Fin (n + 1) → G) → S.X₁) c) :=
  (negDegSeamPullback hS n x hx).2 g c

/-- **The seam-shifted value function `x'` is a complete-resolution cocycle**
(blueprint.tex `cup:tate-explicit` Prop. 2.14 case `p ≤ -2`; `foundations:dim-shift`).
This is the general-negative-degree analogue of the degree-`-1` diagram chase
(`negSeamPullback_mem_invariants` / `negSeam_pullback_diff_mem_norm_range`):
the equivariant lift `xLift = negDegSeamLift` is a degree-`(n+1)` value function whose
incoming dual differential is exactly the seam value `negDegSeamDiff`
(`dualStandardComplexValueEquiv_d_apply`), and `S.f (x' c) = negDegSeamDiff c`
(`negDegSeamPullback_spec`).  Hence, at the level of cochain morphisms,
`x'.symm ≫ S.f = d n (n+1) ≫ xLift.symm`, so precomposing with the previous
differential and using `d ∘ d = 0` kills `x'.symm` after the mono `S.f`; injectivity
of `S.f` then yields the cocycle condition on `S.X₁`. -/
lemma negDegSeamPullback_isCocycle
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) :
    IsCompleteResolutionCocycle S.X₁ n (negDegSeamPullback hS n x hx) := by
  have : Mono S.f := hS.mono_f
  -- the equivariant lift packaged as a degree-`(n+1)` value function on `S.X₂`
  set xLift : Rep.EquivariantValueFun S.X₂ (Fin (n + 2) → G) :=
    ⟨negDegSeamLift hS n x, fun g τ => negDegSeamLift_equivariant hS n x g τ⟩ with hxLift
  -- key cochain-morphism identity: `x'.symm ≫ S.f = d n (n+1) ≫ xLift.symm`
  have hkey : (dualStandardComplexValueEquiv S.X₁ n).symm (negDegSeamPullback hS n x hx) ≫ S.f
      = (dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplexValueEquiv S.X₂ (n + 1)).symm xLift := by
    apply (dualStandardComplexValueEquiv S.X₂ n).injective
    apply Subtype.ext
    funext c
    rw [dualStandardComplexValueEquiv_comp_apply, LinearEquiv.apply_symm_apply,
      negDegSeamPullback_spec, dualStandardComplexValueEquiv_d_apply]
    rfl
  rw [IsCompleteResolutionCocycle, ← cancel_mono S.f, zero_comp, Category.assoc, hkey,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
end NegDegSeam

set_option backward.isDefEq.respectTransparency false in
/-- **The seam-shifted value function `x' = d* F` on `shiftDown A` is a
complete-resolution cocycle** (blueprint.tex `foundations:dim-shift`;
`cup:tate-explicit` Prop. 2.14, case `p ≤ -2`).  Final piece of the seam-shift
construction `profinite-cup-1-1-1-1-3-2-2-2`.  Here
`x' = dualDiffShiftLift A n x hx` is the `ker ν`-corestriction of the dual
complete-resolution differential `d* F` applied to the equivariant lift
`F = normEquivariantLift A (n+1) x` of the cocycle `x` through `ν = normHom A`.
Since `d* ∘ d* = 0` on the complete standard resolution, `d* x' = 0`, which is
exactly `IsCompleteResolutionCocycle (shiftDown A) n x'`.

The proof mirrors `negDegSeamPullback_isCocycle`: the key cochain-morphism
identity `x'.symm ≫ kernel.ι ν = d n (n+1) ≫ F.symm`
(`kernel_ι_dualDiffShiftLift` + `dualStandardComplexValueEquiv_d_apply`) lets us
precompose with the previous differential and use `d ∘ d = 0`; injectivity
(mono) of `kernel.ι ν = shiftDownShortComplex.f` then yields the cocycle
condition on `shiftDown A`. -/
theorem dualDiffShiftLift_isCocycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    IsCompleteResolutionCocycle (shiftDown A) n (dualDiffShiftLift A n x hx) := by
  have : Mono (Limits.kernel.ι (normHom A)) := inferInstance
  -- Work with the definitional identity `shiftDown A = kernel (normHom A)` so that
  -- the mono `kernel.ι (normHom A)` composes without a semireducible-defeq gap.
  change (dualStandardComplex k G).d ((ComplexShape.up ℕ).prev n) n ≫
      (dualStandardComplexValueEquiv (kernel (normHom A)) n).symm
        (dualDiffShiftLift A n x hx) = 0
  -- key cochain-morphism identity: `x'.symm ≫ kernel.ι ν = d n (n+1) ≫ F.symm`.
  have hkey : (dualStandardComplexValueEquiv (kernel (normHom A)) n).symm
        (dualDiffShiftLift A n x hx) ≫ Limits.kernel.ι (normHom A)
      = (dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplexValueEquiv (ind A) (n + 1)).symm
            (normEquivariantLift A (n + 1) x) := by
    apply (dualStandardComplexValueEquiv (ind A) n).injective
    apply Subtype.ext
    funext c
    rw [dualStandardComplexValueEquiv_comp_apply, LinearEquiv.apply_symm_apply,
      kernel_ι_dualDiffShiftLift, dualStandardComplexValueEquiv_d_apply,
      dualDiffLift_apply]
  apply (cancel_mono (Limits.kernel.ι (normHom A))).mp
  rw [zero_comp, Category.assoc, hkey, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

/-- **Norm-kernel membership of the `n = 0` seam-pullback representative**
(blueprint.tex `foundations:dim-shift`; `cup:tate-explicit` Prop. 2.14, boundary
seam `p = -1`).  The degree-`(-1)` representative
`r = negDegSeamPullback hS 0 x hx (fun _ => 1)` on `S.X_1` lies in the norm kernel
`ker N_G`, i.e. `N_G [r] = 0` in the invariants.

The complete-resolution cocycle condition on `S.X_1` in degree `0` is *vacuous*
(cf. `IsCompleteResolutionCocycle.insertNth_sum`), so this membership does **not**
come from `negDegSeamPullback_isCocycle`.  Instead it is a pure symmetry of the
seam differential.  By injectivity of the mono `S.f` and `negDegSeamPullback_spec`
together with equivariance of the seam differential (`negDegSeamDiff_equivariant`),
the norm sum becomes `sum over sigma of negDegSeamDiff (fun _ => sigma)`.  For
`n = 0` the seam differential is the alternating two-term sum, and
`insertNth 0 h (fun _ => sigma) = insertNth 1 sigma (fun _ => h)`, so after summing
over `sigma` the two sums over `G x G` coincide by `Finset.sum_comm` and cancel.
Consumed by `cup-13-5-2-1-1` and `cup-13-5-2-1-1-3`. -/
-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, p = -1 seam)
lemma negDegSeamPullback_zero_mem_kerN {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (x : Rep.EquivariantValueFun S.X₃ (Fin 2 → G))
    (hx : IsCompleteResolutionCocycle S.X₃ 1 x) :
    (normCoinvariantsToInvariants S.X₁).hom
        (((Rep.coinvariantsMk k G).app S.X₁).hom
          ((negDegSeamPullback hS 0 x hx : (Fin 1 → G) → S.X₁) (fun _ => (1 : G)))) = 0 := by
  have hkey2 : ∀ h σ : G,
      negDegSeamLift hS 0 x (Fin.insertNth 0 h (fun _ => σ))
        = negDegSeamLift hS 0 x (Fin.insertNth 1 σ (fun _ => h)) := by
    intro h σ
    have l0 : (Fin.insertNth 0 h (fun _ => σ) : Fin 2 → G) = ![h, σ] := by
      rw [Fin.insertNth_zero']; funext i; fin_cases i <;> rfl
    have l1 : (Fin.insertNth 1 σ (fun _ => h) : Fin 2 → G) = ![h, σ] := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.insertNth_last']
      funext i; fin_cases i <;> rfl
    rw [l0, l1]
  have hswap :
      (∑ σ : G, ∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 0 h (fun _ => σ)))
        = (∑ σ : G, ∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 1 h (fun _ => σ))) := by
    have e1 :
        (∑ σ : G, ∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 0 h (fun _ => σ)))
          = (∑ σ : G, ∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 1 σ (fun _ => h))) :=
      Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun h _ => hkey2 h σ
    rw [e1, Finset.sum_comm]
  have expand : ∀ σ : G, negDegSeamDiff hS 0 x (fun _ => σ)
      = (∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 0 h (fun _ => σ)))
        - (∑ h : G, negDegSeamLift hS 0 x (Fin.insertNth 1 h (fun _ => σ))) := by
    intro σ
    rw [negDegSeamDiff, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_one_smul]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hcore : ∑ σ : G, negDegSeamDiff hS 0 x (fun _ => σ) = 0 := by
    simp_rw [expand]
    rw [Finset.sum_sub_distrib, hswap, sub_self]
  have hstep : ∀ σ : G,
      S.f.hom (S.X₁.ρ σ ((negDegSeamPullback hS 0 x hx : (Fin 1 → G) → S.X₁) (fun _ => (1 : G))))
        = negDegSeamDiff hS 0 x (fun _ => σ) := by
    intro σ
    rw [Rep.hom_comm_apply, negDegSeamPullback_spec, ← negDegSeamDiff_equivariant]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hsum : ∑ σ : G,
      S.X₁.ρ σ ((negDegSeamPullback hS 0 x hx : (Fin 1 → G) → S.X₁) (fun _ => (1 : G))) = 0 := by
    have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
    apply hinj
    rw [map_sum, map_zero]
    simp_rw [hstep]
    exact hcore
  apply Subtype.ext
  rw [← LinearMap.sum_apply] at hsum
  exact hsum

/-! ### Canonical single-coordinate splitting of the section-carrying seam lift

For the defining short complex `shiftDownShortComplex A` (`S.X₂ = Ind_G A`,
`S.g = ν = normHom A`, `S.X₁ = ker ν = shiftDown A`), the *set-theoretic* section
`negSeamSection` inside `negDegSeamLift` is non-linear and non-equivariant, so the
alternating `insertNth` sum `negDegSeamDiff` cannot be discharged by pushing the
cocycle relation `hx` (`insertNth_sum`) through it directly.

The tool below removes that obstruction WITHOUT touching the section: it splits the
section-carrying lift `negDegSeamLift τ` into

  * a **section-independent `ν`-image piece** `Pi.single 1 (x τ)` (a canonical
    coordinate lift of the value `x τ`, whose norm is `x τ` by
    `normHom_hom_single`), plus
  * a **`ker ν` residual** `negDegSeamLift τ - Pi.single 1 (x τ)` (a genuine
    `shiftDown A` element by `negDegSeamLift_sub_single_mem_kerNorm`).

Under the alternating `insertNth` sum the canonical piece collapses to `0` by the
cocycle relation `hx` (`insertNth_sum`), so `negDegSeamDiff` is re-expressed as the
alternating sum of the pure `ker ν` residuals (`negDegSeamDiff_eq_alt_residual`).
This is exactly the `ν`-image ⊕ `ker ν` decomposition needed to pair the seam
differential against a `B`-cocycle in the general-`n` cup descent
(`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`): the section-independent piece is
killed by `hx` and the residual carries the alternating structure for the Leibniz
discharge. -/

section NegDegSeamCanonicalSplit

variable (A : Rep k G) (n : ℕ)
  (x : Rep.EquivariantValueFun A (Fin (n + 2) → G))

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
/-- **Canonical coordinate lift into `Ind_G A`.**  The value `a : A` placed at the
identity coordinate, `σ ↦ if σ = 1 then a else 0`, as an element of
`(shiftDownShortComplex A).X₂ = Ind_G A`.  Its norm is `a`
(`normHom_negSeamCanonSingle`), so it is a section-independent lift of `a` through
`ν = normHom A`. -/
noncomputable def negSeamCanonSingleHom :
    A.V →ₗ[k] (shiftDownShortComplex A).X₂ :=
  LinearMap.single k (fun _ : G => A.V) (1 : G)

@[simp] lemma negSeamCanonSingleHom_apply (a : A.V) :
    negSeamCanonSingleHom A a = Pi.single (1 : G) a := rfl

/-- Abbreviation for the identity-coordinate lift as a bare element. -/
noncomputable def negSeamCanonSingle (a : A.V) :
    (shiftDownShortComplex A).X₂ := negSeamCanonSingleHom A a

lemma normHom_negSeamCanonSingle (a : A.V) :
    (normHom A).hom (negSeamCanonSingle A a) = a := by
  rw [negSeamCanonSingle, negSeamCanonSingleHom_apply, normHom_hom_apply,
    Finset.sum_pi_single', ite_eq_left (Finset.mem_univ (1 : G))]

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
omit [DecidableEq G] in
/-- The canonical `ν`-image piece of the section-carrying lift covers `x τ`:
`ν (negDegSeamLift τ) = x τ` (this is `negDegSeamLift_g` read through the
definitional identity `(shiftDownShortComplex A).g = normHom A`). -/
lemma normHom_negDegSeamLift (τ : Fin (n + 2) → G) :
    (normHom A).hom
        (negDegSeamLift (shiftDownShortComplex_shortExact A) n x τ)
      = (x : (Fin (n + 2) → G) → A) τ :=
  negDegSeamLift_g (shiftDownShortComplex_shortExact A) n x τ

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
omit [DecidableEq G] in
/-- **Explicit induced-action form of the section-carrying lift on a `cons` tuple.**
For `τ = Fin.cons s0 τ'` the seam head is `s0`, the orbit representative is
`Fin.cons 1 (s0⁻¹ • τ')`, and — since `(shiftDownShortComplex A).X₂ = Ind_G A`
with the induced action `((ind A).ρ σ f) t = A.ρ σ (f (σ⁻¹ * t))` (`ind_ρ_apply`)
— the value of `negDegSeamLift (Fin.cons s0 τ')` at the induced coordinate `t` is
the `A.ρ s0`-twist of the section evaluated at the shifted coordinate `s0⁻¹ * t`.
This isolates the (non-linear, non-equivariant) `negSeamSection` as the sole
obstruction in the seam-descent `s`-sum: the section argument
`x (Fin.cons 1 (s0⁻¹ • τ'))` depends on `s0` through the *tuple head*, while the
evaluation coordinate `s0⁻¹ * t` sweeps all of `G` as `s0` ranges — the coupling
that must be undone jointly with the `y`-face collapse in the `p ≤ -2` cup
descent (`negDegSeamDescent_faceSum`). -/
lemma negDegSeamLift_cons_eval (s0 : G) (τ : Fin (n + 1) → G) (t : G) :
    (negDegSeamLift (shiftDownShortComplex_shortExact A) n x
        (Fin.cons s0 τ)) t
      = A.ρ s0
          ((negSeamSection (shiftDownShortComplex_shortExact A)
              ((x : (Fin (n + 2) → G) → A) (Fin.cons (1 : G) (s0⁻¹ • τ))))
            (s0⁻¹ * t)) := by
  have harg : (s0⁻¹ • (Fin.cons s0 τ : Fin (n + 2) → G))
      = Fin.cons (1 : G) (s0⁻¹ • τ) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, inv_mul_cancel]
    | succ j => simp [Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
  unfold negDegSeamLift
  simp only [Fin.cons_zero]
  rw [harg]
  rfl

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
/-- **`ker ν` membership of the seam residual.** The residual
`negDegSeamLift τ - Pi.single 1 (x τ)` lies in `ker ν = shiftDown A`: both
`negDegSeamLift τ` and the canonical coordinate lift `Pi.single 1 (x τ)` have norm
`x τ`, so their difference has norm `0`.  This exposes the section-carrying lift's
non-`ν`-image part as an explicit `shiftDown A` element, independently of the Cup
map and of the (non-linear) section. -/
lemma negDegSeamLift_sub_single_mem_kerNorm (τ : Fin (n + 2) → G) :
    (normHom A).hom
        (negDegSeamLift (shiftDownShortComplex_shortExact A) n x τ
          - negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) τ)) = 0 := by
  have hsub : (normHom A).hom
        (negDegSeamLift (shiftDownShortComplex_shortExact A) n x τ
          - negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) τ))
      = (normHom A).hom (negDegSeamLift (shiftDownShortComplex_shortExact A) n x τ)
          - (normHom A).hom
              (negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) τ)) :=
    map_sub _ _ _
  rw [hsub, normHom_negDegSeamLift, normHom_negSeamCanonSingle, sub_self]

set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
/-- **Section split of the seam differential.**  The alternating `insertNth` sum
`negDegSeamDiff` equals the alternating sum of the pure `ker ν` residuals: the
section-independent canonical pieces `Pi.single 1 (x (insertNth p h c))` cancel
under the signed sum by the complete-resolution cocycle relation `hx`
(`IsCompleteResolutionCocycle.insertNth_sum`, valid since `[NeZero (n + 1)]`).
Hence the seam differential is re-expressed so the surviving section-carrying part
is exactly a `shiftDown A`-valued alternating structure — each summand a `ker ν`
element by `negDegSeamLift_sub_single_mem_kerNorm` — ready for a `B`-cocycle
Leibniz discharge in the general-`n` cup descent. -/
lemma negDegSeamDiff_eq_alt_residual [NeZero (n + 1)]
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    negDegSeamDiff (shiftDownShortComplex_shortExact A) n x c
      = ∑ p : Fin (n + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          (negDegSeamLift (shiftDownShortComplex_shortExact A) n x
              (Fin.insertNth p h c)
            - negSeamCanonSingle A
                ((x : (Fin (n + 2) → G) → A) (Fin.insertNth p h c))) := by
  have key : (∑ p : Fin (n + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
      negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) (Fin.insertNth p h c)))
      = 0 := by
    rw [show (∑ p : Fin (n + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) (Fin.insertNth p h c)))
        = negSeamCanonSingleHom A (∑ p : Fin (n + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          (x : (Fin (n + 2) → G) → A) (Fin.insertNth p h c)) from ?_]
    · rw [IsCompleteResolutionCocycle.insertNth_sum A (n + 1) x hx c, map_zero]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [map_smul, negSeamCanonSingle]
  rw [negDegSeamDiff]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [key, sub_zero]

end NegDegSeamCanonicalSplit

/-! ### Section-FREE (canonical-single) seam lift, differential and pull-back

**Route (i) reformulation of the negative-degree seam descent** (task
`profinite-cup-1-1-1-1-3-2-3-4-1-1-1`; blueprint `cup:tate-explicit` Prop. 2.14,
case `p ≤ -2`; `foundations:dim-shift`).

The general seam construction (`negDegSeamLift`/`negDegSeamDiff`/`negDegSeamPullback`,
above) lifts `x` through an *arbitrary* `Classical.choose` section `negSeamSection`
of the epi `S.g`.  The general-`q` C₂ gate `tasks/sources/ROUTE2-C2-PROBE-qgen.py`
(and the q=0 gate `ROUTE2-C2-PROBE.py`, `FACESUM-REFUTATION.md`) **refuted** the
section-independence of the PP-route descent identity `d^q u == kernel.ι ∘ PP`:
the section-FREE `d^q u` matches only the *canonical* `(v,0)` section
`σ(z) = Pi.single 1 z` (= `negSeamCanonSingle`), while the other admissible
section `(0,v)` gives the NEGATED value.  So `negDegSeamDiff`/`negDegSeamPullback`
as stated (arbitrary section) cannot appear on the RHS of a pointwise identity
with a section-free LHS.

The fix is to run the *same* `τ 0`-normalised lift construction, but with the
fixed canonical single section `negSeamCanonSingle A` in place of the arbitrary
`negSeamSection`.  The stated "tension" — that a canonical single lift is not
equivariant — does NOT arise: equivariance of the `τ 0`-normalised lift comes
from the normalisation, not from any property of the underlying section
(`negDegSeamLift_equivariant`'s proof never touches the section).  This is
confirmed in-model (script block `(a)` of the route-(i) check): the canonical
lift is `G`-equivariant, its seam differential is killed by `normHom`, and it
covers `x` — all section-free.  The resulting `negDegSeamPullbackCanon` is the
section-FREE replacement to feed the PP cocycle in the corrected crux + DESCENT.
-/

section NegDegSeamCanon

variable (A : Rep k G) (n : ℕ)
  (x : Rep.EquivariantValueFun A (Fin (n + 2) → G))

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
-- Route (i): profinite-cup-1-1-1-1-3-2-3-4-1-1-1 (C2 gate refutes arbitrary section)
/-- **Canonical (section-FREE) equivariant lift of the representative.**
The `negDegSeamLift` construction run with the *fixed canonical single* section
`negSeamCanonSingle A` (= `Pi.single 1 (·)`) in place of the arbitrary
`negSeamSection`: `τ ↦ ρ_{Ind_G A}(τ 0) · (negSeamCanonSingle A) (x ((τ 0)⁻¹ • τ))`.
Manifestly section-free.  It is still `G`-equivariant
(`negDegSeamLiftCanon_equivariant`) — the equivariance comes from the
`τ 0`-normalisation, not the section — and covers `x`
(`normHom_negDegSeamLiftCanon`). -/
noncomputable def negDegSeamLiftCanon (τ : Fin (n + 2) → G) : (ind A) :=
  (ind A).ρ (τ 0)
    (negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) ((τ 0)⁻¹ • τ)))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical lift covers `x`: `ν (negDegSeamLiftCanon τ) = x τ`.
Analogue of `normHom_negDegSeamLift`, section-free (via `normHom_negSeamCanonSingle`). -/
lemma normHom_negDegSeamLiftCanon (τ : Fin (n + 2) → G) :
    (normHom A).hom (negDegSeamLiftCanon A n x τ)
      = (x : (Fin (n + 2) → G) → A) τ := by
  rw [negDegSeamLiftCanon, Rep.hom_comm_apply, normHom_negSeamCanonSingle,
    show (x : (Fin (n + 2) → G) → A) ((τ 0)⁻¹ • τ)
        = A.ρ (τ 0)⁻¹ ((x : (Fin (n + 2) → G) → A) τ) from x.2 (τ 0)⁻¹ τ,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical lift is `G`-equivariant.  Same proof as
`negDegSeamLift_equivariant`: the `τ 0`-normalisation carries the equivariance,
independently of the (here canonical) section. -/
lemma negDegSeamLiftCanon_equivariant (g : G) (τ : Fin (n + 2) → G) :
    negDegSeamLiftCanon A n x (g • τ)
      = (ind A).ρ g (negDegSeamLiftCanon A n x τ) := by
  have h0 : (g • τ) 0 = g * τ 0 := by rw [Pi.smul_apply, smul_eq_mul]
  have hτ : ((g • τ) 0)⁻¹ • (g • τ) = (τ 0)⁻¹ • τ := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    group
  rw [negDegSeamLiftCanon, negDegSeamLiftCanon, hτ, h0, map_mul, Module.End.mul_apply]

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
/-- **Canonical (section-FREE) seam differential.**  The alternating `insertNth`
sum of the canonical lift.  Analogue of `negDegSeamDiff`, section-free. -/
noncomputable def negDegSeamDiffCanon (c : Fin (n + 1) → G) : (ind A) :=
  ∑ p : Fin (n + 2), ∑ h : G,
    (-1 : k) ^ (p : ℕ) • negDegSeamLiftCanon A n x (Fin.insertNth p h c)

/-- The canonical seam differential is killed by `ν = normHom A`
(the complete-resolution cocycle relation `hx`, `insertNth_sum`).  Analogue of
`negDegSeamDiff_g_eq_zero`, section-free. -/
lemma negDegSeamDiffCanon_normHom_eq_zero
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (normHom A).hom (negDegSeamDiffCanon A n x c) = 0 := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  rw [negDegSeamDiffCanon]
  simp_rw [map_sum, map_smul, normHom_negDegSeamLiftCanon]
  exact IsCompleteResolutionCocycle.insertNth_sum A (n + 1) x hx c

/-- The canonical seam differential is `G`-equivariant.  Analogue of
`negDegSeamDiff_equivariant`. -/
lemma negDegSeamDiffCanon_equivariant (g : G) (c : Fin (n + 1) → G) :
    negDegSeamDiffCanon A n x (g • c)
      = (ind A).ρ g (negDegSeamDiffCanon A n x c) := by
  rw [negDegSeamDiffCanon, negDegSeamDiffCanon, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_sum]
  have hre : ∀ h : G, negDegSeamLiftCanon A n x (Fin.insertNth p h (g • c))
      = (ind A).ρ g
          (negDegSeamLiftCanon A n x (Fin.insertNth p (g⁻¹ * h) c)) := by
    intro h
    rw [← negDegSeamLiftCanon_equivariant, smul_insertNth n, mul_inv_cancel_left]
  simp_rw [hre, map_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    (fun h => (-1 : k) ^ (p : ℕ) •
      (ind A).ρ g
        (negDegSeamLiftCanon A n x (Fin.insertNth p (g⁻¹ * h) c)))
    (fun h => (-1 : k) ^ (p : ℕ) •
      (ind A).ρ g
        (negDegSeamLiftCanon A n x (Fin.insertNth p h c)))
    (fun h => rfl)

-- blueprint.tex foundations:dim-shift ; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
/-- **Pull-back of the canonical seam differential along the mono `kernel.ι`.**
As `ν` kills `negDegSeamDiffCanon`, exactness (`negSeam_exact`) provides a
preimage in `shiftDown A`.  Analogue of `negDegSeamPullbackFun`, section-free. -/
noncomputable def negDegSeamPullbackCanonFun
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (shiftDownShortComplex A).X₁ :=
  (negSeam_exact (shiftDownShortComplex_shortExact A)
    (negDegSeamDiffCanon_normHom_eq_zero A n x hx c)).choose

lemma negDegSeamPullbackCanonFun_spec
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (shiftDownShortComplex A).f.hom (negDegSeamPullbackCanonFun A n x hx c)
      = negDegSeamDiffCanon A n x c :=
  (negSeam_exact (shiftDownShortComplex_shortExact A)
    (negDegSeamDiffCanon_normHom_eq_zero A n x hx c)).choose_spec

/-- **The section-FREE seam-shifted value function `x'` on `shiftDown A`.**
The canonical (route (i)) replacement for `negDegSeamPullback`: the pull-back
value function is `G`-equivariant (injectivity of the mono transports
`negDegSeamDiffCanon_equivariant`).  Analogue of `negDegSeamPullback`. -/
noncomputable def negDegSeamPullbackCanon
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    Rep.EquivariantValueFun (shiftDownShortComplex A).X₁ (Fin (n + 1) → G) :=
  ⟨fun c => negDegSeamPullbackCanonFun A n x hx c, by
    intro g c
    have hinj : Function.Injective (shiftDownShortComplex A).f.hom :=
      (Rep.mono_iff_injective _).1 (shiftDownShortComplex_shortExact A).mono_f
    apply hinj
    rw [negDegSeamPullbackCanonFun_spec, Rep.hom_comm_apply,
      negDegSeamPullbackCanonFun_spec, negDegSeamDiffCanon_equivariant]
    rfl⟩

/-- `kernel.ι (x' c) = negDegSeamDiffCanon c`.  Analogue of
`negDegSeamPullback_spec`, section-free. -/
lemma negDegSeamPullbackCanon_spec
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (shiftDownShortComplex A).f.hom
        ((negDegSeamPullbackCanon A n x hx : (Fin (n + 1) → G) → (shiftDownShortComplex A).X₁) c)
      = negDegSeamDiffCanon A n x c :=
  negDegSeamPullbackCanonFun_spec A n x hx c

-- blueprint.tex cup:tate-explicit Prop. 2.14 case p ≤ -2 ; foundations:dim-shift
-- Route (i): profinite-cup-1-1-1-1-3-2-3-4-1-1-1-1 (section-FREE canonical pullback).
/-- **The canonical seam-shifted value function `x'` is a complete-resolution
cocycle** (section-FREE analogue of `negDegSeamPullback_isCocycle`).  The
equivariant lift `negDegSeamLiftCanon` is a degree-`(n+1)` value function whose
incoming dual differential is exactly `negDegSeamDiffCanon`
(`dualStandardComplexValueEquiv_d_apply`), and
`(shiftDownShortComplex A).f (x' c) = negDegSeamDiffCanon c`
(`negDegSeamPullbackCanon_spec`).  Same cochain-morphism / `d ∘ d = 0` chase as
`negDegSeamPullback_isCocycle`; needed to feed the corrected PP cup cochain a
cocycle representative in `CFT/Cup/TateExplicit.lean`. -/
lemma negDegSeamPullbackCanon_isCocycle
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    IsCompleteResolutionCocycle (shiftDownShortComplex A).X₁ n
      (negDegSeamPullbackCanon A n x hx) := by
  have : Mono (shiftDownShortComplex A).f := (shiftDownShortComplex_shortExact A).mono_f
  set xLift : Rep.EquivariantValueFun (shiftDownShortComplex A).X₂ (Fin (n + 2) → G) :=
    ⟨negDegSeamLiftCanon A n x, fun g τ => negDegSeamLiftCanon_equivariant A n x g τ⟩
    with hxLift
  have hkey : (dualStandardComplexValueEquiv (shiftDownShortComplex A).X₁ n).symm
        (negDegSeamPullbackCanon A n x hx) ≫ (shiftDownShortComplex A).f
      = (dualStandardComplex k G).d n (n + 1) ≫
          (dualStandardComplexValueEquiv (shiftDownShortComplex A).X₂ (n + 1)).symm xLift := by
    apply (dualStandardComplexValueEquiv (shiftDownShortComplex A).X₂ n).injective
    apply Subtype.ext
    funext c
    rw [dualStandardComplexValueEquiv_comp_apply, LinearEquiv.apply_symm_apply,
      negDegSeamPullbackCanon_spec, dualStandardComplexValueEquiv_d_apply]
    rfl
  rw [IsCompleteResolutionCocycle, ← cancel_mono (shiftDownShortComplex A).f, zero_comp,
    Category.assoc, hkey, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]

end NegDegSeamCanon

end CFT.Foundations
