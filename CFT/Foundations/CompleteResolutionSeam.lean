/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import CFT.Foundations.ChainComplexConnect
import CFT.Foundations.DualStandardComplex
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Foundations: the norm seam of the complete standard resolution

blueprint.tex `foundations:tate-def` (Def. 1.11) and `foundations:restr-complete`
(Lemma 1.19).

The complete standard resolution `X_•(H)` glues its *positive* half
`Rep.standardComplex k H : ChainComplex (Rep k H) ℕ` to its *negative* (dual)
half `CFT.Foundations.dualStandardComplex k H : CochainComplex (Rep k H) ℕ`
across the **seam**

  `∂₀ : X₀ ─ε→ k ─μ→ X₋₁ = Hom_k(X₀, k)`,

where `ε` is the augmentation `X₀ = k[H] → k` (sum of coefficients) and `μ = ε^*`
is the coaugmentation, the `k`-linear transpose of `ε` (the image of `1 ∈ k =
Hom_k(k,k)` under `Hom_k(ε, k)`).  The negative half `dualStandardComplex k H` is
the `k`-linear dual `Hom_k(-, k)` of the positive half (with contragredient
action), which is again a complex of free `k[H]`-modules for finite `H`, so the
spliced two-sided complex `... → X₁ → X₀ →ᵉ k →ᵉ* X₀^* → X₁^* → ...` is Tate's
complete standard resolution.  (The `H`-norm reappears automatically as `∂₀`,
the composite of `ε` with its transpose.)

This module builds that seam datum as a term of `ChainComplex.ConnectData`
(from `CFT/Foundations/ChainComplexConnect.lean`), which is the last ingredient
missing before the two halves can be glued into the two-sided `ℤ`-indexed
complete standard resolution.

## Construction of the coaugmentation `μ`

The `k`-linear dual `X₋₁ = (ihom X₀).obj k` is an internal-hom object of the
monoidal-closed category `Rep k H`.  Rather than exhibit `μ` by hand as a map
into an internal hom (and then wrestle with `MonoidalClosed.pre` at the level of
linear maps to check the seam relations), we build it by **currying** the honest
tensor-level map

  `φ : X₀ ⊗ k ─(ε ▷ k)→ k ⊗ k ─λ→ k`,

i.e. `μ = MonoidalClosed.curry φ = ε^*`.  This factorisation through the
augmentation `ε` makes both seam-vanishing conditions fall out of `d ∘ ε = 0`
(`Rep.standardComplex.d_comp_ε`) together with the adjunction identity
`MonoidalClosed.uncurry_pre_app`, with no linear-map computation.

## Main definitions

* `CFT.Foundations.completeAugmentation k H` — the augmentation `ε : X₀ ⟶ k`.
* `CFT.Foundations.completeCoseam k H` — the coaugmentation `μ = ε^* : k ⟶ X₋₁`.
* `CFT.Foundations.completeSeamTensor k H` — the tensor-level seam `(ε ▷ k) ≫ λ`.
* `CFT.Foundations.completeSeam k H` — the seam `∂₀ = ε ≫ μ : X₀ ⟶ X₋₁`.
* `CFT.Foundations.completeStandardComplexConnectData k H` — the packaged
  `ChainComplex.ConnectData (Rep.standardComplex k H) (dualStandardComplex k H)`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

universe u

namespace CFT.Foundations

open Rep

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Fintype H]

/-- The **augmentation** `ε : X₀ ⟶ k` of the standard resolution.  This reuses
`Rep.standardComplex.ε k H`, whose source `k[H¹]` is definitionally the degree-`0`
term `X₀` (as witnessed by `Rep.standardComplex.xIso 0 = Iso.refl`).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- augmentation is literally `Rep.standardComplex.ε k H`.  Tagged by task port-foundations-l04-1
-- (verdict: dashboard/definitions/CFT.Foundations.completeAugmentation.json).
@[implicit_reducible]
noncomputable def completeAugmentation :
    (Rep.standardComplex k H).X 0 ⟶ Rep.trivial k H k :=
  Rep.standardComplex.ε k H

omit [Fintype H] in
/-- `∂₁ ≫ ε = 0`: the augmentation kills the image of the first differential.
This is exactly `Rep.standardComplex.d_comp_ε`. -/
lemma standardComplex_d_comp_completeAugmentation :
    (Rep.standardComplex k H).d 1 0 ≫ completeAugmentation k H = 0 :=
  Rep.standardComplex.d_comp_ε k H

/-- The tensor-level seam map `φ : X₀ ⊗ k ⟶ k`, factored through the
augmentation `ε` and the left unitor: `φ = (ε ▷ k) ≫ λ`.  Currying `φ` gives the
coaugmentation `μ = ε^* : k ⟶ Hom_k(X₀, k)`, the `k`-linear transpose of the
augmentation, sending `1 ↦ ε`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper,
-- the composite `(ε ▷ k) ≫ λ_` of two known maps (task port-slab-02-fix-3;
-- verdict: dashboard/definitions/CFT.Foundations.completeSeamTensor.json).
@[implicit_reducible]
noncomputable def completeSeamTensor :
    (Rep.standardComplex k H).X 0 ⊗ Rep.trivial k H k ⟶ Rep.trivial k H k :=
  (completeAugmentation k H ▷ Rep.trivial k H k) ≫
    (λ_ (Rep.trivial k H k)).hom

/-- The **coaugmentation** `μ : k ⟶ X₋₁ = Hom_k(X₀, k)`, obtained by currying the
tensor-level seam map `completeSeamTensor`.  This is the `k`-linear transpose
`ε^*` of the augmentation `ε : X₀ ⟶ k` (image of `1 ∈ k = Hom_k(k,k)`), the
genuine coaugmentation of the (negative half of the) complete standard
resolution `... → X₁ → X₀ →ᵉ k →ᵉ* X₀^* → X₁^* → ...`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper,
-- `MonoidalClosed.curry` of the known map `completeSeamTensor` (task port-slab-02-fix-3;
-- verdict: dashboard/definitions/CFT.Foundations.completeCoseam.json).
@[implicit_reducible]
noncomputable def completeCoseam :
    Rep.trivial k H k ⟶ (ihom ((Rep.standardComplex k H).X 0)).obj (Rep.trivial k H k) :=
  MonoidalClosed.curry (completeSeamTensor k H)

/-- The **norm seam** `∂₀ = ε ≫ μ : X₀ ⟶ X₋₁` linking the positive chain part to
the negative (dual) cochain part of the complete standard resolution.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper,
-- the composite `ε ≫ μ` of two known maps (task port-slab-02-fix-3;
-- verdict: dashboard/definitions/CFT.Foundations.completeSeam.json).
@[implicit_reducible]
noncomputable def completeSeam :
    (Rep.standardComplex k H).X 0 ⟶ (dualStandardComplex k H).X 0 :=
  completeAugmentation k H ≫ completeCoseam k H

set_option backward.isDefEq.respectTransparency false in
omit [Fintype H] in
/-- **Seam-vanishing condition 1**: `∂₁ ≫ ∂₀ = 0`.  Immediate from `∂₁ ≫ ε = 0`. -/
lemma standardComplex_d_comp_completeSeam :
    (Rep.standardComplex k H).d 1 0 ≫ completeSeam k H = 0 := by
  rw [completeSeam, ← Category.assoc, standardComplex_d_comp_completeAugmentation,
    zero_comp]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype H] in
/-- **Seam-vanishing condition 2**: `∂₀ ≫ ∂₋₁ = 0`, where `∂₋₁ = (dualStandardComplex).d 0 1`
is the `k[H]`-transpose of `∂₁`.  Since `μ` is curried from a map factoring
through `ε`, `μ ≫ pre ∂₁ = 0` by `MonoidalClosed.uncurry_pre_app`,
`uncurry_curry` and `∂₁ ≫ ε = 0`. -/
lemma completeSeam_comp_dual_d :
    completeSeam k H ≫ (dualStandardComplex k H).d 0 1 = 0 := by
  have key : completeCoseam k H ≫
      (MonoidalClosed.pre ((Rep.standardComplex k H).d 1 0)).app (Rep.trivial k H k) = 0 := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app, completeCoseam, MonoidalClosed.uncurry_curry,
      completeSeamTensor, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      standardComplex_d_comp_completeAugmentation,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
    simp [MonoidalClosed.uncurry_eq]
  rw [completeSeam, Category.assoc]
  change completeAugmentation k H ≫ completeCoseam k H ≫
      (MonoidalClosed.pre ((Rep.standardComplex k H).d 1 0)).app (Rep.trivial k H k) = 0
  rw [key, comp_zero]

/-! ## `single`-level characterization of the norm seam

The following lemmas compute the coaugmentation `μ` and the norm seam `∂₀ = ε ≫ μ`
explicitly on the standard basis, unfolding `MonoidalClosed.curry`.  The upshot
(`completeSeam_hom_single`) is that `∂₀(single g a)` is the dual functional
`a · ε ∈ Hom_k(X₀, k)`, i.e. `a` times the augmentation (sum-of-coordinates)
covector.  This isolates the curry-unfolding step so downstream assemblies can
rewrite rather than fight `MonoidalClosed.curry`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/

omit [Fintype H] in
/-- The tensor-level seam map on a pure tensor: `φ(y ⊗ a) = ε(y) · a`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma completeSeamTensor_hom_tmul
    (y : (Rep.standardComplex k H).X 0) (a : k) :
    (completeSeamTensor k H).hom.toLinearMap (y ⊗ₜ[k] a)
      = (completeAugmentation k H).hom.toLinearMap y * a := by
  simp only [completeSeamTensor, completeAugmentation, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Rep.hom_hom_leftUnitor, MonoidalCategory.whiskerRight,
    Representation.IntertwiningMap.coe_toLinearMap]
  rfl

omit [Fintype H] in
/-- **The coaugmentation on a scalar `c` is `c · ε`.**  `μ(c) ∈ Hom_k(X₀, k)` is
the functional `v ↦ c · ε(v)`, i.e. `c` times the augmentation covector
`ε = ∑_s δ_s` (sum of coordinates).  This is the curry-unfolding of
`μ = MonoidalClosed.curry ((ε ▷ k) ≫ λ)`. -/
lemma completeCoseam_hom_smul_augmentation (c : k) :
    (completeCoseam k H).hom.toLinearMap c
      = c • (completeAugmentation k H).hom.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← completeSeamTensor_hom_tmul]
  -- Curry-unfolding: `μ(c)(x) = φ(x ⊗ c)` for `φ = completeSeamTensor`.
  rw [completeCoseam, MonoidalClosed.curry, Rep.homEquiv_def]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [Fintype H] in
/-- **`single`-level characterization of the norm seam.**  For `g : Fin 1 → H`
and `a : k`, the norm seam `∂₀ = ε ≫ μ` sends the basis vector `single g a` to
the dual functional `a · ε ∈ Hom_k(X₀, k)`, where `ε` is the augmentation
(sum-of-coordinates) covector `(completeAugmentation k H).hom.toLinearMap`.

Mathematically: `ε(single g a) = a`, so `∂₀(single g a) = μ(a) = a · ε`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma completeSeam_hom_single (g : Fin 1 → H) (a : k) :
    (completeSeam k H).hom.toLinearMap (MonoidAlgebra.single g a)
      = a • (completeAugmentation k H).hom.toLinearMap := by
  rw [completeSeam, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply]
  have haug : (completeAugmentation k H).hom.toLinearMap (MonoidAlgebra.single g a) = a := by
    simp only [completeAugmentation]
    change Finsupp.linearCombination k (fun _ => (1 : k))
      ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single g a)) = a
    simp [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  rw [haug]
  exact completeCoseam_hom_smul_augmentation k H a

/-- The **norm seam datum** gluing the positive half `Rep.standardComplex k H`
(a `ChainComplex`) to the negative half `dualStandardComplex k H` (a
`CochainComplex`) into a two-sided `ℤ`-indexed complex, via the seam
`∂₀ = ε ≫ μ` (the `H`-norm) with its two vanishing conditions.

blueprint.tex `foundations:tate-def` (Def. 1.11) and `foundations:restr-complete`
(Lemma 1.19). -/
noncomputable def completeStandardComplexConnectData :
    ChainComplex.ConnectData (Rep.standardComplex k H) (dualStandardComplex k H) where
  d₀ := completeSeam k H
  comp_d₀ := standardComplex_d_comp_completeSeam k H
  d₀_comp := completeSeam_comp_dual_d k H

-- Transparent wrapper (a `ChainComplex.ConnectData` literal of the known seam `completeSeam`
-- and its two vanishing proofs), so `completeStandardComplex` unfolds to known data.
attribute [implicit_reducible] completeStandardComplexConnectData

end CFT.Foundations
