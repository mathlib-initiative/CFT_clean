/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Filtration

/-!
# Krull `p`-divisibility ⇒ membership for finitely generated `ℤ_[p]`-modules

This is a self-contained, purely module-theoretic helper used by the degree-0
seam `p`-adic generator absorption argument (parent task
`profinite-cohom-16-5-3-2-2-1-1-2-2`, step 4). It carries **no** class-field-theory
content.

The statement is the Krull-intersection consequence for the complete local
Noetherian (in fact discrete valuation) ring `ℤ_[p]` with maximal ideal `(p)`:

> for a finitely generated `ℤ_[p]`-module `M`, a submodule `R`, and `w : M`,
> if the image of `w` in `M / R` is `p`-divisible to all orders — i.e.
> `w ∈ R ⊔ (p)ⁿ • ⊤` for every `n` — then `w ∈ R`.

## Phrasing note (faithfulness)

The parent task's informal shorthand writes the hypothesis as "`∀ n, pⁿ • w ∈ R`".
Read literally over `n : ℕ` that shorthand is degenerate (`n = 0` gives `w ∈ R`
outright) and, for `n ≥ 1`, is simply *false* (take `M = ZMod p`, `R = ⊥`,
`w = 1`: then `p • w = 0 ∈ R` yet `w ∉ R`). The mathematically correct content —
and the one the parent's own proof route describes ("the image `w̄` of `w` in
`M/R` lies in `pⁿ(M/R)` for all `n`, hence in the intersection `⋂ₙ pⁿ(M/R) = 0`")
— is the statement below, where the hypothesis is that `w` lies in
`R + (p)ⁿ • M` for every `n`. That is exactly `w̄ ∈ (p)ⁿ • (M/R)`, and Krull's
intersection theorem for the Noetherian local ring `ℤ_[p]` gives
`⋂ₙ (p)ⁿ • (M/R) = ⊥`.
-/

@[expose] public section

namespace ContinuousCohomology

variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]

/-- The ideal `(p) ⊆ ℤ_[p]` is proper, since `p` is not a unit. -/
theorem span_p_ne_top : (Ideal.span {(p : ℤ_[p])}) ≠ ⊤ := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top

/-- **Krull `p`-divisibility ⇒ membership.**  For a finitely generated
`ℤ_[p]`-module `M`, a submodule `R`, and `w : M`, if `w` lies in `R + (p)ⁿ • M`
for every `n` (equivalently, the image of `w` in `M / R` is divisible by every
power of `p`), then `w ∈ R`.

This is Krull's intersection theorem for the complete local Noetherian ring
`ℤ_[p]` applied to the finitely generated quotient module `M / R`. -/
-- blueprint.tex profinite-cohom:topology (step 4 of the seam p-adic absorption);
-- pure module theory, no blueprint node of its own.
theorem padic_krull_mem (R : Submodule ℤ_[p] M) (w : M)
    (h : ∀ n : ℕ, w ∈ R ⊔ (Ideal.span {(p : ℤ_[p])}) ^ n • (⊤ : Submodule ℤ_[p] M)) :
    w ∈ R := by
  set I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])} with hI
  -- Work in the finitely generated quotient `N = M / R`.
  set f := R.mkQ with hf
  -- Krull's intersection theorem for the Noetherian local ring `ℤ_[p]`:
  -- `⨅ n, Iⁿ • ⊤ = ⊥` in `M / R`.
  have hkrull : (⨅ n : ℕ, I ^ n • (⊤ : Submodule ℤ_[p] (M ⧸ R))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := I) (M := M ⧸ R)
      (by rw [hI]; exact span_p_ne_top)
  -- The image of `w` in `M / R` lies in every `Iⁿ • ⊤`, hence in the bottom.
  have hmem : f w ∈ (⨅ n : ℕ, I ^ n • (⊤ : Submodule ℤ_[p] (M ⧸ R))) := by
    rw [Submodule.mem_iInf]
    intro n
    -- `w ∈ R ⊔ Iⁿ • ⊤`, and applying `f = mkQ` kills the `R` part.
    have hw := h n
    have := Submodule.mem_map_of_mem (f := f) hw
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      Submodule.range_mkQ, R.mkQ_map_self, bot_sup_eq] at this
    exact this
  rw [hkrull, Submodule.mem_bot] at hmem
  -- `mkQ w = 0` means `w ∈ R`.
  rwa [hf, R.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem

/-- **Krull vanishing for a finitely generated `ℤ_[p]`-module.** If `x : M` is
`pⁿ`-divisible for *every* `n` (there is `w` with `x = pⁿ • w`), then `x = 0`.

This is the `R = ⊥` specialisation of `padic_krull_mem`: the divisibility
hypothesis places `x` in `(p)ⁿ • ⊤` for every `n`, and Krull's intersection
theorem for `ℤ_[p]` forces the intersection to be `⊥`. It is the abstract,
carrier-independent form of the "finiteness + Krull vanishing" content: any
finite `ℤ_[p]`-module (in particular a finite abelian `p`-group base-changed to
`ℤ_[p]`) in which a class is `pⁿ`-divisible to all orders must contain that
class as `0`. -/
-- blueprint.tex profinite-cohom:topology (Krull vanishing step); pure module theory.
theorem padic_eq_zero_of_forall_pow_dvd (x : M)
    (h : ∀ n : ℕ, ∃ w : M, x = (p : ℤ_[p]) ^ n • w) : x = 0 := by
  have hx : x ∈ (⊥ : Submodule ℤ_[p] M) := by
    apply padic_krull_mem ⊥ x
    intro n
    obtain ⟨w, hw⟩ := h n
    rw [bot_sup_eq, Ideal.span_singleton_pow, hw]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rwa [Submodule.mem_bot] at hx

end ContinuousCohomology
