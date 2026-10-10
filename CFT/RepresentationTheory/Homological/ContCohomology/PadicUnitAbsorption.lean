/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# p-adic unit absorption for the seam generator absorption

This is a self-contained, purely ring/module-theoretic helper for step 3 of the
seam `p`-adic generator absorption (blueprint node `profinite-cohom:topology`,
parent task `profinite-cohom-16-5-3-2-2-1-1-2-2`).

The point is that in `ℤ_[p]` any natural number `m` coprime to `p` is a *unit*,
so a factor of `m` in a scalar acting on a `ℤ_[p]`-submodule can be cancelled.
Concretely, if `N = p ^ n * m` with `p ∤ m` and `(N : ℤ_[p]) • x` lies in a
`ℤ_[p]`-submodule `R`, then already `(p : ℤ_[p]) ^ n • x ∈ R`: the residual
`p`-power part is exactly what survives after absorbing the `p`-coprime unit.

## Main results

* `ContinuousCohomology.isUnit_natCast_of_not_dvd` — for `p` prime and
  `¬ p ∣ m`, the image `(m : ℤ_[p])` is a unit.
* `ContinuousCohomology.padicPow_smul_mem_of_mul_smul_mem` — the absorption
  consequence used by the parent.
-/

@[expose] public section

namespace ContinuousCohomology

variable {p : ℕ} [hp : Fact p.Prime]

/-- **p-adic unit absorption (a).** For a prime `p` and a natural number `m` not
divisible by `p`, the image of `m` in the ring of `p`-adic integers `ℤ_[p]` is a
unit. This is the statement `(m : ℤ_[p])` is a unit iff `‖(m : ℤ_[p])‖ = 1` iff
`p.Coprime m` (`PadicInt.isUnit_iff`, `PadicInt.norm_natCast_eq_one_iff`). -/
theorem isUnit_natCast_of_not_dvd {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit ((m : ℤ_[p])) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hp.out.coprime_iff_not_dvd.2 hm

/-- **p-adic unit absorption (b).** Let `R` be a `ℤ_[p]`-submodule of `M`, let
`x : M`, and let `n m : ℕ` with `p ∤ m`. If `((p ^ n * m : ℕ) : ℤ_[p]) • x ∈ R`,
then `(p : ℤ_[p]) ^ n • x ∈ R`.

The `p`-coprime factor `m` is a unit in `ℤ_[p]` (by
`isUnit_natCast_of_not_dvd`), so multiplying the hypothesis by its inverse (which
keeps us inside the submodule `R`) cancels it and leaves the pure `p`-power part.
This is the shape consumed by the parent absorption lemma, which supplies
`N = [U₀ : V] = p ^ n * m` with its `p ∤ m` witness. -/
theorem padicPow_smul_mem_of_mul_smul_mem {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (R : Submodule ℤ_[p] M) (x : M) (n m : ℕ) (hm : ¬ p ∣ m)
    (hmem : ((p ^ n * m : ℕ) : ℤ_[p]) • x ∈ R) :
    (p : ℤ_[p]) ^ n • x ∈ R := by
  -- Rewrite the natural-number scalar as `m * p ^ n` in `ℤ_[p]`.
  have hcast : ((p ^ n * m : ℕ) : ℤ_[p])
      = (m : ℤ_[p]) * (p : ℤ_[p]) ^ n := by push_cast; ring
  rw [hcast, mul_smul] at hmem
  -- `m` is a unit; call its inverse `↑u⁻¹`.
  obtain ⟨u, hu⟩ := isUnit_natCast_of_not_dvd (p := p) hm
  -- Scale the membership by `↑u⁻¹`; this stays inside the submodule.
  have hmem' : (↑u⁻¹ : ℤ_[p]) • ((m : ℤ_[p]) • (p : ℤ_[p]) ^ n • x) ∈ R :=
    R.smul_mem _ hmem
  rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at hmem'

end ContinuousCohomology
