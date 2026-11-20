/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult


/-!
# Deep-layer norm lift for the seam `p`-adic generator absorption (steps 1–2)

This module supplies steps 1–2 of the seam `p`-adic generator absorption
(task `profinite-cohom-16-5-3-2-2-1-1-2-2`, child `-3`): the *integral*
(pre-`⊗ ℤ_p`) norm-lift core.

Given a short exact sequence `S : ShortComplex (Rep ℤ G)` with an open normal
`U₀` fixing all three terms, a prime `p`, and the profinite depth hypothesis
`hp : ∀ n, ∃ V, pⁿ ∣ #(G/V)`, we show: for every invariant `z : (S.X₃)ᴳ` and
every `n`, there is an open normal `V ≤ U₀` and an invariant `w : (S.X₂)ᴳ` with

* `pⁿ ∣ [U₀:V] = (V.subgroupOf U₀).index`, and
* `g^G(w) = [U₀:V] • N_{G/U₀} z`   (as underlying vectors in `S.X₃`),

where `N_{G/U₀} z = ∑_{σ ∈ G/U₀} S.X₃.ρ σ.out z`.

## Proof route

1. `z = S.g y` for some `y : S.X₂` (`S.g` is epi, `Rep.epi_iff_surjective`).
   Since `U₀` fixes all of `S.X₂` and `V ≤ U₀`, the chosen `y` is automatically
   `V`-fixed — no separate stabiliser argument is needed here.
2. Choose an `hp`-witness `W` deep enough that `pⁿ⁺ᴺ ∣ #(G/W)` where
   `N = v_p([G:U₀])`; put `V := W ⊓ U₀`. Then `[G:V] = [U₀:V]·[G:U₀]` and
   `#(G/W) ∣ #(G/V)` (index multiplicativity / monotonicity), and a
   `p`-valuation argument extracts `pⁿ ∣ [U₀:V]`.
3. `w := N_{G/V} y ∈ (S.X₂)ᴳ` (genuine norm; `y` is `V`-fixed). By
   `G`-equivariance of `S.g`, `g^G(N_{G/V} y) = N_{G/V}(S.g y) = N_{G/V} z`, and
   by `norm_mult_U0` (using `z` is `U₀`-fixed) `N_{G/V} z = [U₀:V] • N_{G/U₀} z`.

## Reuse

* `norm_mult_U0`, `norm_fixedRep_coe` — `TateProfiniteNormMult.lean`.
* `invariantsOfInvariantsAddHom`, `tateNormToInvariants` — `TateProfiniteZeroInvLim.lean`.
* `Rep.epi_iff_surjective`, `Rep.hom_comm_apply`, `Rep.invariantsFunctor` — Mathlib.
* `Subgroup.relIndex_mul_index`, `Subgroup.index_dvd_of_le`,
  `Nat.Prime.pow_dvd_iff_le_factorization` — Mathlib.

-- blueprint.tex profinite-cohom:topology (ii) (deep-layer norm lift, steps 1–2)
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

/-- `p`-adic valuation extraction: if `pⁿ⁺ᵛ ∣ b·a` with `v = v_p(a)` and `b·a ≠ 0`,
then `pⁿ ∣ b`. -/
theorem pow_dvd_of_pow_add_factorization_dvd_mul {p a b n : ℕ} [hp : Fact p.Prime]
    (hba : b * a ≠ 0) (h : p ^ (n + a.factorization p) ∣ b * a) : p ^ n ∣ b := by
  have hle := (hp.out.pow_dvd_iff_le_factorization hba).1 h
  rw [Nat.factorization_mul (left_ne_zero_of_mul hba) (right_ne_zero_of_mul hba),
    Finsupp.add_apply] at hle
  exact (hp.out.pow_dvd_iff_le_factorization (left_ne_zero_of_mul hba)).2 (by omega)

section SeamNormLift

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Long proof (≈45 tactic lines), PORT_STANDARD rule 6.
-- * Is the length necessary? Mostly: it is the blueprint's steps 1–2 (lift, deep layer, norm).
--   The port cut it from ≈70 lines by extracting the `p`-valuation step.
-- * A general lemma to extract, or a construction to fix? Extracted:
--   `pow_dvd_of_pow_add_factorization_dvd_mul` (pure `ℕ` arithmetic). What is left is one
--   `norm_fixedRep_coe` + `norm_mult_U0` chain; the constructions are the right ones.
-- * Suboptimal or circular strategy? No: each step uses the previous one once.
omit [TotallyDisconnectedSpace G] in
/-- **Deep-layer norm lift** (steps 1–2 of the seam `p`-adic generator
absorption). For a short exact `S : ShortComplex (Rep ℤ G)` with an open normal
`U₀` fixing `S.X₂` and `S.X₃`, a prime `p`, and the depth hypothesis
`hp : ∀ n, ∃ V, pⁿ ∣ #(G/V)`, every invariant `z : (S.X₃)ᴳ` and `n : ℕ` admit an
open normal `V ≤ U₀` and an invariant `w : (S.X₂)ᴳ` with `pⁿ ∣ [U₀:V]` and, on
underlying vectors, `g^G(w) = [U₀:V] • ∑_{σ∈G/U₀} S.X₃.ρ σ.out z`.
-- blueprint.tex profinite-cohom:topology (ii) (deep-layer norm lift) -/
theorem seam_deep_norm_lift
    (S : ShortComplex (Rep.{u} k G)) (hS : S.ShortExact)
    (U0 : OpenNormalSubgroup G)
    (hfix2 : ∀ (a : S.X₂.V) (g : (U0 : Subgroup G)), S.X₂.ρ g a = a)
    (hfix3 : ∀ (a : S.X₃.V) (g : (U0 : Subgroup G)), S.X₃.ρ g a = a)
    (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G, (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (z : ((Rep.invariantsFunctor k G).obj S.X₃)) (n : ℕ) :
    ∃ (V : OpenNormalSubgroup G),
      (V : Subgroup G) ≤ (U0 : Subgroup G) ∧
      ∃ (w : ((Rep.invariantsFunctor k G).obj S.X₂)),
        (p ^ n : ℕ) ∣ ((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index ∧
        (((Rep.invariantsFunctor k G).map S.g).hom w).val
          = (((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index)
              • ∑ q : G ⧸ (U0 : Subgroup G), S.X₃.ρ q.out z.val := by
  classical
  -- Step 1: surjectivity of `S.g` gives a lift `y` of `z`.
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective S.g).1 hS.epi_g z.val
  -- Step 2: choose a deep-enough layer `V ≤ U₀`.
  obtain ⟨W, hW⟩ := hp (n + (U0 : Subgroup G).index.factorization p)
  rw [← Subgroup.index_eq_card] at hW
  have hVU : ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G) ≤ (U0 : Subgroup G) :=
    fun _ hx => (inf_le_right : W ⊓ U0 ≤ U0) hx
  have hVW : ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G) ≤ (W : Subgroup G) :=
    fun _ hx => (inf_le_left : W ⊓ U0 ≤ W) hx
  refine ⟨W ⊓ U0, hVU, ?_⟩
  · -- the invariant `w` and its two properties.
    -- `y` is `V`-fixed because `V ≤ U₀` and `U₀` fixes all of `S.X₂`.
    have hyV : y ∈ invariants (S.X₂.ρ.comp
        ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G).subtype) := by
      intro v
      exact hfix2 y ⟨(v : G), hVU v.property⟩
    -- `w := N_{G/V} y`, as an element of `(S.X₂)ᴳ`.
    set w :=
        invariantsOfInvariantsAddHom S.X₂
          ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G)
          (tateNormToInvariants
            (Rep.quotientToInvariants S.X₂ ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G)) ⟨y, hyV⟩)
        with hwdef
    refine ⟨w, ?_, ?_⟩
    · -- Divisibility `pⁿ ∣ [U₀:V]`: `pⁿ⁺ᴺ ∣ [G:W] ∣ [G:V] = [U₀:V]·[G:U₀]`.
      have hmul := Subgroup.relIndex_mul_index hVU
      refine pow_dvd_of_pow_add_factorization_dvd_mul (a := (U0 : Subgroup G).index) ?_ ?_
      · rw [← Subgroup.relIndex, hmul]; exact Subgroup.index_ne_zero_of_finite
      · rw [← Subgroup.relIndex, hmul]; exact hW.trans (Subgroup.index_dvd_of_le hVW)
    · -- The norm-lift identity.
      -- Underlying vector of `w` is the coset sum `∑_{q∈G/V} ρ(q.out) y`.
      have hwcoe : w.val
          = ∑ q : G ⧸ ((W ⊓ U0 : OpenNormalSubgroup G) : Subgroup G),
              S.X₂.ρ q.out y :=
        norm_fixedRep_coe S.X₂ (W ⊓ U0) ⟨y, hyV⟩
      -- Push `g^G` through the invariants: on underlying vectors it is `S.g.hom`,
      -- then use `G`-equivariance of `S.g` and norm multiplicativity.
      change S.g.hom w.val = _
      rw [hwcoe, map_sum]
      simp_rw [Rep.hom_comm_apply S.g, hy]
      exact norm_mult_U0 S.X₃ U0 (W ⊓ U0) hfix3 hVU z.val

end SeamNormLift

end ContinuousCohomology
