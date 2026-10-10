/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain


/-!
# Stabilisation backbone: the finite pro-`p`-Sylow regime (`dual-5-3-1-1-2-2-1-1-1-2-1`)

This module isolates the **pure inverse-system / group-theory backbone** of the
finite pro-`p`-Sylow seam branch. It contains **no `δSeam`, no Tate exactness,
no coefficients**: only the two group-theoretic facts on which the stabilisation
of `invLimPrimary (normFiltration A) p` rests when the pro-`p`-Sylow of `G` is
finite.

## Setting

`G` is profinite (`CompactSpace`, `TotallyDisconnectedSpace`), `p` a prime. The
finite-Sylow hypothesis is the *negation*

```
hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G, (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)).
```

## Results

* `ContinuousCohomology.exists_bound_pow_not_dvd` (deliverable 1): from `hG`,
  via `push_neg`, a bound `N` such that `p ^ (N + 1)` divides *no* layer
  cardinality `#(G/V)` — equivalently the `p`-part of every `#(G/V)` is `≤ p ^ N`.

* `ContinuousCohomology.exists_stabilising_openNormal` (deliverable 2,
  group-theoretic backbone): there is an open normal `U₁` such that for **every**
  open normal `V ≤ U₁` the relative index `[U₁ : V] = V.relIndex U₁` is *prime to*
  `p`. Concretely `U₁` is chosen to *maximise* the `p`-adic valuation
  `(#(G/·)).factorization p` of the layer cardinality — the maximum exists because
  that valuation is bounded by `N`. Below `U₁` the valuation can no longer grow, so
  no further `p` enters the transition indices, which is exactly what forces the
  `p`-primary transition (corestriction) maps of `normFiltration A` to become
  isomorphisms below `U₁`.

The coefficient-dependent completion — that `p ∤ [U₁ : V]` makes the `p`-primary
transition maps of `normFiltration A` isomorphisms, the resulting stabilisation
`AddEquiv`, and its naturality in coefficient maps — is deferred to the
follow-up children (`…-2-1-1`, `…-2-1-2`), which consume
`exists_stabilising_openNormal`.

-- blueprint.tex profinite-cohom:topology (ii) (invLimPrimary stabilises when pro-p-Sylow is finite)
-/

@[expose] public section

namespace ContinuousCohomology

variable {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `Nonempty (OpenNormalSubgroup G)` (witnessed by `⊤`) is reused from
-- `ContinuousCohomology.ContinuousCochain`; `Set.range_nonempty` below needs it.

omit [TotallyDisconnectedSpace G] in
/-- Each finite-layer cardinality `#(G/V)` is nonzero (`G/V` is finite and
nonempty for an open normal `V ≤ G`). -/
theorem card_quotient_ne_zero (V : OpenNormalSubgroup G) :
    Nat.card (G ⧸ (V : Subgroup G)) ≠ 0 := by
  have : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Deliverable 1 — the layer-cardinality `p`-bound.** In the finite
pro-`p`-Sylow regime (`hG`), there is a bound `N` such that `p ^ (N + 1)` divides
no layer cardinality `#(G/V)`; equivalently the `p`-part of every `#(G/V)` is at
most `p ^ N`.
-- blueprint.tex profinite-cohom:topology (ii) (bounded p-part of the layer cardinalities) -/
theorem exists_bound_pow_not_dvd (p : ℕ)
    (hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ∃ N : ℕ, ∀ V : OpenNormalSubgroup G,
      ¬ (p ^ (N + 1) : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)) := by
  push Not at hG
  obtain ⟨n, hn⟩ := hG
  -- `N := n` works: `p ^ n ∣ p ^ (n+1)`, so `p ^ (n+1) ∣ #(G/V)` would force
  -- `p ^ n ∣ #(G/V)`, contradicting `hn`.
  exact ⟨n, fun V hdvd => hn V (dvd_trans (pow_dvd_pow p (Nat.le_succ n)) hdvd)⟩

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 2 (group-theoretic backbone) — a stabilising open normal
subgroup.** In the finite pro-`p`-Sylow regime, there is an open normal `U₁` such
that for **every** open normal `V ≤ U₁` the relative index `[U₁ : V] =
V.relIndex U₁` is prime to `p`.

`U₁` is chosen to maximise the `p`-adic valuation `(#(G/·)).factorization p` of the
layer cardinality; the maximum exists because `exists_bound_pow_not_dvd` bounds that
valuation by `N`. For `V ≤ U₁`, `V.relIndex U₁ * [G:U₁] = [G:V]`, so the valuation
of `[G:V]` is the valuation of `[U₁:V]` plus that of `[G:U₁]`; maximality of the
latter forces the valuation of `[U₁:V]` to vanish, i.e. `p ∤ [U₁:V]`.
-- blueprint.tex profinite-cohom:topology (ii)
-- (invLimPrimary stabilises when the pro-p-Sylow is finite) -/
-- Long proof (~48 tactic lines; PORT_STANDARD rule 7).  Is the length necessary?  Yes: this is an
-- extremal argument (maximise the `p`-valuation of the layer cardinality) followed by an index
-- bookkeeping step, and each of the bookkeeping facts is a genuine side condition of
-- `Nat.factorization_mul` / `Nat.Prime.dvd_iff_one_le_factorization` (both factors nonzero).  The
-- index-vs-quotient-cardinality identifications all go through Mathlib's `Subgroup.index_eq_card`
-- (no `rfl` restatements of it).  Is
-- there a general lemma to extract?  The two reusable pieces are already extracted above and used
-- here (`card_quotient_ne_zero` for the nonvanishing, `exists_bound_pow_not_dvd` for the bound);
-- what remains is the valuation computation across `Subgroup.relIndex_mul_index`, which has exactly
-- one consumer and would carry the same two side conditions as a standalone lemma.  Is the strategy
-- suboptimal or circular?  No: maximising the valuation is the standard proof of stabilisation, and
-- the extracted lemmas do not depend on this theorem.
theorem exists_stabilising_openNormal (p : ℕ) [hp : Fact p.Prime]
    (hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ∃ U₁ : OpenNormalSubgroup G, ∀ V : OpenNormalSubgroup G, V ≤ U₁ →
      ¬ (p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) := by
  classical
  have hpp : p.Prime := hp.out
  obtain ⟨N, hN⟩ := exists_bound_pow_not_dvd p hG
  -- The `p`-adic valuation of each layer cardinality.
  set g : OpenNormalSubgroup G → ℕ :=
    fun V => (Nat.card (G ⧸ (V : Subgroup G))).factorization p with hg
  -- `g` is bounded by `N`.
  have hbound : ∀ V, g V ≤ N := by
    intro V
    by_contra h
    push Not at h
    exact hN V ((hpp.pow_dvd_iff_le_factorization (card_quotient_ne_zero V)).2
      (Nat.succ_le_of_lt h))
  -- The range of `g` is nonempty and bounded above, so it attains its supremum.
  have hne : (Set.range g).Nonempty := Set.range_nonempty g
  have hbdd : BddAbove (Set.range g) := ⟨N, by rintro _ ⟨V, rfl⟩; exact hbound V⟩
  have hMmem : sSup (Set.range g) ∈ Set.range g := Nat.sSup_mem hne hbdd
  obtain ⟨U₁, hU₁⟩ := hMmem
  set M := sSup (Set.range g) with hM
  have hMmax : ∀ V, g V ≤ M := fun V => le_csSup hbdd ⟨V, rfl⟩
  refine ⟨U₁, fun V hVU hdvd => ?_⟩
  -- `V ≤ U₁` as subgroups.
  have hle : (V : Subgroup G) ≤ (U₁ : Subgroup G) := hVU
  -- `[U₁ : V] * [G : U₁] = [G : V]`.
  have hrel := Subgroup.relIndex_mul_index hle
  -- The two factors are nonzero (`Subgroup.index_eq_card : H.index = Nat.card (G ⧸ H)`).
  have hi1 : (U₁ : Subgroup G).index ≠ 0 := by
    rw [Subgroup.index_eq_card]; exact card_quotient_ne_zero U₁
  have hr : (V : Subgroup G).relIndex (U₁ : Subgroup G) ≠ 0 := by
    intro h0
    apply card_quotient_ne_zero V
    rw [← Subgroup.index_eq_card, ← hrel, h0, zero_mul]
  -- Valuation is additive across the product.
  have hfact : ((V : Subgroup G).index).factorization p
      = ((V : Subgroup G).relIndex (U₁ : Subgroup G)).factorization p
        + ((U₁ : Subgroup G).index).factorization p := by
    rw [← hrel, Nat.factorization_mul hr hi1, Finsupp.add_apply]
  -- `p ∣ [U₁:V]` bumps the valuation of `[G:V]` strictly above `M = g U₁`.
  have hpos : 1 ≤ ((V : Subgroup G).relIndex (U₁ : Subgroup G)).factorization p :=
    (hpp.dvd_iff_one_le_factorization hr).1 hdvd
  have e1 : g V = ((V : Subgroup G).index).factorization p := by
    simp only [hg, Subgroup.index_eq_card]
  have e2 : g U₁ = ((U₁ : Subgroup G).index).factorization p := by
    simp only [hg, Subgroup.index_eq_card]
  have hgV : g V = ((V : Subgroup G).relIndex (U₁ : Subgroup G)).factorization p + M := by
    rw [e1, hfact, ← e2, hU₁]
  have hbad := hMmax V
  rw [hgV] at hbad
  omega

end ContinuousCohomology

