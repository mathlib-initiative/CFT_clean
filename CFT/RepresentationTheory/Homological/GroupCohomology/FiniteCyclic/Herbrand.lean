/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.Abel

/-!
# Cyclic: the Herbrand quotient (abstract, self-contained part)

This module formalizes the *abstract* Herbrand quotient `q_{f,g}(M)` attached to
a pair of endomorphisms `f, g` of an abelian group `M` satisfying
`f ∘ g = g ∘ f = 0`, together with its vanishing on finite modules. This part is
pure abelian-group content and requires no Tate cohomology, so it stands on its
own ahead of the cyclic periodicity/hexagon scaffold.

* `groupCohomology.herbrandIndex f g` — the index `[ker f : im g]`, realized as
  `Nat.card (ker f ⧸ (im g))` where `im g` is viewed as a subgroup of `ker f`
  (this makes sense because `f ∘ g = 0` gives `im g ⊆ ker f`).
  -- blueprint.tex cyclic:herbrand-def-note (formalization note)
* `groupCohomology.herbrandQuotient f g` — the Herbrand quotient
  `q_{f,g}(M) = [ker f : im g] / [ker g : im f] ∈ ℚ`.
  -- blueprint.tex cyclic:herbrand-def (Herbrand quotient)
* `groupCohomology.range_le_ker_of_comp_eq_zero` — the containment `im g ⊆ ker f`.
  -- blueprint.tex cyclic:herbrand-def-identity
* `groupCohomology.herbrandQuotient_eq_one_of_finite` — `q_{f,g}(M) = 1` for finite `M`.
  -- blueprint.tex cyclic:herbrand-mult (ii)

The cyclic-`G` specialization `h(G, A) = q_{D, N_G}(A)` and multiplicativity (i)
are deferred to the cyclic Tate-cohomology scaffold (task cyclic-8).
-/

@[expose] public section

namespace groupCohomology

open AddSubgroup AddMonoidHom

variable {M : Type*} [AddCommGroup M]

/-- If `f ∘ g = 0` then `im g ⊆ ker f`; this is what makes the subquotient
`ker f / im g` sensible in the Herbrand quotient.
-- blueprint.tex cyclic:herbrand-def-identity -/
theorem range_le_ker_of_comp_eq_zero {f g : M →+ M} (h : f.comp g = 0) :
    g.range ≤ f.ker := by
  rintro _ ⟨x, rfl⟩
  simp only [mem_ker]
  have : (f.comp g) x = 0 := by rw [h]; rfl
  simpa using this

/-- The index `[ker f : im g]` appearing in the Herbrand quotient, realized as
`Nat.card (ker f ⧸ (im g viewed inside ker f))`. When `f ∘ g = 0` the subgroup
`im g` really does sit inside `ker f`, so this is the order of the subquotient
`ker f / im g`.
-- blueprint.tex cyclic:herbrand-def-note -/
noncomputable def herbrandIndex (f g : M →+ M) : ℕ :=
  Nat.card (f.ker ⧸ (g.range.addSubgroupOf f.ker))

/-- The Herbrand quotient `q_{f,g}(M) = [ker f : im g] / [ker g : im f] ∈ ℚ`,
defined for endomorphisms `f, g` with `f ∘ g = g ∘ f = 0`. It is a genuine
rational and is meaningful (an honest ratio of finite indices) exactly when both
indices are finite.
-- blueprint.tex cyclic:herbrand-def (Herbrand quotient) -/
noncomputable def herbrandQuotient (f g : M →+ M) : ℚ :=
  (herbrandIndex f g : ℚ) / (herbrandIndex g f : ℚ)

/-- Lagrange applied to the subquotient: when `im g ⊆ ker f`,
`#(ker f) = [ker f : im g] · #(im g)`. -/
theorem card_ker_eq_herbrandIndex_mul {f g : M →+ M} (h : f.comp g = 0) :
    Nat.card f.ker = herbrandIndex f g * Nat.card g.range := by
  have hle : g.range ≤ f.ker := range_le_ker_of_comp_eq_zero h
  have hcard : Nat.card (g.range.addSubgroupOf f.ker) = Nat.card g.range :=
    Nat.card_congr (addSubgroupOfEquivOfLe hle).toEquiv
  rw [herbrandIndex,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (g.range.addSubgroupOf f.ker),
    hcard]

/-- Rank–nullity for a finite abelian group and an endomorphism `f`:
`#M = #(ker f) · #(im f)`. This is Noether's first isomorphism theorem combined
with Lagrange. -/
theorem card_eq_card_ker_mul_card_range [Finite M] (f : M →+ M) :
    Nat.card M = Nat.card f.ker * Nat.card f.range := by
  have hq : Nat.card (M ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, hq, mul_comm]

/-- **Herbrand quotient vanishes on finite modules.** If `M` is finite and `f, g`
are endomorphisms with `f ∘ g = g ∘ f = 0`, then `q_{f,g}(M) = 1`.

Proof (blueprint): `#M = #(ker f)·#(im f) = #(ker g)·#(im g)`, so the two indices
`[ker f : im g]` and `[ker g : im f]` are equal and the ratio collapses to `1`.
-- blueprint.tex cyclic:herbrand-mult (ii) -/
theorem herbrandQuotient_eq_one_of_finite [Finite M] {f g : M →+ M}
    (hfg : f.comp g = 0) (hgf : g.comp f = 0) :
    herbrandQuotient f g = 1 := by
  -- Abbreviations for the four relevant cardinalities.
  set a := herbrandIndex f g with ha
  set b := herbrandIndex g f with hb
  -- Lagrange for the two subquotients.
  have h1 : Nat.card f.ker = a * Nat.card g.range := card_ker_eq_herbrandIndex_mul hfg
  have h2 : Nat.card g.ker = b * Nat.card f.range := card_ker_eq_herbrandIndex_mul hgf
  -- Rank–nullity applied to `f` and to `g`.
  have hf : Nat.card M = Nat.card f.ker * Nat.card f.range :=
    card_eq_card_ker_mul_card_range f
  have hg : Nat.card M = Nat.card g.ker * Nat.card g.range :=
    card_eq_card_ker_mul_card_range g
  -- The common positive cofactor `K = #(im f)·#(im g)`.
  have hKpos : 0 < Nat.card f.range * Nat.card g.range :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  -- Both indices satisfy `a·K = #M = b·K`.
  have eaK : a * (Nat.card f.range * Nat.card g.range) = Nat.card M := by
    rw [hf, h1]; ac_rfl
  have ebK : b * (Nat.card f.range * Nat.card g.range) = Nat.card M := by
    rw [hg, h2]; ac_rfl
  have hab : a = b := Nat.eq_of_mul_eq_mul_right hKpos (eaK.trans ebK.symm)
  -- Conclude the rational ratio is `1`.
  -- `b = #(ker g / im f)` is the order of a finite, nonempty group, hence positive.
  have hbpos : 0 < b := Nat.card_pos
  have hab' : herbrandIndex f g = herbrandIndex g f := hab
  rw [herbrandQuotient, hab', div_self]
  exact_mod_cast hbpos.ne'

/-!
## The abstract cyclic six-term exact sequence

We package the counting content used by Herbrand multiplicativity as pure
abelian-group lemmas about a cyclic exact hexagon
`M₀ → M₁ → M₂ → M₃ → M₄ → M₅ → M₀` of additive abelian groups.  The vertices are
indexed by `Fin 6`, the maps are `f i : Mᵢ →+ M₍ᵢ₊₁₎` (indices mod `6`), and
exactness at every vertex is the hypothesis `range (f i) = ker (f (i+1))`.

These lemmas are Tate-cohomology–free and are instantiated at the six Tate groups
of the exact hexagon by task `cyclic-8-2-2`.
-- blueprint.tex cyclic:herbrand-mult (i) (abstract counting support) -/

section Hexagon

variable {M : Fin 6 → Type*} [∀ i, AddCommGroup (M i)] (f : ∀ i, M i →+ M (i + 1))

/-- **One-vertex finiteness propagation.** In a cyclic exact hexagon, a vertex
whose two neighbours are finite is itself finite: exactness identifies `ker (f i)`
with the finite image `range (f (i-1))`, while `range (f i)` is a subgroup of the
finite `M (i+1)`, so `M i` is an extension of two finite groups.

Applying this to the two vertices left over by any two-of-three arrangement
(whose four other vertices are already finite, and whose two remaining vertices
each have both neighbours among those four) yields finiteness of all six
vertices, exactly the shape needed by `herbrandG_mul`.
-- blueprint.tex cyclic:herbrand-mult (i) (finiteness propagation) -/
theorem finite_of_neighbours (hex : ∀ i, (f i).range = (f (i + 1)).ker)
    (i : Fin 6) [Finite (M (i - 1))] [Finite (M (i + 1))] : Finite (M i) := by
  have hidx : i - 1 + 1 = i := by abel
  rw [(f i).finite_iff_finite_ker_range]
  refine ⟨?_, ?_⟩
  · have hr : Finite (f (i - 1)).range :=
      Finite.of_surjective (f (i - 1)).rangeRestrict
        (f (i - 1)).rangeRestrict_surjective
    have hk : Finite (f (i - 1 + 1)).ker := by rw [← hex (i - 1)]; exact hr
    exact hidx ▸ hk
  · infer_instance

/-- Rank–nullity in the hexagon, combined with exactness: for each vertex
`#Mᵢ = #(ker fᵢ) · #(ker f₍ᵢ₊₁₎)`.  Indeed `#Mᵢ = #(ker fᵢ)·#(range fᵢ)`
(Noether + Lagrange) and `range fᵢ = ker f₍ᵢ₊₁₎` (exactness). -/
theorem card_eq_card_ker_mul_card_ker_succ (hex : ∀ i, (f i).range = (f (i + 1)).ker)
    (i : Fin 6) :
    Nat.card (M i) = Nat.card (f i).ker * Nat.card (f (i + 1)).ker := by
  have rn : Nat.card (M i) = Nat.card (f i).ker * Nat.card (f i).range := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (f i).ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (f i)).toEquiv, mul_comm]
  rw [rn, hex i]

/-- **Alternating-order identity for the exact hexagon.** When all six vertices
are finite, `#M₀ · #M₂ · #M₄ = #M₁ · #M₃ · #M₅`.

Proof: each `#Mᵢ = #(ker fᵢ)·#(ker f₍ᵢ₊₁₎)` (`card_eq_card_ker_mul_card_ker_succ`),
so both products expand to the same telescoping product
`∏ᵢ #(ker fᵢ)` of the six kernel orders.
-- blueprint.tex cyclic:herbrand-mult (i) (alternating-order identity) -/
theorem card_prod_even_eq_card_prod_odd (hex : ∀ i, (f i).range = (f (i + 1)).ker) :
    Nat.card (M 0) * Nat.card (M 2) * Nat.card (M 4)
      = Nat.card (M 1) * Nat.card (M 3) * Nat.card (M 5) := by
  set k : Fin 6 → ℕ := fun i => Nat.card (f i).ker with hk
  have k01 : Nat.card (M 0) = k 0 * k 1 := card_eq_card_ker_mul_card_ker_succ f hex 0
  have k23 : Nat.card (M 2) = k 2 * k 3 := card_eq_card_ker_mul_card_ker_succ f hex 2
  have k45 : Nat.card (M 4) = k 4 * k 5 := card_eq_card_ker_mul_card_ker_succ f hex 4
  have k12 : Nat.card (M 1) = k 1 * k 2 := card_eq_card_ker_mul_card_ker_succ f hex 1
  have k34 : Nat.card (M 3) = k 3 * k 4 := card_eq_card_ker_mul_card_ker_succ f hex 3
  have k50 : Nat.card (M 5) = k 5 * k 0 := card_eq_card_ker_mul_card_ker_succ f hex 5
  rw [k01, k23, k45, k12, k34, k50]; ac_rfl

end Hexagon

end groupCohomology
