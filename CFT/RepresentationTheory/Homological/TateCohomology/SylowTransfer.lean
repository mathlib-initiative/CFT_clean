/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.GCD

/-!
# The `p`-primary transfer engine

This file builds the purely algebraic engine underlying the two cohomology
regimes of the blueprint node `foundations:res-sylow` (blueprint.tex,
Prop): if `H ⊆ G` has index `[G:H]` prime to `p`, then on the `p`-primary part
of a cohomology group the composite `cor ∘ res = [G:H]` is an automorphism, so
`res` is injective and `cor` is onto on the `p`-part.

The abstract content is:

* multiplication by a natural number `m` coprime to `p` is an automorphism of the
  `p`-primary component `M(p) = AddCommGroup.primaryComponent M p` of an additive
  commutative group `M`;
* from two additive group homomorphisms `f : M →+ N`, `g : N →+ M` with
  `g ∘ f = m • id` and `¬ p ∣ m`, one deduces that `f` is injective on `M(p)`
  and that `g` maps onto `M(p)`.

We reuse Mathlib's `AddCommGroup.primaryComponent M p : AddSubgroup M`
(`Mathlib/GroupTheory/Torsion.lean`) throughout; the `p`-primary part is never
redefined here.
-/

@[expose] public section

namespace TateCohomology

open AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable (p : ℕ) [Fact p.Prime] {m : ℕ}

-- blueprint.tex foundations:res-sylow (Prop)
/-- If `x` lies in the `p`-primary component and `m` is prime to `p`, then
`m • x = 0` forces `x = 0`. (The additive order of `x` is a power of `p`, hence
coprime to `m`, so it must be `1`.) -/
theorem eq_zero_of_smul_eq_zero_of_mem_primaryComponent {x : M}
    (hx : x ∈ primaryComponent M p) (hm : ¬ p ∣ m) (h : m • x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_addOrderOf).1 hx
  have hdvd : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.2 h
  rw [hn] at hdvd
  have hcop : Nat.Coprime (p ^ n) m :=
    (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm)).pow_left n
  have hp1 : p ^ n = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  exact AddMonoid.addOrderOf_eq_one_iff.1 (hn.trans hp1)

-- blueprint.tex foundations:res-sylow (Prop)
/-- If `y` lies in the `p`-primary component and `m` is prime to `p`, then there is
some `w` in the `p`-primary component with `m • w = y`. -/
theorem exists_smul_eq_of_mem_primaryComponent {y : M}
    (hy : y ∈ primaryComponent M p) (hm : ¬ p ∣ m) :
    ∃ w ∈ primaryComponent M p, m • w = y := by
  set k := addOrderOf y with hk
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_addOrderOf).1 hy
  have hkpos : 0 < k := by rw [hk, hn]; exact pow_pos (Fact.out : p.Prime).pos n
  have : NeZero k := ⟨hkpos.ne'⟩
  -- `m` is coprime to `k = p ^ n`, hence a unit in `ZMod k`.
  have hcop : Nat.Coprime m k := by
    rw [hk, hn]
    exact (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm).pow_left n).symm
  set u : (ZMod k)ˣ := ZMod.unitOfCoprime m hcop with hu
  -- `b` is a natural-number representative of `m⁻¹` in `ZMod k`.
  set b : ℕ := ((↑u⁻¹ : ZMod k)).val with hb
  refine ⟨b • y, (primaryComponent M p).nsmul_mem hy b, ?_⟩
  rw [smul_smul]
  -- reduce to `m * b ≡ 1 [MOD addOrderOf y]`
  conv_rhs => rw [← one_nsmul y]
  rw [nsmul_eq_nsmul_iff_modEq]
  -- `m * b ≡ 1 [MOD k]` because `(m * b : ZMod k) = 1`.
  have hval : ((↑u⁻¹ : ZMod k).val : ZMod k) = (↑u⁻¹ : ZMod k) := by
    simp [ZMod.natCast_val, ZMod.cast_id]
  have : ((m * b : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) := by
    push_cast
    rw [hb, hval]
    have : (m : ZMod k) = (u : ZMod k) := (ZMod.coe_unitOfCoprime m hcop).symm
    rw [this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this

-- blueprint.tex foundations:res-sylow (Prop)
/-- **Multiplication by `m` prime to `p` is a bijection of the `p`-primary part.**
The map `x ↦ m • x` on `AddCommGroup.primaryComponent M p` is bijective. -/
theorem primaryComponent_smul_bijective (hm : ¬ p ∣ m) :
    Function.Bijective (fun x : primaryComponent M p => m • x) := by
  constructor
  · intro x y hxy
    have hxy' : m • (x : M) - m • (y : M) = 0 := by
      have := congrArg (Subtype.val) hxy
      simpa using sub_eq_zero.2 this
    rw [← smul_sub] at hxy'
    have hmem : (x : M) - y ∈ primaryComponent M p :=
      (primaryComponent M p).sub_mem x.property y.property
    have := eq_zero_of_smul_eq_zero_of_mem_primaryComponent p hmem hm hxy'
    exact Subtype.ext (sub_eq_zero.1 this)
  · intro y
    obtain ⟨w, hw, hwy⟩ := exists_smul_eq_of_mem_primaryComponent p y.property hm
    exact ⟨⟨w, hw⟩, Subtype.ext (by simpa using hwy)⟩

-- blueprint.tex foundations:res-sylow (Prop)
/-- **Restriction is injective on the `p`-part.** Given additive homomorphisms
`f : M →+ N`, `g : N →+ M` with `g (f x) = m • x` for all `x` and `¬ p ∣ m`, the
map `f` is injective on the `p`-primary component of `M`. -/
theorem injective_on_primaryComponent_of_comp (f : M →+ N) (g : N →+ M)
    (hcomp : ∀ x, g (f x) = m • x) (hm : ¬ p ∣ m) :
    ∀ x ∈ primaryComponent M p, f x = 0 → x = 0 := by
  intro x hx hfx
  have : m • x = 0 := by rw [← hcomp x, hfx, map_zero]
  exact eq_zero_of_smul_eq_zero_of_mem_primaryComponent p hx hm this

-- blueprint.tex foundations:res-sylow (Prop)
/-- **Corestriction is onto the `p`-part.** Given additive homomorphisms
`f : M →+ N`, `g : N →+ M` with `g (f x) = m • x` for all `x` and `¬ p ∣ m`,
every element `y` of the `p`-primary component of `M` is `g z` for some `z ∈ N`
(indeed `z = f w` for a suitable `w` in the `p`-primary component). -/
theorem surjective_onto_primaryComponent_of_comp (f : M →+ N) (g : N →+ M)
    (hcomp : ∀ x, g (f x) = m • x) (hm : ¬ p ∣ m) :
    ∀ y ∈ primaryComponent M p, ∃ z, g z = y := by
  intro y hy
  obtain ⟨w, _, hwy⟩ := exists_smul_eq_of_mem_primaryComponent p hy hm
  exact ⟨f w, by rw [hcomp w, hwy]⟩

-- blueprint.tex foundations:sylow-vanish (Cor)
/-- **Torsion element with trivial `p`-primary components vanishes.** If `N • x = 0`
for some `N ≠ 0` and, for every prime `p ∣ N`, the `p`-primary component of `M`
is trivial (all its elements are `0`), then `x = 0`.

This is the pure-torsion-theory heart of the Sylow-vanishing criterion: `Ĥⁿ(G,A)`
is annihilated by `#G` and each of its `p`-primary parts injects into
`Ĥⁿ(G_p,A) = 0`, so every `p`-primary part is trivial and the whole group
vanishes. Proved by strong induction on `N`, splitting off the maximal `p`-power
`ord_proj[p] N` and using Bézout for `p^e` and the prime-to-`p` cofactor. -/
theorem eq_zero_of_smul_eq_zero_of_primaryComponent_trivial :
    ∀ N : ℕ, N ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ N → ∀ y ∈ primaryComponent M q, y = 0) →
      ∀ {x : M}, N • x = 0 → x = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN H x hx
    rcases eq_or_ne N 1 with h1 | h1
    · subst h1; simpa using hx
    · -- `N ≥ 2`: split off the maximal power of the smallest prime factor `p`.
      have hN2 : 2 ≤ N := by omega
      set p := N.minFac with hp
      have hpp : p.Prime := Nat.minFac_prime h1
      have : Fact p.Prime := ⟨hpp⟩
      have hpdvd : p ∣ N := Nat.minFac_dvd N
      set e := N.factorization p with he
      have hepos : 0 < e := by
        rw [he]; exact (Nat.Prime.factorization_pos_of_dvd hpp hN hpdvd)
      -- `ordProj[p] N = p ^ e` and `ordCompl[p] N = N / p ^ e =: q`.
      set q := ordCompl[p] N with hq
      have hmul : p ^ e * q = N := Nat.ordProj_mul_ordCompl_eq_self N p
      have hqne : q ≠ 0 := (Nat.ordCompl_pos p hN).ne'
      have hpe2 : 2 ≤ p ^ e := le_trans hpp.two_le (Nat.le_self_pow hepos.ne' p)
      have hqlt : q < N := by
        have h2q : 2 * q ≤ p ^ e * q := Nat.mul_le_mul_right q hpe2
        have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hqne
        omega
      have hqdvd : q ∣ N := ⟨p ^ e, by rw [mul_comm]; exact hmul.symm⟩
      -- Coprimality of `p ^ e` and `q`.
      have hcop : Nat.Coprime (p ^ e) q :=
        (Nat.coprime_ordCompl hpp hN).pow_left e
      -- Bézout: `1 = p^e * a + q * b` in `ℤ`.
      have hbez : (1 : ℤ) = (p ^ e : ℕ) * Nat.gcdA (p ^ e) q + (q : ℕ) * Nat.gcdB (p ^ e) q := by
        have := Nat.gcd_eq_gcd_ab (p ^ e) q
        rw [hcop] at this
        exact_mod_cast this
      set a := Nat.gcdA (p ^ e) q with ha
      set b := Nat.gcdB (p ^ e) q with hb
      have hxZ : (N : ℤ) • x = 0 := by exact_mod_cast hx
      -- Decompose `x = (p^e * a) • x + (q * b) • x`.
      have hxdec : x = ((p ^ e : ℕ) * a) • x + ((q : ℕ) * b) • x := by
        conv_lhs => rw [show x = (1 : ℤ) • x from (one_zsmul x).symm, hbez]
        rw [add_zsmul]
      -- The second term lies in the `p`-primary component and hence is `0`.
      set t2 := ((q : ℕ) * b) • x with ht2
      have ht2mem : t2 ∈ primaryComponent M p := by
        rw [mem_primaryComponent_iff_addOrderOf]
        have hkill : ((p ^ e : ℕ) : ℤ) • t2 = 0 := by
          rw [ht2, smul_smul]
          have heq : ((p ^ e : ℕ) : ℤ) * ((q : ℕ) * b) = (N : ℤ) * b := by
            have hc : (N : ℤ) = ((p ^ e : ℕ) : ℤ) * ((q : ℕ) : ℤ) := by exact_mod_cast hmul.symm
            rw [hc]; ring
          rw [heq, mul_comm, mul_zsmul, hxZ, smul_zero]
        have hkillN : (p ^ e) • t2 = 0 := by exact_mod_cast hkill
        have hdvd : addOrderOf t2 ∣ p ^ e := addOrderOf_dvd_iff_nsmul_eq_zero.2 hkillN
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hpp).1 hdvd
        exact ⟨j, hj⟩
      have ht2zero : t2 = 0 := H p hpp hpdvd t2 ht2mem
      -- So `x = (p^e * a) • x`, which is killed by `q`; apply the IH.
      have hxeq : x = ((p ^ e : ℕ) * a) • x := by
        rw [ht2zero, add_zero] at hxdec; exact hxdec
      have hqkill : q • x = 0 := by
        have : (q : ℤ) • x = 0 := by
          conv_lhs => rw [hxeq]
          rw [smul_smul]
          have heq : (q : ℤ) * ((p ^ e : ℕ) * a) = (N : ℤ) * a := by
            have hc : (N : ℤ) = ((p ^ e : ℕ) : ℤ) * ((q : ℕ) : ℤ) := by exact_mod_cast hmul.symm
            rw [hc]; ring
          rw [heq, mul_comm, mul_zsmul, hxZ, smul_zero]
        exact_mod_cast this
      exact ih q hqlt hqne
        (fun r hr hrq => H r hr (hrq.trans hqdvd)) hqkill

end TateCohomology
