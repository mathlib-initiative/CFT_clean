/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import CFT.ClassFormations.ProfinitePSylow

/-!
# The canonical functorial `p`-Sylow projector of a finite abelian group

This module builds the choice-free, natural idempotent endomorphism onto the
`p`-primary component `AddCommGroup.primaryComponent H p` of a *finite* abelian
group `H`. It is the finite-layer input to the profinite `p`-Sylow retraction of
blueprint `\label{cf:tate-les-lc}`(iii) (blueprint.tex ~7570–7580): "on finite
layers the Sylow decomposition is preserved by any homomorphism".

## Construction

Write the exponent `n = AddMonoid.exponent H` as `n = p^k · m` with `p ∤ m`
(`k = n.factorization p`, `m = ordCompl[p] n`). Bézout gives integers `A, B` with
`p^k · A + m · B = 1`. The projector is multiplication by the integer

  `a = projConst p H := m · B`,

which satisfies `a ≡ 0 (mod m)` and `a ≡ 1 (mod p^k)`. Because `n • x = 0` for
every `x : H`, the endomorphism `x ↦ a • x` depends only on `a mod n`, and:

* it is **idempotent** (`a² ≡ a mod n`);
* its **range is `primaryComponent H p`**;
* it is the **identity on `primaryComponent H p`** (a retraction);
* it is **natural**: `f ∘ finitePSylowProjector p H = finitePSylowProjector p K ∘ f`
  for every `f : H →+ K` of finite abelian groups.

Naturality holds because any `f` sends an element of order dividing `n_H` to an
element whose order divides `gcd(n_H, n_K)`, on which the two integers `a_H` and
`a_K` act identically (they agree modulo the `p`-adic valuation and the
prime-to-`p` part of that order).

Unlike `CFT.ProfiniteCohomology.primaryProj` (a `Classical.choose`d retraction
into the subtype `↥(G)(p)`), this endomorphism `H →+ H` is *choice-free*: it is
literally multiplication by a Bézout integer, so functoriality in all
`AddMonoidHom`s is a direct computation.

## Reuse

* multiplication-by-`m`: plain `ℤ`-scalar action (`zsmul`).
* discrete `p`-primary component: `AddCommGroup.primaryComponent` (Mathlib).
-/

namespace CFT.ClassFormations

variable {p : ℕ}

/-- The canonical integer `a` such that multiplication by `a` is the `p`-Sylow
projector of a finite abelian group `H`: with `n = exp H = p^k · m` (`p ∤ m`) and
Bézout `p^k · A + m · B = 1`, we take `a = m · B`. Then `a ≡ 0 (mod m)` and
`a ≡ 1 (mod p^k)`. -/
-- blueprint.tex cf:tate-les-lc (iii) (~7570-7580): finite-layer Sylow projector
noncomputable def projConst (p : ℕ) (H : Type*) [AddCommGroup H] : ℤ :=
  ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) *
    Int.gcdB ((p ^ (AddMonoid.exponent H).factorization p : ℕ) : ℤ)
      ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)

-- Transparent wrapper (a closed-form integer: `ordCompl[p] (exp H) * Int.gcdB …`, no
-- recursion and no proof content): tagged so the Bézout proofs below need no defeq marker
-- to see through it (port standard rule 2).
attribute [implicit_reducible] projConst

section Spec

variable {H : Type*} [AddCommGroup H] [Finite H]

private theorem exp_ne_zero : AddMonoid.exponent H ≠ 0 :=
  AddMonoid.exponent_ne_zero_of_finite

/-- Bézout / defining specification of `projConst`: `m ∣ a` and `p^k ∣ a - 1`,
where `n = exp H = p^k · m`. -/
theorem projConst_spec (hp : p.Prime) :
    ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) ∣ projConst p H ∧
      ((p : ℤ) ^ (AddMonoid.exponent H).factorization p) ∣ (projConst p H - 1) := by
  set n := AddMonoid.exponent H with hn
  set k := n.factorization p with hk
  set m := ordCompl[p] n with hm
  have hn0 : n ≠ 0 := exp_ne_zero
  have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hcop : Nat.Coprime (p ^ k) m :=
    (Nat.Coprime.pow_left k ((hp.coprime_iff_not_dvd).mpr hndvd))
  have hbez : (1 : ℤ) = ((p ^ k : ℕ) : ℤ) * Int.gcdA ((p ^ k : ℕ) : ℤ) (m : ℤ)
      + (m : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) (m : ℤ) := by
    have hgab := Int.gcd_eq_gcd_ab ((p ^ k : ℕ) : ℤ) (m : ℤ)
    have hg1 : Int.gcd ((p ^ k : ℕ) : ℤ) (m : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [hg1] at hgab; exact_mod_cast hgab
  refine ⟨⟨Int.gcdB ((p ^ k : ℕ) : ℤ) (m : ℤ), rfl⟩, ?_⟩
  refine ⟨- Int.gcdA ((p ^ k : ℕ) : ℤ) (m : ℤ), ?_⟩
  have hproj : projConst p H = (m : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) (m : ℤ) := rfl
  have hpk : (((p ^ k : ℕ) : ℤ)) = (p : ℤ) ^ k := by push_cast; ring
  rw [hproj, ← hpk, mul_neg]; linarith [hbez]

end Spec

/-- **The canonical `p`-Sylow projector of a finite abelian group.**
Multiplication by the integer `projConst p H`; idempotent with range the
`p`-primary component and identity on it. See `finitePSylowProjector_apply`. -/
-- blueprint.tex cf:tate-les-lc (iii) (~7570-7580): finite-layer Sylow projector
noncomputable def finitePSylowProjector (p : ℕ) (H : Type*) [AddCommGroup H] :
    H →+ H where
  toFun x := projConst p H • x
  map_zero' := smul_zero _
  map_add' a b := smul_add _ a b

-- Transparent wrapper (the bundled `AddMonoidHom` of `x ↦ projConst p H • x`;
-- `finitePSylowProjector_apply` is its API lemma): tagged so proofs need no defeq marker
-- to see through it (port standard rule 2).
attribute [implicit_reducible] finitePSylowProjector

@[simp]
theorem finitePSylowProjector_apply (p : ℕ) {H : Type*} [AddCommGroup H] (x : H) :
    finitePSylowProjector p H x = projConst p H • x := rfl

section Properties

variable {H : Type*} [AddCommGroup H] [Finite H]

omit [Finite H] in
private theorem exp_nsmul (x : H) : (AddMonoid.exponent H : ℤ) • x = 0 := by
  rw [natCast_zsmul]; exact AddMonoid.exponent_nsmul_eq_zero x

omit [Finite H] in
private theorem exp_factorization :
    (AddMonoid.exponent H : ℤ)
      = (p : ℤ) ^ (AddMonoid.exponent H).factorization p
          * ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) := by
  have h : p ^ (AddMonoid.exponent H).factorization p
      * ordCompl[p] (AddMonoid.exponent H) = AddMonoid.exponent H :=
    Nat.ordProj_mul_ordCompl_eq_self _ p
  calc (AddMonoid.exponent H : ℤ)
      = ((p ^ (AddMonoid.exponent H).factorization p
            * ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) := by rw [h]
    _ = (p : ℤ) ^ (AddMonoid.exponent H).factorization p
          * ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) := by push_cast; ring

/-- If `p ^ j • x = 0` then `p ^ k • x = 0` where `k = (exp H).factorization p`,
because the (prime-power) additive order of `x` divides both `p ^ j` and `exp H`,
hence divides `p ^ k`. -/
theorem pow_factorization_smul_eq_zero (hp : p.Prime) {x : H} {j : ℕ}
    (hx : (p ^ j : ℕ) • x = 0) :
    (p ^ (AddMonoid.exponent H).factorization p : ℕ) • x = 0 := by
  set n := AddMonoid.exponent H with hn
  set k := n.factorization p with hk
  have hn0 : n ≠ 0 := exp_ne_zero
  have hdvd_pj : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pj
  have hdvd_n : addOrderOf x ∣ n := AddMonoid.addOrder_dvd_exponent x
  rw [hi] at hdvd_n
  have hik : i ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd_n
  have : addOrderOf x ∣ p ^ k := by rw [hi]; exact pow_dvd_pow p hik
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp this

/-- The projector is **idempotent**. -/
-- blueprint.tex cf:tate-les-lc (iii): idempotent
theorem finitePSylowProjector_idem (hp : p.Prime) (x : H) :
    finitePSylowProjector p H (finitePSylowProjector p H x)
      = finitePSylowProjector p H x := by
  simp only [finitePSylowProjector_apply, smul_smul]
  set k := (AddMonoid.exponent H).factorization p with hk
  obtain ⟨hmA, hpkA⟩ := projConst_spec (H := H) hp
  have hkey : (projConst p H * projConst p H - projConst p H) • x = 0 := by
    obtain ⟨s, hs⟩ := hmA
    obtain ⟨t, ht⟩ := hpkA
    have hfact : projConst p H * projConst p H - projConst p H
        = (AddMonoid.exponent H : ℤ) * (s * t) := by
      have hmul : projConst p H * (projConst p H - 1)
          = ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * s * ((p : ℤ) ^ k * t) := by
        rw [ht, hs]
      have heq : projConst p H * projConst p H - projConst p H
          = projConst p H * (projConst p H - 1) := by ring
      have hEP : ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * (p : ℤ) ^ k
          = (AddMonoid.exponent H : ℤ) := by
        have h : ordCompl[p] (AddMonoid.exponent H)
            * p ^ ((AddMonoid.exponent H).factorization p) = AddMonoid.exponent H := by
          rw [Nat.mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self _ p
        calc ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * (p : ℤ) ^ k
            = ((ordCompl[p] (AddMonoid.exponent H)
                * p ^ ((AddMonoid.exponent H).factorization p) : ℕ) : ℤ) := by
              rw [hk]; push_cast; ring
          _ = (AddMonoid.exponent H : ℤ) := by rw [h]
      rw [heq, hmul, show ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * s * ((p : ℤ) ^ k * t)
            = (((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * (p : ℤ) ^ k) * (s * t) from by ring,
        hEP]
    rw [hfact, mul_smul, exp_nsmul]
  rw [sub_smul, sub_eq_zero] at hkey
  exact hkey

/-- Multiplication by `projConst` lands in the `p`-primary component. -/
theorem projConst_smul_mem (hp : p.Prime) (x : H) :
    projConst p H • x ∈ AddCommGroup.primaryComponent H p := by
  set k := (AddMonoid.exponent H).factorization p with hk
  obtain ⟨hmA, _⟩ := projConst_spec (H := H) hp
  rw [AddCommGroup.mem_primaryComponent]
  refine ⟨k, ?_⟩
  obtain ⟨s, hs⟩ := hmA
  have hpm : ((p ^ k : ℕ) : ℤ) * ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)
      = (AddMonoid.exponent H : ℤ) := by
    rw [← Nat.cast_mul]
    congr 1
    rw [hk]; exact Nat.ordProj_mul_ordCompl_eq_self _ p
  have hcalc : (p ^ k : ℕ) • (projConst p H • x) = ((AddMonoid.exponent H : ℤ) * s) • x := by
    rw [hs, ← natCast_zsmul (n := p ^ k), smul_smul]
    congr 1
    rw [← mul_assoc, hpm]
  rw [hcalc, mul_smul, exp_nsmul]

/-- The projector is the **identity on the `p`-primary component**: for `x` with
`p ^ j • x = 0`, `projConst • x = x`. This is both the retraction property and,
combined with `projConst_smul_mem`, the range identification. -/
-- blueprint.tex cf:tate-les-lc (iii): retraction / identity on p-Sylow
theorem projConst_smul_of_mem (hp : p.Prime) {x : H}
    (hx : x ∈ AddCommGroup.primaryComponent H p) : projConst p H • x = x := by
  set k := (AddMonoid.exponent H).factorization p with hk
  obtain ⟨_, hpkA⟩ := projConst_spec (H := H) hp
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨j, hj⟩ := hx
  have hpk : (p ^ k : ℕ) • x = 0 := pow_factorization_smul_eq_zero hp hj
  obtain ⟨t, ht⟩ := hpkA
  have hpk' : ((p : ℤ) ^ k) • x = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul]; exact hpk
  have hval : projConst p H = 1 + (p : ℤ) ^ k * t := by linarith [ht]
  rw [hval, add_smul, one_smul, mul_smul, smul_comm, hpk', smul_zero, add_zero]

theorem finitePSylowProjector_idem_on_range (hp : p.Prime) {x : H}
    (hx : x ∈ AddCommGroup.primaryComponent H p) :
    finitePSylowProjector p H x = x := by
  rw [finitePSylowProjector_apply]; exact projConst_smul_of_mem hp hx

/-- **Range of the projector is the `p`-primary component** (blueprint
`cf:tate-les-lc`(iii)). -/
-- blueprint.tex cf:tate-les-lc (iii): range = primaryComponent
theorem finitePSylowProjector_range (hp : p.Prime) :
    (finitePSylowProjector p H).range = AddCommGroup.primaryComponent H p := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [finitePSylowProjector_apply]; exact projConst_smul_mem hp x
  · intro x hx
    exact ⟨x, by rw [finitePSylowProjector_apply]; exact projConst_smul_of_mem hp hx⟩

end Properties

section Naturality

variable {H K : Type*} [AddCommGroup H] [Finite H] [AddCommGroup K] [Finite K]

/-- `projConst p H • y = projConst p K • y` whenever the additive order of `y`
divides `exp H` (and, automatically, `exp K`). Both integers agree modulo the
`p`-adic valuation and the prime-to-`p` part of `addOrderOf y`. -/
theorem projConst_smul_eq (hp : p.Prime) {y : K}
    (hyH : addOrderOf y ∣ AddMonoid.exponent H) :
    projConst p H • y = projConst p K • y := by
  set t := addOrderOf y with ht
  have ht0 : t ≠ 0 := (addOrderOf_pos y).ne'
  have hyK : t ∣ AddMonoid.exponent K := AddMonoid.addOrder_dvd_exponent y
  obtain ⟨hmH, hpkH⟩ := projConst_spec (H := H) hp
  obtain ⟨hmK, hpkK⟩ := projConst_spec (H := K) hp
  set s := t.factorization p with hs
  set w := ordCompl[p] t with hw
  -- `p^s ∣ a_H - a_K`
  have hpsdvd : ((p : ℤ) ^ s) ∣ (projConst p H - projConst p K) := by
    have hsH : s ≤ (AddMonoid.exponent H).factorization p :=
      (Nat.factorization_le_iff_dvd ht0 exp_ne_zero).mpr hyH p
    have hsK : s ≤ (AddMonoid.exponent K).factorization p :=
      (Nat.factorization_le_iff_dvd ht0 exp_ne_zero).mpr hyK p
    have hH : ((p : ℤ) ^ s) ∣ (projConst p H - 1) := dvd_trans (pow_dvd_pow (p : ℤ) hsH) hpkH
    have hK : ((p : ℤ) ^ s) ∣ (projConst p K - 1) := dvd_trans (pow_dvd_pow (p : ℤ) hsK) hpkK
    have := dvd_sub hH hK
    simpa using this
  -- `w ∣ a_H - a_K`
  have hwp : ¬ p ∣ w := Nat.not_dvd_ordCompl hp ht0
  have hwt : w ∣ t := Nat.ordCompl_dvd t p
  have hcop2H : Nat.Coprime w (ordProj[p] (AddMonoid.exponent H)) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hwp).symm)
  have hcop2K : Nat.Coprime w (ordProj[p] (AddMonoid.exponent K)) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hwp).symm)
  have hwmH : w ∣ ordCompl[p] (AddMonoid.exponent H) :=
    hcop2H.dvd_of_dvd_mul_left
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hwt.trans hyH)
  have hwmK : w ∣ ordCompl[p] (AddMonoid.exponent K) :=
    hcop2K.dvd_of_dvd_mul_left
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hwt.trans hyK)
  have hwdvd : ((w : ℤ)) ∣ (projConst p H - projConst p K) := by
    have hH : ((w : ℤ)) ∣ projConst p H :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hwmH) hmH
    have hK : ((w : ℤ)) ∣ projConst p K :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hwmK) hmK
    exact dvd_sub hH hK
  -- combine: `t = p^s * w ∣ a_H - a_K`
  have htdvd : ((t : ℤ)) ∣ (projConst p H - projConst p K) := by
    have hcopnat : Nat.Coprime (p ^ s) w :=
      Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd.mpr hwp))
    have hcoprime : IsCoprime ((p : ℤ) ^ s) ((w : ℤ)) := by
      have := (Nat.isCoprime_iff_coprime (m := p ^ s) (n := w)).mpr hcopnat
      simpa using this
    have hmul : ((p : ℤ) ^ s) * (w : ℤ) ∣ (projConst p H - projConst p K) :=
      hcoprime.mul_dvd hpsdvd hwdvd
    have htfac : ((t : ℤ)) = ((p : ℤ) ^ s) * (w : ℤ) := by
      have hnat : (p ^ s) * w = t := Nat.ordProj_mul_ordCompl_eq_self t p
      rw [← hnat]; push_cast; ring
    rw [htfac]; exact hmul
  -- conclude
  have hzero : ((projConst p H - projConst p K)) • y = 0 := by
    obtain ⟨c, hc⟩ := htdvd
    rw [hc, mul_comm, mul_smul]
    have hty : ((t : ℤ)) • y = 0 := by rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero y
    rw [hty, smul_zero]
  rw [sub_smul, sub_eq_zero] at hzero
  exact hzero

/-- **Naturality of the finite-abelian `p`-Sylow projector** (blueprint
`cf:tate-les-lc`(iii), ~7570–7580): every homomorphism of finite abelian groups
commutes with the projector, `f ∘ finitePSylowProjector p H
= finitePSylowProjector p K ∘ f`. -/
-- blueprint.tex cf:tate-les-lc (iii): Sylow decomposition preserved by all homs
theorem finitePSylowProjector_naturality (hp : p.Prime) (f : H →+ K) :
    f.comp (finitePSylowProjector p H)
      = (finitePSylowProjector p K).comp f := by
  ext x
  simp only [AddMonoidHom.comp_apply, finitePSylowProjector_apply]
  rw [map_zsmul]
  exact projConst_smul_eq (H := H) (K := K) hp
    ((addOrderOf_map_dvd f x).trans (AddMonoid.addOrder_dvd_exponent x))

end Naturality

section MRoot

/-!
### `m`-th roots on a finite abelian `p`-group

For `m` coprime to `p`, multiplication by `m` is a bijection on the `p`-primary
component of a finite abelian group, so every `p`-primary element has a unique
`m`-th root. We produce it choice-free as multiplication by a Bézout integer
`mrootConst p m H`, the exact analogue of `projConst`: with `n = exp H = p^k · c`
(`p ∤ c`) and Bézout `p^k · A + (m·c) · B = 1`, we take `mrootConst = c · B`, so
`c ∣ mrootConst` and `p^k ∣ m · mrootConst - 1`. The last relation makes
multiplication by `m` undo multiplication by `mrootConst` on the `p`-primary
component, and the two divisibilities give the same naturality (`mrootConst_smul_eq`)
that `projConst` enjoys, so the layerwise roots assemble on an inverse limit. -/

/-- The canonical integer whose scalar action is an `m`-th root on the `p`-primary
component of a finite abelian group `H`, for `m` coprime to `p`: with
`n = exp H = p^k · c` (`p ∤ c`) and Bézout `p^k · A + (m·c) · B = 1`, we take
`mrootConst p m H = c · B`. Then `c ∣ mrootConst` and `p^k ∣ m · mrootConst - 1`. -/
-- blueprint.tex cf:tate-les-lc (iii): m-divisibility of the p-Sylow component
noncomputable def mrootConst (p m : ℕ) (H : Type*) [AddCommGroup H] : ℤ :=
  ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) *
    Int.gcdB ((p ^ (AddMonoid.exponent H).factorization p : ℕ) : ℤ)
      ((m * ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)

-- Transparent wrapper (a closed-form integer, the `m`-analogue of `projConst`):
-- tagged so the Bézout proofs below need no defeq marker to see through it
-- (port standard rule 2).
attribute [implicit_reducible] mrootConst

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]

/-- Bézout / defining specification of `mrootConst`: `c ∣ a` and
`p^k ∣ m·a - 1`, where `n = exp H = p^k · c`. -/
theorem mrootConst_spec [Finite H] (hp : p.Prime) {m : ℕ} (hpm : ¬ p ∣ m) :
    ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) ∣ mrootConst p m H ∧
      ((p : ℤ) ^ (AddMonoid.exponent H).factorization p)
        ∣ ((m : ℤ) * mrootConst p m H - 1) := by
  have hn0 : AddMonoid.exponent H ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  set k := (AddMonoid.exponent H).factorization p with hk
  set mc := ordCompl[p] (AddMonoid.exponent H) with hmc
  have hpmc : ¬ p ∣ mc := Nat.not_dvd_ordCompl hp hn0
  have hcop : Nat.Coprime (p ^ k) (m * mc) :=
    ((hp.coprime_iff_not_dvd.mpr hpm).pow_left k).mul_right
      ((hp.coprime_iff_not_dvd.mpr hpmc).pow_left k)
  have hbez : ((p ^ k : ℕ) : ℤ) * Int.gcdA ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ)
      + ((m * mc : ℕ) : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ) = 1 := by
    have hgab := Int.gcd_eq_gcd_ab ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ)
    have hg1 : Int.gcd ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [hg1] at hgab; exact_mod_cast hgab.symm
  have hmroot : mrootConst p m H
      = (mc : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmroot]; exact dvd_mul_right _ _
  · have key : (m : ℤ) * mrootConst p m H - 1
        = ((p ^ k : ℕ) : ℤ) * (- Int.gcdA ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ)) := by
      rw [hmroot]
      have hmm : (m : ℤ) * ((mc : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ))
          = ((m * mc : ℕ) : ℤ) * Int.gcdB ((p ^ k : ℕ) : ℤ) ((m * mc : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; ring
      rw [hmm]; linarith [hbez]
    rw [show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; ring, key]
    exact dvd_mul_right _ _

/-- On the `p`-primary component, multiplication by `m` undoes multiplication by
`mrootConst p m H`: it is a genuine `m`-th root. -/
theorem nsmul_mrootConst_smul_of_mem [Finite H] (hp : p.Prime) {m : ℕ} (hpm : ¬ p ∣ m)
    {x : H} (hx : x ∈ AddCommGroup.primaryComponent H p) :
    m • (mrootConst p m H • x) = x := by
  obtain ⟨_, hpk2⟩ := mrootConst_spec (H := H) hp hpm
  set k := (AddMonoid.exponent H).factorization p with hk
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨j, hj⟩ := hx
  have hpkx : (p ^ k : ℕ) • x = 0 := pow_factorization_smul_eq_zero hp hj
  have hpk' : ((p : ℤ) ^ k) • x = 0 := by
    have h : ((p ^ k : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hpkx
    rwa [show ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k by push_cast; ring] at h
  obtain ⟨t, ht⟩ := hpk2
  have hval : (m : ℤ) * mrootConst p m H = 1 + (p : ℤ) ^ k * t := by linarith [ht]
  rw [← natCast_zsmul (n := m) (mrootConst p m H • x), smul_smul, hval, add_smul, one_smul,
    mul_comm ((p : ℤ) ^ k) t, mul_smul, hpk', smul_zero, add_zero]

/-- `mrootConst p m H • y = mrootConst p m K • y` whenever the additive order of
`y` divides `exp H` (and, automatically, `exp K`): same naturality as `projConst`,
so layerwise `m`-th roots assemble along transition maps. -/
theorem mrootConst_smul_eq [Finite H] [Finite K] (hp : p.Prime) {m : ℕ} (hpm : ¬ p ∣ m)
    {y : K} (hyH : addOrderOf y ∣ AddMonoid.exponent H) :
    mrootConst p m H • y = mrootConst p m K • y := by
  set t := addOrderOf y with ht
  have ht0 : t ≠ 0 := (addOrderOf_pos y).ne'
  have hyK : t ∣ AddMonoid.exponent K := AddMonoid.addOrder_dvd_exponent y
  obtain ⟨hmH, hpkH⟩ := mrootConst_spec (H := H) hp hpm
  obtain ⟨hmK, hpkK⟩ := mrootConst_spec (H := K) hp hpm
  set s := t.factorization p with hs
  set w := ordCompl[p] t with hw
  -- `p^s ∣ dH - dK`
  have hpsdvd : ((p : ℤ) ^ s) ∣ (mrootConst p m H - mrootConst p m K) := by
    have hsH : s ≤ (AddMonoid.exponent H).factorization p :=
      (Nat.factorization_le_iff_dvd ht0 exp_ne_zero).mpr hyH p
    have hsK : s ≤ (AddMonoid.exponent K).factorization p :=
      (Nat.factorization_le_iff_dvd ht0 exp_ne_zero).mpr hyK p
    have hH : ((p : ℤ) ^ s) ∣ ((m : ℤ) * mrootConst p m H - 1) :=
      dvd_trans (pow_dvd_pow (p : ℤ) hsH) hpkH
    have hK : ((p : ℤ) ^ s) ∣ ((m : ℤ) * mrootConst p m K - 1) :=
      dvd_trans (pow_dvd_pow (p : ℤ) hsK) hpkK
    have hmdiff : ((p : ℤ) ^ s) ∣ (m : ℤ) * (mrootConst p m H - mrootConst p m K) := by
      have hd := dvd_sub hH hK
      have heq : ((m : ℤ) * mrootConst p m H - 1) - ((m : ℤ) * mrootConst p m K - 1)
          = (m : ℤ) * (mrootConst p m H - mrootConst p m K) := by ring
      rwa [heq] at hd
    have hcopr : IsCoprime ((p : ℤ) ^ s) (m : ℤ) := by
      have hcn : Nat.Coprime (p ^ s) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left s
      have := (Nat.isCoprime_iff_coprime (m := p ^ s) (n := m)).mpr hcn
      simpa using this
    exact hcopr.dvd_of_dvd_mul_left hmdiff
  -- `w ∣ dH - dK`
  have hwp : ¬ p ∣ w := Nat.not_dvd_ordCompl hp ht0
  have hwt : w ∣ t := Nat.ordCompl_dvd t p
  have hcop2H : Nat.Coprime w (ordProj[p] (AddMonoid.exponent H)) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hwp).symm)
  have hcop2K : Nat.Coprime w (ordProj[p] (AddMonoid.exponent K)) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hwp).symm)
  have hwmH : w ∣ ordCompl[p] (AddMonoid.exponent H) :=
    hcop2H.dvd_of_dvd_mul_left
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hwt.trans hyH)
  have hwmK : w ∣ ordCompl[p] (AddMonoid.exponent K) :=
    hcop2K.dvd_of_dvd_mul_left
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hwt.trans hyK)
  have hwdvd : ((w : ℤ)) ∣ (mrootConst p m H - mrootConst p m K) := by
    have hH : ((w : ℤ)) ∣ mrootConst p m H :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hwmH) hmH
    have hK : ((w : ℤ)) ∣ mrootConst p m K :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hwmK) hmK
    exact dvd_sub hH hK
  -- combine: `t = p^s * w ∣ dH - dK`
  have htdvd : ((t : ℤ)) ∣ (mrootConst p m H - mrootConst p m K) := by
    have hcopnat : Nat.Coprime (p ^ s) w :=
      Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd.mpr hwp))
    have hcoprime : IsCoprime ((p : ℤ) ^ s) ((w : ℤ)) := by
      have := (Nat.isCoprime_iff_coprime (m := p ^ s) (n := w)).mpr hcopnat
      simpa using this
    have hmul : ((p : ℤ) ^ s) * (w : ℤ) ∣ (mrootConst p m H - mrootConst p m K) :=
      hcoprime.mul_dvd hpsdvd hwdvd
    have htfac : ((t : ℤ)) = ((p : ℤ) ^ s) * (w : ℤ) := by
      have hnat : (p ^ s) * w = t := Nat.ordProj_mul_ordCompl_eq_self t p
      rw [← hnat]; push_cast; ring
    rw [htfac]; exact hmul
  have hzero : ((mrootConst p m H - mrootConst p m K)) • y = 0 := by
    obtain ⟨c, hc⟩ := htdvd
    rw [hc, mul_comm, mul_smul]
    have hty : ((t : ℤ)) • y = 0 := by rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero y
    rw [hty, smul_zero]
  rw [sub_smul, sub_eq_zero] at hzero
  exact hzero

end MRoot

section PkRoot

/-!
### `pᵏ`-th roots on the prime-to-`p` part of a finite abelian group

The *dual* of the `MRoot` section.  On the prime-to-`p` part of a finite abelian
group `H` (elements `z` killed by the `p`-Sylow projector, `projConst p H • z = 0`,
equivalently of order coprime to `p`) multiplication by `pᵏ` is a bijection, so
every such `z` has a unique `pᵏ`-th root.  We produce it choice-free as
multiplication by the Bézout integer `pkrootConst p k H`: with
`c = ordCompl[p] (exp H)` (`p ∤ c`), Bézout gives `pᵏ · A + c · B = 1`, and we take
`pkrootConst = A`, so `c ∣ pᵏ · pkrootConst - 1`.  On the prime-to-`p` part
(`c • z = 0`) this makes `pᵏ • (pkrootConst • z) = z`.  The single divisibility
gives the same *naturality* on prime-to-`p` elements (`pkrootConst_smul_eq`) that
`projConst` / `mrootConst` enjoy, so the layerwise `pᵏ`-th roots assemble along the
transition maps of an inverse limit — the exact complement of `retLimitHom_mdvd`.

This is sublemma (A) of the prime-to-`p` half of the boundary splitting
`δ⁰ = δ⁰(p) ⊕ δ⁰(p')` (blueprint.tex ~7620–7642, `\label{cf:tate-les-lc}`(iii),
task `class-formations-6-5-5-4-2-2-1-1-1-1-1`). -/

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]

/-- An element killed by the `p`-Sylow projector has **prime-to-`p` order**: if
`projConst p H • z = 0` then `p ∤ addOrderOf z`.  (Its order divides `projConst`,
hence would be divisible by `p` only if `p ∣ projConst`; but `projConst ≡ 1`
mod `p` on the `p`-part, forcing `p ∣ 1`.) -/
-- blueprint.tex cf:tate-les-lc (iii): prime-to-p part = ker of the Sylow projector
theorem not_dvd_addOrderOf_of_projConst_smul_eq_zero [Finite H] (hp : p.Prime) {z : H}
    (hz : projConst p H • z = 0) : ¬ p ∣ addOrderOf z := by
  intro hpo
  have hn0 : AddMonoid.exponent H ≠ 0 := exp_ne_zero
  have ho : (addOrderOf z : ℤ) ∣ projConst p H := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  have hpP : (p : ℤ) ∣ projConst p H :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpo) ho
  have hon : addOrderOf z ∣ AddMonoid.exponent H := AddMonoid.addOrder_dvd_exponent z
  have hpn : p ∣ AddMonoid.exponent H := hpo.trans hon
  have hk0 : 1 ≤ (AddMonoid.exponent H).factorization p := by
    have hp1 : p ^ 1 ∣ AddMonoid.exponent H := by simpa using hpn
    exact (hp.pow_dvd_iff_le_factorization hn0).mp hp1
  obtain ⟨_, hpk⟩ := projConst_spec (H := H) hp
  have hp1 : (p : ℤ) ∣ projConst p H - 1 :=
    dvd_trans (dvd_pow_self (p : ℤ)
      (by omega : (AddMonoid.exponent H).factorization p ≠ 0)) hpk
  have hpone : (p : ℤ) ∣ 1 := by
    have := dvd_sub hpP hp1
    simpa using this
  have : p ∣ 1 := by exact_mod_cast hpone
  exact hp.ne_one (Nat.dvd_one.mp this)

/-- The prime-to-`p` cofactor `c = ordCompl[p] (exp H)` annihilates any element
killed by the `p`-Sylow projector: `projConst p H • z = 0 → c • z = 0`.  (Such `z`
has order coprime to `p`, so its order divides `c`.) -/
-- blueprint.tex cf:tate-les-lc (iii): prime-to-p part is annihilated by ordCompl[p]
theorem ordCompl_smul_eq_zero [Finite H] (hp : p.Prime) {z : H}
    (hz : projConst p H • z = 0) :
    (ordCompl[p] (AddMonoid.exponent H)) • z = 0 := by
  have hpo : ¬ p ∣ addOrderOf z := not_dvd_addOrderOf_of_projConst_smul_eq_zero hp hz
  have hon : addOrderOf z ∣ AddMonoid.exponent H := AddMonoid.addOrder_dvd_exponent z
  have hcop : Nat.Coprime (addOrderOf z) (ordProj[p] (AddMonoid.exponent H)) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hpo).symm)
  have hdvd : addOrderOf z ∣ ordCompl[p] (AddMonoid.exponent H) :=
    hcop.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hon)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- The canonical integer whose scalar action is a `pᵏ`-th root on the
prime-to-`p` part of a finite abelian group `H`: with `c = ordCompl[p] (exp H)`
(`p ∤ c`) and Bézout `pᵏ · A + c · B = 1`, we take `pkrootConst p k H = A`. Then
`c ∣ pᵏ · pkrootConst - 1`. -/
-- blueprint.tex cf:tate-les-lc (iii): pᵏ-divisibility of the prime-to-p part
noncomputable def pkrootConst (p k : ℕ) (H : Type*) [AddCommGroup H] : ℤ :=
  Int.gcdA ((p ^ k : ℕ) : ℤ) ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)

-- Transparent wrapper (a closed-form integer: one `Int.gcdA` application):
-- tagged so the Bézout proofs below need no defeq marker to see through it
-- (port standard rule 2).
attribute [implicit_reducible] pkrootConst

/-- Bézout / defining specification of `pkrootConst`: `c ∣ pᵏ · pkrootConst - 1`,
where `c = ordCompl[p] (exp H)`. -/
theorem pkrootConst_spec [Finite H] (hp : p.Prime) {k : ℕ} :
    ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)
      ∣ ((p : ℤ) ^ k * pkrootConst p k H - 1) := by
  have hn0 : AddMonoid.exponent H ≠ 0 := exp_ne_zero
  have hpc : ¬ p ∣ ordCompl[p] (AddMonoid.exponent H) := Nat.not_dvd_ordCompl hp hn0
  have hcop : Nat.Coprime (p ^ k) (ordCompl[p] (AddMonoid.exponent H)) :=
    (hp.coprime_iff_not_dvd.mpr hpc).pow_left k
  have hbez := Int.gcd_eq_gcd_ab ((p ^ k : ℕ) : ℤ)
    ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ)
  have hg1 : Int.gcd ((p ^ k : ℕ) : ℤ) ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  rw [hg1, Nat.cast_one] at hbez
  -- hbez : (1 : ℤ) = ↑(p^k) * gcdA + ↑c * gcdB
  refine ⟨- Int.gcdB ((p ^ k : ℕ) : ℤ) ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ), ?_⟩
  have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
  have hdef : pkrootConst p k H
      = Int.gcdA ((p ^ k : ℕ) : ℤ) ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) := rfl
  rw [hdef, ← hpk, mul_neg]
  linarith [hbez]

/-- On the prime-to-`p` part, multiplication by `pᵏ` undoes multiplication by
`pkrootConst p k H`: it is a genuine `pᵏ`-th root. -/
-- blueprint.tex cf:tate-les-lc (iii): pᵏ-root on the prime-to-p part
theorem nsmul_pkrootConst_smul_of_projConst_smul_eq_zero [Finite H] (hp : p.Prime) {k : ℕ}
    {z : H} (hz : projConst p H • z = 0) :
    (p ^ k) • (pkrootConst p k H • z) = z := by
  have hc0 : ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) • z = 0 := by
    rw [natCast_zsmul]; exact ordCompl_smul_eq_zero hp hz
  obtain ⟨t, ht⟩ := pkrootConst_spec (H := H) (k := k) hp
  have hval : (p : ℤ) ^ k * pkrootConst p k H
      = 1 + ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) * t := by linarith [ht]
  rw [← natCast_zsmul (n := p ^ k) (pkrootConst p k H • z), smul_smul,
    show ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k by push_cast; ring, hval, add_smul, one_smul,
    mul_comm ((ordCompl[p] (AddMonoid.exponent H) : ℕ) : ℤ) t, mul_smul, hc0, smul_zero,
    add_zero]

/-- `pkrootConst p k H • y = pkrootConst p k K • y` whenever `y` has prime-to-`p`
order dividing `exp H` (and, automatically, `exp K`): the roots agree on the
prime-to-`p` part, so layerwise `pᵏ`-th roots assemble along transition maps. -/
theorem pkrootConst_smul_eq [Finite H] [Finite K] (hp : p.Prime) {k : ℕ}
    {y : K} (hyp : ¬ p ∣ addOrderOf y)
    (hyH : addOrderOf y ∣ AddMonoid.exponent H) :
    pkrootConst p k H • y = pkrootConst p k K • y := by
  set t := addOrderOf y with ht
  have hyK : t ∣ AddMonoid.exponent K := AddMonoid.addOrder_dvd_exponent y
  have htcop : Nat.Coprime t p := (hp.coprime_iff_not_dvd.mpr hyp).symm
  have htcH : t ∣ ordCompl[p] (AddMonoid.exponent H) := by
    have hcop : Nat.Coprime t (ordProj[p] (AddMonoid.exponent H)) := htcop.pow_right _
    exact hcop.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hyH)
  have htcK : t ∣ ordCompl[p] (AddMonoid.exponent K) := by
    have hcop : Nat.Coprime t (ordProj[p] (AddMonoid.exponent K)) := htcop.pow_right _
    exact hcop.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hyK)
  have hH : (t : ℤ) ∣ ((p : ℤ) ^ k * pkrootConst p k H - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr htcH) (pkrootConst_spec (H := H) (k := k) hp)
  have hK : (t : ℤ) ∣ ((p : ℤ) ^ k * pkrootConst p k K - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr htcK) (pkrootConst_spec (H := K) (k := k) hp)
  have htdiff : (t : ℤ) ∣ (p : ℤ) ^ k * (pkrootConst p k H - pkrootConst p k K) := by
    have hd := dvd_sub hH hK
    have heq : ((p : ℤ) ^ k * pkrootConst p k H - 1) - ((p : ℤ) ^ k * pkrootConst p k K - 1)
        = (p : ℤ) ^ k * (pkrootConst p k H - pkrootConst p k K) := by ring
    rwa [heq] at hd
  have hcopr : IsCoprime ((p : ℤ) ^ k) (t : ℤ) := by
    have hcn : Nat.Coprime (p ^ k) t := (hp.coprime_iff_not_dvd.mpr hyp).pow_left k
    have := (Nat.isCoprime_iff_coprime (m := p ^ k) (n := t)).mpr hcn
    simpa using this
  have htdvd : (t : ℤ) ∣ (pkrootConst p k H - pkrootConst p k K) :=
    hcopr.symm.dvd_of_dvd_mul_left htdiff
  have hzero : (pkrootConst p k H - pkrootConst p k K) • y = 0 := by
    obtain ⟨w, hw⟩ := htdvd
    rw [hw, mul_comm, mul_smul]
    have hty : (t : ℤ) • y = 0 := by rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero y
    rw [hty, smul_zero]
  rw [sub_smul, sub_eq_zero] at hzero
  exact hzero

end PkRoot

end CFT.ClassFormations
