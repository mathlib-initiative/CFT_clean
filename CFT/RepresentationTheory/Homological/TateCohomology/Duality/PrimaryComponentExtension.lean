/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import CFT.RepresentationTheory.Homological.TateCohomology.SylowTransfer


/-!
# `p`-primary character extension with prime-to-`p` divisibility (`dual-5-1-3-4-2-1`)

Pure-algebra target-side step of the `i ≤ 0` `p`-primary surjectivity core of
blueprint `dual:abstract` (ii) Step 3.  For a (discrete) torsion abelian group `Z`,
a prime `p`, and any character `ψ` of the `p`-primary component
`Z(p) = AddCommGroup.primaryComponent Z p`, we extend `ψ` to a character `χ` of the
whole `Z` that (a) restricts to `ψ` on `Z(p)`, and (b) is `m`-divisible in the
character group for every `m` coprime to `p`.

The construction is `χ = ψ ∘ r`, where `r : Z →+ ↥Z(p)` is the retraction of `Z`
onto its `p`-primary component along the complementary prime-to-`p` torsion subgroup
`primeToP Z p` (the internal direct sum `Z = Z(p) ⊕ primeToP Z p`, built via
`Submodule.projectionOnto` after transporting the two `AddSubgroup`s to `ℤ`-submodules).
Divisibility uses that multiplication by `m` (coprime to `p`) is an automorphism of the
`p`-power-torsion group `Z(p)`.

Statement is generic in the target `AddCommGroup T`: it only uses additivity of `ψ`
(no divisibility of the target), so it applies to `QModZd` in
`CFT/Duality/GeneralBijectivityNonposPrimary.lean`.
-/

@[expose] public section
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 p-primary target character extension, divisible)

namespace TateCohomology.PrimaryComponentExtension

variable {Z : Type*} [AddCommGroup Z]

/-- The **prime-to-`p` torsion subgroup** of an abelian group `Z`: the elements
annihilated by some positive integer coprime to `p`.  It is the complement of the
`p`-primary component `AddCommGroup.primaryComponent Z p` in the internal direct-sum
decomposition of a torsion group. -/
def primeToP (Z : Type*) [AddCommGroup Z] (p : ℕ) : AddSubgroup Z where
  carrier := {g | ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ m • g = 0}
  zero_mem' := ⟨1, one_pos, Nat.coprime_one_left p, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm, hmp, hma⟩ ⟨n, hn, hnp, hnb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, hmp.mul_left hnp, ?_⟩
    have h1 : (m * n) • a = 0 := by rw [mul_comm, mul_smul, hma, smul_zero]
    have h2 : (m * n) • b = 0 := by rw [mul_smul, hnb, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  neg_mem' := by
    rintro a ⟨m, hm, hmp, hma⟩
    exact ⟨m, hm, hmp, by rw [smul_neg, hma, neg_zero]⟩
/-- Membership in `primeToP Z p`: the intended unfolding point of the definition (the API
lemma its consumers use instead of unfolding the `AddSubgroup` literal). -/
lemma mem_primeToP {p : ℕ} {g : Z} :
    g ∈ primeToP Z p ↔ ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ m • g = 0 := Iff.rfl

/-- Membership in the `ℤ`-submodule attached to an `AddSubgroup` is membership in the
subgroup (the transport `AddSubgroup.toIntSubmodule` does not change the carrier). -/
private lemma mem_toIntSubmodule {H : AddSubgroup Z} {x : Z} :
    x ∈ H.toIntSubmodule ↔ x ∈ H := Iff.rfl

/-- **Internal direct sum `Z = Z(p) ⊕ primeToP Z p`** for a torsion abelian group `Z`
and a prime `p`, as `ℤ`-submodules.  Extracted from the two character-extension
theorems below (both needed exactly this, together with the `p`-adic valuation
splitting of `addOrderOf z` it rests on). -/
-- Length (~35 lines, below the 40-line threshold after reuse): the `Disjoint` half is a call to
-- `TateCohomology.eq_zero_of_smul_eq_zero_of_mem_primaryComponent`
-- (`CFT/Foundations/SylowTransfer.lean`),
-- which is exactly it. What is left is the `Codisjoint` half: splitting `addOrderOf z = p ^ k * m'`
-- and one Bézout combination. That part is genuinely new — Mathlib has no primary-decomposition
-- lemma for a general torsion `AddCommGroup` (only `AddCommGroup.primaryComponent` itself), and
-- SylowTransfer only covers the `p`-primary side, not the complement. It is the general lemma
-- extracted out of the two character-extension theorems below, which repeated it verbatim in
-- `cft`; the strategy (order splitting) is the direct one and does not use those theorems.
theorem isCompl_primaryComponent_primeToP (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime) :
    IsCompl (AddCommGroup.primaryComponent Z p).toIntSubmodule (primeToP Z p).toIntSubmodule := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · -- disjoint: a `p`-power-torsion element killed by an `m` coprime to `p` is `0`
    -- (`TateCohomology.eq_zero_of_smul_eq_zero_of_mem_primaryComponent`)
    rw [Submodule.disjoint_def]
    intro x hxP hxT
    obtain ⟨m, -, hcopm, hmx⟩ := mem_primeToP.1 (mem_toIntSubmodule.1 hxT)
    exact eq_zero_of_smul_eq_zero_of_mem_primaryComponent p (mem_toIntSubmodule.1 hxP)
      (hp.coprime_iff_not_dvd.1 hcopm.symm) hmx
  · -- codisjoint: split `addOrderOf z = p ^ k * m'` with `¬ p ∣ m'` and use Bézout
    rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hn0 : 0 < addOrderOf z := addOrderOf_pos_iff.2 (htor z)
    obtain ⟨k, m', hmul, hndvd⟩ :
        ∃ k m', p ^ k * m' = addOrderOf z ∧ ¬ p ∣ m' :=
      ⟨(addOrderOf z).factorization p, ordCompl[p] (addOrderOf z),
        Nat.ordProj_mul_ordCompl_eq_self (addOrderOf z) p,
        Nat.not_dvd_ordCompl hp hn0.ne'⟩
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h | h
      · rw [h, mul_zero] at hmul; omega
      · exact h
    have hcopm' : Nat.Coprime m' p := (hp.coprime_iff_not_dvd.2 hndvd).symm
    have hcop : Nat.Coprime (p ^ k) m' := (hp.coprime_iff_not_dvd.2 hndvd).pow_left k
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    -- huv : u * ↑(p^k) + v * ↑m' = 1
    refine Submodule.mem_sup.2
      ⟨(v * (m' : ℤ)) • z, ?_, (u * (↑(p ^ k) : ℤ)) • z, ?_, ?_⟩
    · refine mem_toIntSubmodule.2 (AddCommGroup.mem_primaryComponent.2 ⟨k, ?_⟩)
      rw [← natCast_zsmul, smul_smul]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.1 ⟨v, by rw [← hmul]; push_cast; ring⟩
    · refine mem_toIntSubmodule.2 (mem_primeToP.2 ⟨m', hm'0, hcopm', ?_⟩)
      rw [← natCast_zsmul, smul_smul]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.1 ⟨u, by rw [← hmul]; push_cast; ring⟩
    · have hsum : v * (m' : ℤ) + u * (↑(p ^ k) : ℤ) = 1 := by linear_combination huv
      rw [← add_smul, hsum, one_smul]

/-- **The retraction onto the `p`-primary component.**  For a torsion abelian group `Z`
and a prime `p` there is an additive retraction `r : Z →+ ↥Z(p)`, i.e. one restricting to
the identity on `Z(p)`: the projection along the prime-to-`p` torsion complement
(`isCompl_primaryComponent_primeToP`).  Stated as an existence statement so that no new
definition — and hence no definitional seam — is introduced. -/
theorem exists_primaryRetraction (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime) :
    ∃ r : Z →+ ↥(AddCommGroup.primaryComponent Z p),
      ∀ y : ↥(AddCommGroup.primaryComponent Z p), r (y : Z) = y := by
  classical
  have hcompl := isCompl_primaryComponent_primeToP htor hp
  set proj := Submodule.projectionOnto (AddCommGroup.primaryComponent Z p).toIntSubmodule
    (primeToP Z p).toIntSubmodule hcompl with hproj
  refine ⟨AddMonoidHom.mk' (fun z => ⟨(proj z : Z), mem_toIntSubmodule.1 (proj z).property⟩)
    (fun a b => ?_), fun y => ?_⟩
  · refine Subtype.ext ?_
    simp only [map_add, AddMemClass.coe_add]
  · have hy : (y : Z) ∈ (AddCommGroup.primaryComponent Z p).toIntSubmodule :=
      mem_toIntSubmodule.2 y.property
    refine Subtype.ext ?_
    simp only [AddMonoidHom.mk'_apply]
    rw [Submodule.projectionOnto_apply_of_mem_left _ hy]

/-- **Multiplication by `m` coprime to `p` is an automorphism of a `p`-primary
component**.  This is `TateCohomology.primaryComponent_smul_bijective`
(`CFT/Foundations/SylowTransfer.lean`, already in the repository) packaged as an
`AddEquiv`; stated as an existence statement so that no definition — and hence no
definitional seam — is introduced.  Used by `exists_extension_pdivisible`, whose
divisibility half is exactly this statement. -/
theorem exists_addEquiv_nsmul {p : ℕ} (hp : p.Prime) {m : ℕ} (hmp : ¬ p ∣ m) :
    ∃ e : ↥(AddCommGroup.primaryComponent Z p) ≃+ ↥(AddCommGroup.primaryComponent Z p),
      ∀ x, e x = m • x := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (fun x => m • x) (fun a b => smul_add m a b))
    (primaryComponent_smul_bijective p hmp), fun _ => rfl⟩

/-- **`p`-primary character extension with prime-to-`p` divisibility** (pure algebra).
For a torsion abelian group `Z`, a prime `p` and any character `ψ` of the `p`-primary
component `Z(p)`, there is a character `χ` of `Z` restricting to `ψ` on `Z(p)` and
`m`-divisible in the character group for every `m` coprime to `p`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 p-primary target character extension, divisible)
theorem exists_extension_pdivisible {T : Type*} [AddCommGroup T]
    (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime)
    (ψ : ↥(AddCommGroup.primaryComponent Z p) →+ T) :
    ∃ χ : Z →+ T,
      (∀ y : ↥(AddCommGroup.primaryComponent Z p), χ (y : Z) = ψ y) ∧
      ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∃ χ' : Z →+ T, m • χ' = χ := by
  obtain ⟨r, hr⟩ := exists_primaryRetraction htor hp
  refine ⟨ψ.comp r, fun y => by rw [AddMonoidHom.comp_apply, hr y], ?_⟩
  intro m _ hmp
  -- `χ' = ψ ∘ e⁻¹ ∘ r` for `e = (m • ·)` on `Z(p)`, an automorphism since `¬ p ∣ m`
  obtain ⟨e, he⟩ := exists_addEquiv_nsmul (Z := Z) hp hmp
  refine ⟨ψ.comp (e.symm.toAddMonoidHom.comp r), ?_⟩
  ext z
  simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  rw [← map_nsmul, ← he, AddEquiv.apply_symm_apply]

/-- **`p`-primary character extension preserving `p`-power annihilation** (pure algebra;
the target-side extension step of the `i = 1` both-discrete `p`-primary surjectivity
core, blueprint `dual:abstract`(ii) Step 3, `i = 1`).  For a (discrete) torsion abelian
group `Z`, a prime `p`, and a character `ψ` of the `p`-primary component `Z(p)`, there is
a character `χ` of the whole `Z` that (a) restricts to `ψ` on `Z(p)`, and (b) is
annihilated by every power `p^b` that annihilates `ψ`.  Construction `χ = ψ ∘ r` for the
retraction `r : Z →+ ↥Z(p)` onto the `p`-primary component (along the prime-to-`p`
torsion complement): since `χ = ψ ∘ r`, any `p^b` annihilating `ψ` annihilates `χ`.
This is the torsion analog of `exists_extension_pdivisible`; unlike the `i ≤ 0` bridge
(profinite source, divisibility route) the degree-`1` seam has a DISCRETE source whose
`p`-part is `p`-power TORSION, so the character built must be `p`-power torsion, which
needs the target `p`-primary component finite (supplying the uniform exponent `p^b`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 both-discrete p-primary extension, torsion)
theorem exists_extension_ptorsion {T : Type*} [AddCommGroup T]
    (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime)
    (ψ : ↥(AddCommGroup.primaryComponent Z p) →+ T) :
    ∃ χ : Z →+ T,
      (∀ y : ↥(AddCommGroup.primaryComponent Z p), χ (y : Z) = ψ y) ∧
      ∀ b : ℕ, (p ^ b • ψ = 0) → p ^ b • χ = 0 := by
  obtain ⟨r, hr⟩ := exists_primaryRetraction htor hp
  refine ⟨ψ.comp r, fun y => by rw [AddMonoidHom.comp_apply, hr y], ?_⟩
  intro b hb
  ext z
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply, ← AddMonoidHom.nsmul_apply, hb,
    AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

end TateCohomology.PrimaryComponentExtension
