/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import CFT.RepresentationTheory.Homological.ContCohomology.PadicUnitAbsorption

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow


/-!
# The torsion base-change bridge `X ⊗ ℤ_p ≅ X(p)`

For a **torsion** abelian group `X` and a prime `p`, base change along
`ℤ → ℤ_[p]` identifies `ℤ_[p] ⊗[ℤ] X` with the discrete `p`-primary component
`AddCommGroup.primaryComponent X p` (the elements of finite `p`-power order).
This is the standard fact that `ℤ_[p]` "sees" only the `p`-part of a torsion
group: prime-to-`p` torsion is killed (a prime-to-`p` integer is a unit in
`ℤ_[p]`), while `p`-power torsion is preserved.

This module is greenfield reusable infrastructure (no analog in Mathlib). It is
consumed by the degree-`1` `p`-adic ↔ `primaryComponent` bridge for the
profinite Tate groups (`dual-5-3-1-1-2-2-2-1-1-2`) and is reusable for the
positive-degree torsion `p`-part identifications elsewhere in the duality layer.

## Main declarations

* `TateCohomology.torsionTensorPadicInv` — the `AddMonoidHom`
  `↥(primaryComponent X p) →+ (ℤ_[p] ⊗[ℤ] X)`, `y ↦ (1 : ℤ_[p]) ⊗ₜ (y : X)`.
* `TateCohomology.torsionTensorPadicEquiv` — the additive isomorphism
  `(ℤ_[p] ⊗[ℤ] X) ≃+ ↥(primaryComponent X p)` (inverse of `torsionTensorPadicInv`).
* `TateCohomology.torsionTensorPadicEquiv_symm_apply` — `simp` form of the inverse:
  `(torsionTensorPadicEquiv X hX p).symm y = (1 : ℤ_[p]) ⊗ₜ (y : X)`.
* `TateCohomology.torsionTensorPadicEquiv_naturality` — naturality against a `ℤ`-linear map
  `φ : X →ₗ[ℤ] Y`: the equivalence intertwines `LinearMap.lTensor ℤ_[p] φ` with
  `primaryComponentMap φ.toAddMonoidHom p`.
-/

@[expose] public section

-- blueprint.tex profinite-cohom:topology (X ⊗ ℤ_p ≅ X(p) for torsion X)
-- blueprint.tex cf:tate-les-lc (p-primary component functor on torsion groups)

namespace TateCohomology

open scoped TensorProduct
open ClassFieldTheory

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **The inverse map `y ↦ 1 ⊗ y`.** For any abelian group `X` and prime `p`,
this is the `AddMonoidHom` `↥(primaryComponent X p) →+ (ℤ_[p] ⊗[ℤ] X)` sending
`y` (in the `p`-primary component) to the simple tensor `(1 : ℤ_[p]) ⊗ₜ (y : X)`.
For torsion `X` it is bijective (`torsionTensorPadicEquiv`). -/
noncomputable def torsionTensorPadicInv (X : Type*) [AddCommGroup X] (p : ℕ) [Fact p.Prime] :
    AddCommGroup.primaryComponent X p →+ (ℤ_[p] ⊗[ℤ] X) :=
  ((TensorProduct.mk ℤ ℤ_[p] X 1).toAddMonoidHom).comp
    (AddCommGroup.primaryComponent X p).subtype

@[simp]
theorem torsionTensorPadicInv_apply (p : ℕ) [Fact p.Prime]
    (y : AddCommGroup.primaryComponent X p) :
    torsionTensorPadicInv X p y = (1 : ℤ_[p]) ⊗ₜ[ℤ] (y : X) := rfl

/-- **Prime-to-`p` torsion dies in `ℤ_[p] ⊗[ℤ] X`.** If `m • x = 0` for a natural
number `m` with `¬ p ∣ m`, then every simple tensor `s ⊗ₜ x` vanishes: `m` is a
unit in `ℤ_[p]` (`PadicUnitAbsorption.isUnit_natCast_of_not_dvd`), so `1 ⊗ₜ x` is
`m⁻¹ • (m ⊗ₜ x) = m⁻¹ • (1 ⊗ₜ m • x) = 0`. -/
theorem tmul_eq_zero_of_nsmul_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hpm : ¬ p ∣ m) (s : ℤ_[p]) {x : X} (hx : m • x = 0) : s ⊗ₜ[ℤ] x = 0 := by
  obtain ⟨mu, hmu⟩ := ContinuousCohomology.isUnit_natCast_of_not_dvd (p := p) hpm
  have hmx0 : (m : ℤ_[p]) ⊗ₜ[ℤ] x = 0 := by
    have castsmul : (m : ℤ_[p]) ⊗ₜ[ℤ] x = (1 : ℤ_[p]) ⊗ₜ[ℤ] (m • x) := by
      rw [← TensorProduct.smul_tmul]
      congr 1
      simp [nsmul_eq_mul]
    rw [castsmul, hx, TensorProduct.tmul_zero]
  have h1x : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0 := by
    have : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = (↑mu⁻¹ : ℤ_[p]) • ((m : ℤ_[p]) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', ← hmu, smul_eq_mul, Units.inv_mul]
    rw [this, hmx0, smul_zero]
  calc s ⊗ₜ[ℤ] x = s • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = 0 := by rw [h1x, smul_zero]

-- Long proof (~78 tactic lines).  Three questions (PORT_STANDARD §3 rule 7):
-- (1) Is the length necessary?  Yes: surjectivity is an induction over `ℤ_[p] ⊗[ℤ] X`
--     whose `tmul` case genuinely runs the two-step arithmetic of the statement — split
--     the torsion element `x` of order `n = p^a·m` by Bézout into a `p`-part and a
--     prime-to-`p` part, kill the second, and absorb the `ℤ_[p]`-scalar of the first
--     into `x` via the integer approximant `PadicInt.appr s a`.  Neither step is
--     bureaucratic and neither is available in Mathlib.
-- (2) A general lemma to extract, or a wrong construction?  A lemma: the prime-to-`p`
--     half ("`m • x = 0`, `¬ p ∣ m` ⟹ `s ⊗ₜ x = 0`") is independent of the Bézout
--     bookkeeping and is reusable in the duality layer, so it is now the standalone
--     `tmul_eq_zero_of_nsmul_eq_zero_of_not_dvd` above and this proof calls it (~15
--     lines removed).  The remaining `p`-part step is specific to the range subgroup of
--     `torsionTensorPadicInv` and would only be renamed by extraction.  The
--     construction (`torsionTensorPadicInv` = `1 ⊗ₜ ·` composed with the subtype
--     inclusion) is the right one: it is what makes the `appr` step a one-liner.
-- (3) Strategy suboptimal or circular?  Not circular (the extracted lemma is proved
--     from `PadicUnitAbsorption.isUnit_natCast_of_not_dvd` only, not from this
--     theorem).  The Bézout-plus-`appr` strategy is the standard one for `ℤ_[p] ⊗ X`.
/-- **Surjectivity of `torsionTensorPadicInv` for torsion `X`.** Every element of
`ℤ_[p] ⊗[ℤ] X` is `(1 : ℤ_[p]) ⊗ₜ y` for some `y` in the `p`-primary component.
The proof splits a simple tensor `s ⊗ₜ x` (with `x` of order `n = p^a·m`,
`p ∤ m`) via Bézout into a `p`-part (absorbed by a `ℤ_[p]`-integer approximant of
`s`) and a prime-to-`p` part (killed because `m` is a unit in `ℤ_[p]`). -/
theorem torsionTensorPadicInv_surjective (hX : IsAddTorsion X) (p : ℕ)
    [hp : Fact p.Prime] : Function.Surjective (torsionTensorPadicInv X p) := by
  -- A simple-tensor `n ⊗ₜ y` moves a nat-cast scalar across the ℤ-tensor.
  have castsmul : ∀ (n : ℕ) (y : X),
      (n : ℤ_[p]) ⊗ₜ[ℤ] y = (1 : ℤ_[p]) ⊗ₜ[ℤ] (n • y) := by
    intro n y
    rw [← TensorProduct.smul_tmul]
    congr 1
    simp [nsmul_eq_mul]
  -- It suffices to show every element lies in the range subgroup.
  rw [← AddMonoidHom.range_eq_top, AddSubgroup.eq_top_iff']
  intro z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => exact add_mem h₁ h₂
  | tmul s x =>
    -- Split `x` (order `n = p^a * m`, `p ∤ m`) into `p`-part `xp` and prime-to-`p` `xq`.
    set n := addOrderOf x with hn_def
    have hn0 : n ≠ 0 := by
      have : IsOfFinAddOrder x := hX x
      simpa [hn_def] using this.addOrderOf_pos.ne'
    have hnx : n • x = 0 := addOrderOf_nsmul_eq_zero x
    set a := n.factorization p with ha_def
    set m := ordCompl[p] n with hm_def
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hn0
    have hsplit : p ^ a * m = n := by
      have := Nat.ordProj_mul_ordCompl_eq_self n p
      simpa [ha_def, hm_def] using this
    -- Bézout over ℤ from coprimality of `p^a` and `m`.
    have hcopN : Nat.Coprime (p ^ a) m :=
      ((hp.out.coprime_iff_not_dvd).mpr hpm).pow_left a
    obtain ⟨u, v, huv⟩ := hcopN.isCoprime
    -- huv : u * ↑(p^a) + v * ↑m = 1
    set xp := (v * (m : ℤ)) • x with hxp_def
    set xq := (u * ((p ^ a : ℕ) : ℤ)) • x with hxq_def
    have hxsum : x = xp + xq := by
      rw [hxp_def, hxq_def, ← add_zsmul]
      have : v * (m : ℤ) + u * ((p ^ a : ℕ) : ℤ) = 1 := by
        push_cast at huv ⊢; linarith [huv]
      rw [this, one_zsmul]
    -- `↑n • x = 0` as a ℤ-smul.
    have hnxZ : ((n : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul]; exact hnx
    -- `xp` is killed by `p^a`, hence lies in `X(p)`.
    have hpa_xp : (p ^ a : ℕ) • xp = 0 := by
      rw [← natCast_zsmul, hxp_def, smul_smul]
      have hscal : ((p ^ a : ℕ) : ℤ) * (v * (m : ℤ)) = v * ((n : ℕ) : ℤ) := by
        rw [← hsplit]; push_cast; ring
      rw [hscal, ← smul_smul, hnxZ, smul_zero]
    have hxp_mem : xp ∈ AddCommGroup.primaryComponent X p :=
      (AddCommGroup.mem_primaryComponent).mpr ⟨a, hpa_xp⟩
    -- `xq` is killed by `m`.
    have hm_xq : (m : ℤ) • xq = 0 := by
      rw [hxq_def, smul_smul]
      have hscal : (m : ℤ) * (u * ((p ^ a : ℕ) : ℤ)) = u * ((n : ℕ) : ℤ) := by
        rw [← hsplit]; push_cast; ring
      rw [hscal, ← smul_smul, hnxZ, smul_zero]
    -- `s ⊗ₜ xq = 0`: `m` is a unit in `ℤ_[p]` (extracted lemma).
    have hsxq : s ⊗ₜ[ℤ] xq = 0 :=
      tmul_eq_zero_of_nsmul_eq_zero_of_not_dvd hpm s
        (by rw [← natCast_zsmul]; exact hm_xq)
    -- `s ⊗ₜ xp ∈ range`.
    have hsxp : s ⊗ₜ[ℤ] xp ∈ (torsionTensorPadicInv X p).range := by
      -- Decompose `s = ↑(appr s a) + p^a * w`.
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec a s)
      have hs : s = ((PadicInt.appr s a : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ a * w := by
        linear_combination hw
      rw [hs, TensorProduct.add_tmul]
      apply add_mem
      · -- `↑(appr s a) ⊗ₜ xp = torsionTensorPadicInv ⟨(appr s a) • xp, _⟩`.
        rw [castsmul (PadicInt.appr s a) xp]
        refine ⟨⟨(PadicInt.appr s a) • xp, ?_⟩, ?_⟩
        · exact nsmul_mem hxp_mem _
        · exact torsionTensorPadicInv_apply p _
      · -- `(p^a * w) ⊗ₜ xp = 0`.
        have hcast : (p : ℤ_[p]) ^ a * w = (p ^ a : ℕ) • w := by
          rw [nsmul_eq_mul]; push_cast; ring
        rw [hcast, TensorProduct.smul_tmul, hpa_xp, TensorProduct.tmul_zero]
        exact zero_mem _
    -- Assemble: `s ⊗ₜ x = s ⊗ₜ xp + s ⊗ₜ xq ∈ range`.
    rw [hxsum, TensorProduct.tmul_add]
    exact add_mem hsxp (hsxq ▸ zero_mem _)

-- Long proof (~55 tactic lines).  Three questions (PORT_STANDARD §3 rule 7):
-- (1) Is the length necessary?  Yes: the proof transports `1 ⊗ₜ y = 0` along the
--     cyclic submodule `ℤ ⧸ (b) ↪ X` generated by `y` (flatness of `ℤ_[p]`), then
--     along `ℤ_[p] ⊗ (ℤ ⧸ I) ≅ ℤ_[p] ⧸ I•⊤`, and finally reads off that `(b : ℤ_[p])`
--     is a unit, so `b = 1`.  Each of the four transports is one `have`; there is no
--     repetition to compress.
-- (2) A general lemma to extract, or a wrong construction?  The only self-contained
--     step is "`(b : ℤ_[p])` a unit and `b ∣ p^k` ⟹ `b = 1`", three lines built from
--     `PadicInt.norm_natCast_eq_one_iff` and `Nat.eq_one_of_dvd_coprimes`; extracting
--     it would trade three lines for a declaration, so it stays inline.  No
--     construction is at fault — the definition unfolded nowhere here (after the
--     `change` was replaced by `Ideal.Quotient.mk_eq_mk` + `Submodule.liftQ_apply`
--     the residual defeq is Mathlib's quotient API only).
-- (3) Strategy suboptimal or circular?  Not circular (flatness and the
--     `tensorQuotEquivQuotSMul` bridge are Mathlib's).  The alternative — a direct
--     computation with `PadicInt.appr` — would re-prove flatness by hand and be longer.
/-- **Injectivity of `torsionTensorPadicInv` for torsion `X`.** If
`(1 : ℤ_[p]) ⊗ₜ (y : X) = 0` for `y` in the `p`-primary component, then `y = 0`.
Uses flatness of `ℤ_[p]` over `ℤ` (`ℤ_[p]` is `ℤ`-torsion-free and `ℤ` is a
Bézout domain) restricted to the cyclic subgroup `ℤ ∙ y ≅ ℤ/p^b`, where
`1 ⊗ y` corresponds to the nonzero generator of `ℤ_[p]/p^b ℤ_[p] ≅ ℤ/p^b`. -/
theorem torsionTensorPadicInv_injective (_hX : IsAddTorsion X) (p : ℕ)
    [hp : Fact p.Prime] : Function.Injective (torsionTensorPadicInv X p) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  rw [torsionTensorPadicInv_apply] at hy
  -- `hy : (1 : ℤ_[p]) ⊗ₜ (y : X) = 0`.
  set yX := (y : X) with hyX
  -- `yX` has finite `p`-power additive order `b`.
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp y.property
  set b := addOrderOf yX with hb
  have hbdvd : b ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  -- The cyclic module `ℤ ⧸ (b) →ₛ X`, `1 ↦ yX`, is injective.
  set I : Ideal ℤ := Ideal.span {(b : ℤ)} with hI
  have hker : LinearMap.ker (LinearMap.toSpanSingleton ℤ X yX) = I := by
    ext n
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hI,
      Ideal.mem_span_singleton]
    rw [hb, addOrderOf_dvd_iff_zsmul_eq_zero]
  set g : (ℤ ⧸ I) →ₗ[ℤ] X :=
    I.liftQ (LinearMap.toSpanSingleton ℤ X yX) hker.symm.le with hg
  have hg_inj : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' I _ hker.symm)
  -- `ℤ_[p]` is flat over `ℤ`, so `lTensor ℤ_[p] g` is injective.
  have hlt_inj := Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ_[p]) g hg_inj
  -- The generator `q = ↑(1) ∈ ℤ ⧸ I`; `g q = yX`.
  set q : ℤ ⧸ I := Ideal.Quotient.mk I 1 with hq
  have hgq : g q = yX := by
    rw [hg, hq, ← Ideal.Quotient.mk_eq_mk, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_zsmul]
  -- Transport `hy` through `lTensor g` and its injectivity: `1 ⊗ₜ q = 0`.
  have hlt0 : LinearMap.lTensor ℤ_[p] g ((1 : ℤ_[p]) ⊗ₜ[ℤ] q) = 0 := by
    rw [LinearMap.lTensor_tmul, hgq]; exact hy
  have h1q : (1 : ℤ_[p]) ⊗ₜ[ℤ] q = 0 := by
    apply hlt_inj; rw [hlt0, map_zero]
  -- Push through `ℤ_[p] ⊗ (ℤ ⧸ I) ≅ ℤ_[p] ⧸ (I • ⊤)`; the image is `mk 1`.
  have hmk : Submodule.Quotient.mk (p := I • (⊤ : Submodule ℤ ℤ_[p]))
      ((1 : ℤ) • (1 : ℤ_[p])) = 0 := by
    rw [← TensorProduct.tensorQuotEquivQuotSMul_tmul_mk I (1 : ℤ_[p]) (1 : ℤ),
      ← hq]
    exact (TensorProduct.tensorQuotEquivQuotSMul ℤ_[p] I).map_eq_zero_iff.mpr h1q
  simp only [one_smul] at hmk
  rw [Submodule.Quotient.mk_eq_zero] at hmk
  -- `hmk : (1 : ℤ_[p]) ∈ I • ⊤`, i.e. `(b : ℤ_[p])` is a unit.
  rw [hI, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmk
  obtain ⟨z, -, hz⟩ := hmk
  have hmul : (b : ℤ_[p]) * z = 1 := by rwa [zsmul_eq_mul, Int.cast_natCast] at hz
  have hunit : IsUnit (b : ℤ_[p]) := isUnit_iff_exists_inv.mpr ⟨z, hmul⟩
  -- A unit `ℕ`-cast in `ℤ_[p]` is coprime to `p`; with `b ∣ p^k` this forces `b = 1`.
  have hcop : Nat.Coprime p b :=
    PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp hunit)
  have hb1 : b = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left k hcop) hbdvd (dvd_refl b)
  -- `addOrderOf yX = 1`, so `yX = 0` and hence `y = 0`.
  have hyX0 : yX = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (hb.symm.trans hb1)
  exact Subtype.ext hyX0

/-- **Bijectivity of `torsionTensorPadicInv` for torsion `X`.** The packaging of
`torsionTensorPadicInv_injective` and `torsionTensorPadicInv_surjective` used to build
`torsionTensorPadicEquiv`: stating it as a `Function.Bijective` *theorem* (rather than
handing `AddEquiv.ofBijective` an anonymous `⟨_, _⟩` of type
`Injective _ ∧ Surjective _`) keeps the bridge's `ofBijective` argument well-typed at
`implicit` transparency, so the `simp` form below needs no defeq seam. -/
theorem torsionTensorPadicInv_bijective (hX : IsAddTorsion X) (p : ℕ) [Fact p.Prime] :
    Function.Bijective (torsionTensorPadicInv X p) :=
  ⟨torsionTensorPadicInv_injective hX p, torsionTensorPadicInv_surjective hX p⟩

/-- **The torsion base-change bridge `ℤ_[p] ⊗[ℤ] X ≃+ X(p)`.** For a torsion
abelian group `X` and a prime `p`, this is the additive isomorphism inverse to
`torsionTensorPadicInv X p` (`y ↦ (1 : ℤ_[p]) ⊗ₜ (y : X)`). -/
-- blueprint.tex profinite-cohom:topology (X ⊗ ℤ_p ≅ X(p) for torsion X)
noncomputable def torsionTensorPadicEquiv (X : Type*) [AddCommGroup X]
    (hX : IsAddTorsion X) (p : ℕ) [Fact p.Prime] :
    (ℤ_[p] ⊗[ℤ] X) ≃+ AddCommGroup.primaryComponent X p :=
  (AddEquiv.ofBijective (torsionTensorPadicInv X p)
    (torsionTensorPadicInv_bijective hX p)).symm

/-- The inverse of the bridge is the load-bearing simple-tensor formula
`y ↦ (1 : ℤ_[p]) ⊗ₜ (y : X)`. -/
@[simp]
theorem torsionTensorPadicEquiv_symm_apply (hX : IsAddTorsion X) (p : ℕ)
    [Fact p.Prime] (y : AddCommGroup.primaryComponent X p) :
    (torsionTensorPadicEquiv X hX p).symm y = (1 : ℤ_[p]) ⊗ₜ[ℤ] (y : X) := by
  rw [torsionTensorPadicEquiv, AddEquiv.symm_symm, AddEquiv.ofBijective_apply,
    torsionTensorPadicInv_apply]

/-- **Naturality of the torsion bridge.** For a `ℤ`-linear map `φ : X →ₗ[ℤ] Y`
with `X`, `Y` torsion, the bridge intertwines `LinearMap.lTensor ℤ_[p] φ` on
`ℤ_[p] ⊗[ℤ] X` with `primaryComponentMap φ.toAddMonoidHom p` on the `p`-primary
components. -/
-- blueprint.tex cf:tate-les-lc (p-primary component functor on torsion groups)
theorem torsionTensorPadicEquiv_naturality (hX : IsAddTorsion X)
    (hY : IsAddTorsion Y) (p : ℕ) [Fact p.Prime] (φ : X →ₗ[ℤ] Y)
    (t : ℤ_[p] ⊗[ℤ] X) :
    torsionTensorPadicEquiv Y hY p (LinearMap.lTensor ℤ_[p] φ t)
      = primaryComponentMap φ.toAddMonoidHom p (torsionTensorPadicEquiv X hX p t) := by
  -- Work on the `symm` side: `t = 1 ⊗ (e_X t : X)`.
  set eX := torsionTensorPadicEquiv X hX p
  set eY := torsionTensorPadicEquiv Y hY p
  have ht : t = (1 : ℤ_[p]) ⊗ₜ[ℤ] ((eX t : X)) := by
    have := (eX.symm_apply_apply t).symm
    rw [torsionTensorPadicEquiv_symm_apply] at this
    exact this
  apply eY.symm.injective
  rw [eY.symm_apply_apply, torsionTensorPadicEquiv_symm_apply]
  -- LHS = lTensor φ t = 1 ⊗ φ (eX t : X); RHS = 1 ⊗ φ (eX t : X).
  conv_lhs => rw [ht]
  rw [LinearMap.lTensor_tmul]
  rfl

end TateCohomology
