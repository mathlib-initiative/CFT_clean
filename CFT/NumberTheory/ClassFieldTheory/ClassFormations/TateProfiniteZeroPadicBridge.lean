/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteZeroInvLim

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# The degree-`0` `p`-adic bridge iso `Ĥ⁰(G,A)(p) ≃+ A^G ⊗ ℤ_p`

This module builds the **degree-`0` `p`-adic bridge**
(`profinite-cohom:topology` (ii), the isomorphism `Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`):
for a finitely generated discrete `A : Rep ℤ G` and a prime `p` with
`p^∞ ∣ #G`, an additive equivalence

    tateProfiniteZeroPSylow_padic_bridge :
      ↥(abelianProfinitePSylow p ↥(tateProfinite A 0)) ≃+ ↥(tateProfinitePadicZero A p) .

## The `p`-Sylow of a profinite inverse limit is `invLimPrimary`

The main mathematical content is the abstract identification
`abelianProfinitePSylow p ↥(invLim B_) ≃+ invLimPrimary B_ p`
for an inverse system `B_ : Λ → AddSubgroup B` of finite-index subgroups
(the norm filtration): the **prime-to-`p`-divisible subgroup**
`X(p) = ⋂_{p∤m} m•X` of the profinite limit `X = varprojlim B/B_λ` is exactly the
inverse limit `varprojlim (B/B_λ)(p)` of the (finite) `p`-primary quotients.
This is NOT the abstract `AddCommGroup.primaryComponent` of the limit (see the
design note in `TateProfiniteZeroInvLim.lean`).

The two directions both reduce to the finite-layer fact that multiplication by
`m` (coprime to `p`) is a bijection of the finite `p`-primary component
`(B/B_λ)(p)`:

* **forward** (`X(p) ⊆ invLimPrimary`): if a thread is `m`-divisible for every
  `m` coprime to `p`, each layer component is `m`-divisible, hence lies in the
  finite `p`-Sylow `= (B/B_λ)(p)` (`abelianProfinitePSylow_eq_primaryComponent`);
* **backward** (`invLimPrimary ⊆ X(p)`): given a compatible thread of `p`-primary
  layer components and `m` coprime to `p`, invert `m•` layerwise (bijective on
  each finite `(B/B_λ)(p)`); uniqueness of the layerwise inverse makes the inverse
  thread compatible again, giving an `m`-th "root" in the limit.

Then the concrete degree-`0` bridge chains this with the existing isos
`tateProfinite_zero_addEquiv_invLim` and
`tateProfinitePadicZero_invLimPrimary_addEquiv`.
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:norm-padic-cofinal
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace ContinuousCohomology

open ClassFieldTheory

/-! ## Finite-layer core: `m•` is a bijection of the `p`-primary component -/

section FiniteLayer

variable {Q : Type*} [AddCommGroup Q] {p : ℕ}

/-- **Injectivity of `m•` on the `p`-primary component.** If `x` is `p`-primary
(`pᵏ • x = 0`) and `m` is coprime to `p`, then `m • x = 0` forces `x = 0`: a Bézout
combination `a·m + b·pᵏ = 1` recovers `x = a•(m•x) + b•(pᵏ•x) = 0`. -/
-- blueprint.tex profinite-cohom:norm-padic-cofinal (m coprime to p is invertible on the p-part)
theorem nsmul_primary_eq_zero (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) {x : Q}
    (hx : x ∈ AddCommGroup.primaryComponent Q p) (h : m • x = 0) : x = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨k, hk⟩ := hx
  have hcop : Nat.Coprime m (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hm).symm).pow_right _
  set c : ℤ := Int.gcdA (m : ℤ) ((p ^ k : ℕ) : ℤ) with hc
  set d : ℤ := Int.gcdB (m : ℤ) ((p ^ k : ℕ) : ℤ) with hd
  have hbez : (1 : ℤ) = (m : ℤ) * c + ((p ^ k : ℕ) : ℤ) * d := by
    have hgab := Int.gcd_eq_gcd_ab (m : ℤ) ((p ^ k : ℕ) : ℤ)
    have hg1 : Int.gcd (m : ℤ) ((p ^ k : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [hg1] at hgab
    simpa [hc, hd] using hgab
  have hx1 : x = ((m : ℤ) * c + ((p ^ k : ℕ) : ℤ) * d) • x := by
    rw [← hbez, one_zsmul]
  rw [hx1, add_zsmul, mul_comm (m : ℤ) c, mul_zsmul, mul_comm (((p ^ k : ℕ) : ℤ)) d, mul_zsmul]
  have h1 : ((m : ℤ)) • x = 0 := by rw [natCast_zsmul]; exact h
  have h2 : (((p ^ k : ℕ) : ℤ)) • x = 0 := by rw [natCast_zsmul]; exact hk
  rw [h1, h2, smul_zero, smul_zero, add_zero]

/-- **`m•` restricted to the finite `p`-primary component** as an endomorphism of
the (finite) subtype `↥((Q)(p))`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the `codRestrict` of the composite
-- `nsmulAddMonoidHom m ∘ subtype`.
@[implicit_reducible]
noncomputable def nsmulPrimaryEndo (Q : Type*) [AddCommGroup Q] (p m : ℕ) :
    ↥(AddCommGroup.primaryComponent Q p) →+ ↥(AddCommGroup.primaryComponent Q p) :=
  ((nsmulAddMonoidHom m).comp (AddCommGroup.primaryComponent Q p).subtype).codRestrict
    _ (fun x => map_mem_primaryComponent (nsmulAddMonoidHom m) p x.property)

@[simp]
theorem nsmulPrimaryEndo_coe (Q : Type*) [AddCommGroup Q] (p m : ℕ)
    (x : ↥(AddCommGroup.primaryComponent Q p)) :
    ((nsmulPrimaryEndo Q p m x) : Q) = m • (x : Q) :=
  rfl

/-- **`m•` is bijective on the finite `p`-primary component** (`m` coprime to
`p`). Injectivity is `nsmul_primary_eq_zero`; surjectivity follows since the
component is finite. -/
-- blueprint.tex profinite-cohom:norm-padic-cofinal
-- (m coprime to p is an automorphism of the p-part)
theorem nsmulPrimaryEndo_bijective [Finite Q] (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) :
    Function.Bijective (nsmulPrimaryEndo Q p m) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  apply Subtype.ext
  have hd : ((nsmulPrimaryEndo Q p m a) : Q) = ((nsmulPrimaryEndo Q p m b) : Q) :=
    congrArg Subtype.val hab
  simp only [nsmulPrimaryEndo_coe] at hd
  have : m • ((a : Q) - (b : Q)) = 0 := by rw [smul_sub, hd, sub_self]
  have hmem : (a : Q) - (b : Q) ∈ AddCommGroup.primaryComponent Q p :=
    sub_mem a.property b.property
  have := nsmul_primary_eq_zero hp hm hmem this
  rwa [sub_eq_zero] at this

end FiniteLayer

/-! ## The `p`-Sylow of `invLim` equals `invLimPrimary` -/

section InvLimPSylow

variable {B : Type*} [AddCommGroup B] {Λ : Type*} (B_ : Λ → AddSubgroup B)
  (p : ℕ) [Fact p.Prime] [∀ l, Finite (B ⧸ B_ l)]

open ClassFieldTheory

/-- The transition map `B ⧸ B_ l →+ B ⧸ B_ m` for `B_ l ≤ B_ m` (identity of
`B`), matching the compatibility conditions cutting out `invLim`/`invLimPrimary`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the known map `QuotientAddGroup.map (B_ l) (B_
-- m) (AddMonoidHom.id B) _`.
@[implicit_reducible]
noncomputable def bTrans {l m : Λ} (h : B_ l ≤ B_ m) :
    (B ⧸ B_ l) →+ (B ⧸ B_ m) :=
  QuotientAddGroup.map (B_ l) (B_ m) (AddMonoidHom.id B)
    (by rw [AddSubgroup.comap_id]; exact h)

omit [∀ l, Finite (B ⧸ B_ l)] in
theorem mem_invLim_iff' (f : ∀ l, B ⧸ B_ l) :
    f ∈ invLim B_ ↔ ∀ l m (h : B_ l ≤ B_ m), bTrans B_ h (f l) = f m :=
  Iff.rfl

omit [Fact p.Prime] [∀ l, Finite (B ⧸ B_ l)] in
theorem mem_invLimPrimary_iff'
    (g : ∀ l, ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p)) :
    g ∈ invLimPrimary B_ p
      ↔ ∀ l m (h : B_ l ≤ B_ m), bTrans B_ h (g l : B ⧸ B_ l) = (g m : B ⧸ B_ m) :=
  Iff.rfl

variable {B_ p}

omit [∀ l, Finite (B ⧸ B_ l)] in
/-- Coercion of an `↥(invLim B_)` element commutes with `nsmul`, componentwise. -/
theorem invLim_coe_nsmul (Y : ↥(invLim B_)) (m : ℕ) (l : Λ) :
    ((m • Y : ↥(invLim B_)) : ∀ l, B ⧸ B_ l) l = m • (Y : ∀ l, B ⧸ B_ l) l := by
  induction m with
  | zero => simp
  | succ n ih => simp [succ_nsmul]

/-- **Forward membership.** A layer component of a prime-to-`p`-divisible thread
is `p`-primary. -/
theorem invLim_pSylow_component_primary
    (X : ↥(abelianProfinitePSylow p ↥(invLim B_))) (l : Λ) :
    (X.val.val l) ∈ AddCommGroup.primaryComponent (B ⧸ B_ l) p := by
  have hp : p.Prime := Fact.out
  have hX := (mem_abelianProfinitePSylow).mp X.property
  have hmem : (X.val.val l) ∈ abelianProfinitePSylow p (B ⧸ B_ l) := by
    rw [mem_abelianProfinitePSylow]
    intro m hm hpm
    obtain ⟨Y, hY⟩ := hX m hm hpm
    refine ⟨Y.val l, ?_⟩
    have hc : ((m • Y : ↥(invLim B_)) : ∀ l, B ⧸ B_ l) l = X.val.val l := by rw [hY]
    rw [invLim_coe_nsmul] at hc
    exact hc
  rwa [abelianProfinitePSylow_eq_primaryComponent hp] at hmem

/-- The forward thread lies in `invLimPrimary`: compatibility is inherited from
`X.val ∈ invLim`. -/
theorem invLim_pSylow_forward_mem
    (X : ↥(abelianProfinitePSylow p ↥(invLim B_))) :
    (fun l => (⟨X.val.val l, invLim_pSylow_component_primary X l⟩ :
        ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p))) ∈ invLimPrimary B_ p := by
  rw [mem_invLimPrimary_iff']
  intro l m h
  exact (mem_invLim_iff' B_ X.val.val).mp X.val.property l m h

omit [Fact p.Prime] [∀ l, Finite (B ⧸ B_ l)] in
/-- Layerwise `m`-th roots of a compatible `p`-primary thread are compatible: for `m` coprime
to `p`, if `bTrans (m • y_l) = m • y_{m'}` then `bTrans y_l = y_{m'}`, since `m•` is
injective on `p`-primary elements (`nsmul_primary_eq_zero`). -/
theorem bTrans_eq_of_nsmul_eq (hp : p.Prime) {m : ℕ} (hpm : ¬ p ∣ m) {l m' : Λ}
    (h : B_ l ≤ B_ m') (yl : ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p))
    (ym : ↥(AddCommGroup.primaryComponent (B ⧸ B_ m') p))
    (key : bTrans B_ h (m • (yl : B ⧸ B_ l)) = m • (ym : B ⧸ B_ m')) :
    bTrans B_ h (yl : B ⧸ B_ l) = (ym : B ⧸ B_ m') := by
  have hsub : bTrans B_ h (yl : B ⧸ B_ l) - (ym : B ⧸ B_ m') = 0 := by
    apply nsmul_primary_eq_zero hp hpm
      (sub_mem (map_mem_primaryComponent (bTrans B_ h) p yl.property) ym.property)
    rw [smul_sub, ← map_nsmul, key, sub_self]
  rwa [sub_eq_zero] at hsub

/-- **Backward membership (the profinite `p`-Sylow crux).** The coerced thread of
a compatible family of `p`-primary layer components lies in the prime-to-`p`-
divisible subgroup `abelianProfinitePSylow p ↥(invLim B_)`: for each `m` coprime
to `p`, invert `m•` on each finite `(B/B_λ)(p)`; uniqueness of the layerwise
inverse makes the inverse thread compatible again. -/
-- blueprint.tex profinite-cohom:norm-padic-cofinal (invLimPrimary ⊆ X(p))
theorem invLimPrimary_coe_mem_pSylow (g : ↥(invLimPrimary B_ p))
    (hg_invLim : (fun l => (g.val l : B ⧸ B_ l)) ∈ invLim B_) :
    (⟨fun l => (g.val l : B ⧸ B_ l), hg_invLim⟩ : ↥(invLim B_))
      ∈ abelianProfinitePSylow p ↥(invLim B_) := by
  classical
  have hp : p.Prime := Fact.out
  rw [mem_abelianProfinitePSylow]
  intro m hm hpm
  -- Layerwise inverse of `m•` on the finite `p`-primary component.
  have hbij : ∀ l, Function.Bijective (nsmulPrimaryEndo (B ⧸ B_ l) p m) :=
    fun l => nsmulPrimaryEndo_bijective hp hpm
  -- Choose `y_l ∈ (B/B_l)(p)` with `m • y_l = g_l`.
  choose y hy using fun l => (hbij l).surjective (g.val l)
  -- Compatibility of the inverse thread, via injectivity of `m•`.
  have hcompat : ∀ l m' (h : B_ l ≤ B_ m'),
      bTrans B_ h (y l : B ⧸ B_ l) = (y m' : B ⧸ B_ m') := by
    intro l m' h
    -- cancel `m•` on the `p`-primary component, using the compatibility of `g`
    refine bTrans_eq_of_nsmul_eq hp hpm h (y l) (y m') ?_
    have hL : m • (y l : B ⧸ B_ l) = (g.val l : B ⧸ B_ l) := by
      have := congrArg Subtype.val (hy l); simpa [nsmulPrimaryEndo_coe] using this
    have hR : m • (y m' : B ⧸ B_ m') = (g.val m' : B ⧸ B_ m') := by
      have := congrArg Subtype.val (hy m'); simpa [nsmulPrimaryEndo_coe] using this
    rw [hL, hR]
    exact (mem_invLimPrimary_iff' B_ p g.val).mp g.property l m' h
  -- Assemble the preimage in `invLim`.
  refine ⟨⟨fun l => (y l : B ⧸ B_ l), (mem_invLim_iff' B_ _).mpr hcompat⟩, ?_⟩
  apply Subtype.ext
  funext l
  rw [invLim_coe_nsmul]
  have := congrArg Subtype.val (hy l)
  simpa [nsmulPrimaryEndo_coe] using this

variable (B_ p)

/-- **The `p`-Sylow of the profinite inverse limit is `invLimPrimary`.**
`abelianProfinitePSylow p ↥(invLim B_) ≃+ invLimPrimary B_ p`: the prime-to-`p`-
divisible subgroup of `X = varprojlim B/B_λ` equals `varprojlim (B/B_λ)(p)`. -/
-- blueprint.tex profinite-cohom:topology (ii) / profinite-cohom:norm-padic-cofinal
-- `@[implicit_reducible]`: a transparent wrapper — an `AddEquiv` literal whose `toFun`/`invFun` are
-- subtype repackagings; the rest are Prop fields.
@[implicit_reducible]
noncomputable def invLimPSylow_addEquiv_invLimPrimary :
    ↥(abelianProfinitePSylow p ↥(invLim B_)) ≃+ ↥(invLimPrimary B_ p) where
  toFun X := ⟨fun l => ⟨X.val.val l, invLim_pSylow_component_primary X l⟩,
    invLim_pSylow_forward_mem X⟩
  invFun g := ⟨⟨fun l => (g.val l : B ⧸ B_ l),
      (mem_invLim_iff' B_ _).mpr (fun l m h => (mem_invLimPrimary_iff' B_ p g.val).mp g.property l m
          h)⟩,
    invLimPrimary_coe_mem_pSylow g _⟩
  left_inv X := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv g := by apply Subtype.ext; funext l; apply Subtype.ext; rfl
  map_add' X Y := by
    apply Subtype.ext; funext l; apply Subtype.ext; rfl

end InvLimPSylow

/-! ## Transport of the `p`-Sylow along an additive equivalence -/

/-- **`p`-Sylow restriction of an `AddMonoidHom`.** For `f : X →+ Y`, the induced
map on `p`-Sylow subgroups `X(p) →+ Y(p)`, built from
`map_mem_abelianProfinitePSylow` (`f` sends the `p`-Sylow into the `p`-Sylow). -/
-- blueprint.tex profinite-cohom:topology (ii)
-- `@[implicit_reducible]`: a transparent wrapper — an `AddMonoidHom` literal `x ↦ ⟨f x, _⟩`; the
-- rest are Prop fields.
@[implicit_reducible]
def pSylowRestrict {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) :
    ↥(ClassFieldTheory.abelianProfinitePSylow p X)
      →+ ↥(ClassFieldTheory.abelianProfinitePSylow p Y) where
  toFun x := ⟨f x, ClassFieldTheory.map_mem_abelianProfinitePSylow f p x.property⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

/-- **`p`-Sylow transported along an `AddEquiv`.** For `e : X ≃+ Y`, the `p`-Sylow
subgroups correspond: `X(p) ≃+ Y(p)`, via `map_mem_abelianProfinitePSylow` on `e`
and `e.symm`. -/
-- `@[implicit_reducible]`: a transparent wrapper — an `AddEquiv` literal `x ↦ ⟨e x, _⟩`, `y ↦
-- ⟨e.symm y, _⟩`; the rest are Prop fields.
@[implicit_reducible]
noncomputable def abelianProfinitePSylow_congr {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (p : ℕ) (e : X ≃+ Y) :
    ↥(ClassFieldTheory.abelianProfinitePSylow p X)
      ≃+ ↥(ClassFieldTheory.abelianProfinitePSylow p Y) where
  toFun x := ⟨e x, ClassFieldTheory.map_mem_abelianProfinitePSylow e.toAddMonoidHom p x.property⟩
  invFun y := ⟨e.symm y,
    ClassFieldTheory.map_mem_abelianProfinitePSylow e.symm.toAddMonoidHom p y.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

/-! ## The concrete degree-`0` `p`-adic bridge -/

section Bridge

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- The norm-filtration layers `A^G ⧸ N_{G/V} A^V` of a finitely generated `A : Rep ℤ G` are
finite: they are the degree-`0` Tate layers, finite by `finite_tateProfiniteLayer`. Shared by
the bridge and its naturality squares. -/
theorem finite_invariants_quot_normFiltration (A : Rep.{0} ℤ G) [Module.Finite ℤ A]
    (l : OpenNormalSubgroup G) :
    Finite (↥(@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 A.ρ) ⧸ normFiltration A l) := by
  have := finite_tateProfiniteLayer A l 0
  exact Finite.of_equiv _ (tateProfiniteLayerZeroIso A l).toLinearEquiv.toEquiv

/-- **The degree-`0` `p`-adic bridge** (`profinite-cohom:topology` (ii)): for a
finitely generated discrete `A : Rep ℤ G` and a prime `p` with `p^∞ ∣ #G`,

    ↥(abelianProfinitePSylow p ↥(tateProfinite A 0)) ≃+ ↥(tateProfinitePadicZero A p) .

The `p`-Sylow of the degree-`0` profinite Tate group `Ĥ⁰(G,A)` is identified with
its blueprint `p`-part `A^G ⊗ ℤ_p`, by chaining:
* the inverse-limit model `tateProfinite_zero_addEquiv_invLim` (transported to the
  `p`-Sylow via `abelianProfinitePSylow_congr`);
* the profinite `p`-Sylow lemma `invLimPSylow_addEquiv_invLimPrimary`
  (`abelianProfinitePSylow p ↥(invLim (normFiltration A)) ≃+ invLimPrimary … p`);
* the `p`-adic identification `tateProfinitePadicZero_invLimPrimary_addEquiv`
  (`invLimPrimary (normFiltration A) p ≃+ A^G ⊗ ℤ_p`), applied backwards. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:norm-padic-cofinal
-- `@[implicit_reducible]`: a transparent wrapper — the composite `e₁.trans (e₂.trans e₃.symm)` of
-- three named equivs.
@[implicit_reducible]
noncomputable def tateProfiniteZeroPSylow_padic_bridge
    (A : Rep ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ↥(ClassFieldTheory.abelianProfinitePSylow p ↥(tateProfinite A 0))
      ≃+ ↥(tateProfinitePadicZero A p) := by
  haveI hfin : ∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 A.ρ) ⧸ normFiltration A l) :=
    finite_invariants_quot_normFiltration A
  exact (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A)).trans
    ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p).trans
      (tateProfinitePadicZero_invLimPrimary_addEquiv A hd p hG).symm)

/-- The bridge applied to `y` is the composite of its three factors. The layer-finiteness
instance is a hypothesis (a `Prop`), so any instance the caller has agrees with the one the
`def` builds internally. -/
theorem tateProfiniteZeroPSylow_padic_bridge_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    [∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 A.ρ) ⧸ normFiltration A l)]
    (y : ↥(ClassFieldTheory.abelianProfinitePSylow p ↥(tateProfinite A 0))) :
    tateProfiniteZeroPSylow_padic_bridge A hd p hG y
      = (tateProfinitePadicZero_invLimPrimary_addEquiv A hd p hG).symm
          ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p)
            (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) y)) :=
  rfl

end Bridge

/-! ## Naturality of the norm filtration and componentwise induced maps

The `q_*` naturality of the degree-`0` `p`-adic bridge is stated in terms of the
componentwise maps `invLimNormMap`/`invLimPrimaryMap`. We build them here, first
establishing that the invariants map preserves the norm filtration
(`normFiltration_map_le`), then packaging the induced maps.
-/

/-! ### Componentwise induced maps on inverse limits (coefficient-free layer) -/

section InducedInvLim

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C] {Λ : Type*}

/-- The layer map `B ⧸ B_l → C ⧸ C_l` induced by an `AddMonoidHom φ : B →+ C`
carrying each filtration layer into the target layer. -/
-- `@[implicit_reducible]`: a transparent wrapper — the known map `QuotientAddGroup.map (B_ l) (C_
-- l) φ _`.
@[implicit_reducible]
noncomputable def invLimLayerMap (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l) (l : Λ) :
    (B ⧸ B_ l) →+ (C ⧸ C_ l) :=
  QuotientAddGroup.map (B_ l) (C_ l) φ (AddSubgroup.map_le_iff_le_comap.mp (hφ l))

@[simp] theorem invLimLayerMap_mk (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l) (l : Λ) (b : B) :
    invLimLayerMap B_ C_ φ hφ l (QuotientAddGroup.mk b) = QuotientAddGroup.mk (φ b) :=
  rfl

/-- The componentwise map `↥(invLim B_) →+ ↥(invLim C_)` induced by `φ`, using the
layer maps `invLimLayerMap`. Transition-compatibility holds because
`QuotientAddGroup.map (AddMonoidHom.id) …` commutes with the induced layer maps;
the proof reduces the two components to a common representative via directedness of
the filtration. -/
-- `@[implicit_reducible]`: a transparent wrapper — the `codRestrict` of a composite of known maps
-- (`AddMonoidHom.pi`, `Pi.evalAddMonoidHom`, `subtype`).
@[implicit_reducible]
noncomputable def invLimInducedHom (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l)
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) :
    ↥(invLim B_) →+ ↥(invLim C_) :=
  ((AddMonoidHom.pi fun l =>
      (invLimLayerMap B_ C_ φ hφ l).comp (Pi.evalAddMonoidHom _ l)).comp
      (invLim B_).subtype).codRestrict (invLim C_) (by
    rintro ⟨F, hF⟩ l m h
    change QuotientAddGroup.map (C_ l) (C_ m) (AddMonoidHom.id C) _
        (invLimLayerMap B_ C_ φ hφ l (F l)) = invLimLayerMap B_ C_ φ hφ m (F m)
    obtain ⟨n, hnl, hnm⟩ := hdir l m
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (F n)
    have hFl : (QuotientAddGroup.mk c : B ⧸ B_ l) = F l := by
      have := hF n l hnl
      rw [← hc, QuotientAddGroup.map_mk] at this
      simpa using this
    have hFm : (QuotientAddGroup.mk c : B ⧸ B_ m) = F m := by
      have := hF n m hnm
      rw [← hc, QuotientAddGroup.map_mk] at this
      simpa using this
    rw [← hFl, ← hFm]
    simp [QuotientAddGroup.map_mk])

@[simp] theorem invLimInducedHom_coe (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l)
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) (x : ↥(invLim B_)) (l : Λ) :
    ((invLimInducedHom B_ C_ φ hφ hdir x : ∀ l, C ⧸ C_ l) l)
      = invLimLayerMap B_ C_ φ hφ l ((x : ∀ l, B ⧸ B_ l) l) := rfl

theorem primaryComponentMap_coe {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) (x : ↥(AddCommGroup.primaryComponent X p)) :
    ((primaryComponentMap f p x : Y)) = f (x : X) := rfl

/-- The primary-component restriction of `invLimInducedHom`, mapping
`↥(invLimPrimary B_ p) →+ ↥(invLimPrimary C_ p)`. Well-defined on primary
components by `map_mem_primaryComponent`; transition-compatibility is the same
reduction as in `invLimInducedHom`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the `codRestrict` of a composite of known maps
-- (`AddMonoidHom.pi`, `primaryComponentMap`, `subtype`).
@[implicit_reducible]
noncomputable def invLimInducedPrimaryHom (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l)
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) (p : ℕ) :
    ↥(invLimPrimary B_ p) →+ ↥(invLimPrimary C_ p) :=
  ((AddMonoidHom.pi fun l =>
      (primaryComponentMap (invLimLayerMap B_ C_ φ hφ l) p).comp (Pi.evalAddMonoidHom _ l)).comp
      (invLimPrimary B_ p).subtype).codRestrict (invLimPrimary C_ p) (by
    rintro ⟨g, hg⟩ l m h
    change QuotientAddGroup.map (C_ l) (C_ m) (AddMonoidHom.id C) _
        ((primaryComponentMap (invLimLayerMap B_ C_ φ hφ l) p (g l) : C ⧸ C_ l))
      = ((primaryComponentMap (invLimLayerMap B_ C_ φ hφ m) p (g m) : C ⧸ C_ m))
    rw [primaryComponentMap_coe, primaryComponentMap_coe]
    obtain ⟨n, hnl, hnm⟩ := hdir l m
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective ((g n : B ⧸ B_ n))
    have hgl : (QuotientAddGroup.mk c : B ⧸ B_ l) = (g l : B ⧸ B_ l) := by
      have := hg n l hnl
      rw [← hc, QuotientAddGroup.map_mk] at this
      simpa using this
    have hgm : (QuotientAddGroup.mk c : B ⧸ B_ m) = (g m : B ⧸ B_ m) := by
      have := hg n m hnm
      rw [← hc, QuotientAddGroup.map_mk] at this
      simpa using this
    rw [← hgl, ← hgm, invLimLayerMap_mk, invLimLayerMap_mk, QuotientAddGroup.map_mk]
    simp)

@[simp] theorem invLimInducedPrimaryHom_coe (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C)
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l)
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) (p : ℕ)
    (x : ↥(invLimPrimary B_ p)) (l : Λ) :
    ((invLimInducedPrimaryHom B_ C_ φ hφ hdir p x :
        ∀ l, ↥(AddCommGroup.primaryComponent (C ⧸ C_ l) p)) l)
      = primaryComponentMap (invLimLayerMap B_ C_ φ hφ l) p
          ((x : ∀ l, ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p)) l) := rfl

/-- **The cofinality comparison `invLimEquivOfCofinal` is natural under base
change (the mathematical crux of `dual-…-6-3`).** Given an additive map
`φ : B →+ C` intertwining two pairs of mutually cofinal filtrations
`(Cb, Db)` on `B` and `(Cc, Dc)` on `C` (i.e. `φ` carries `Cb k` into `Cc k`
and `Db l` into `Dc l`), the square

    invLim Cb --invLimInducedHom Cb Cc φ--> invLim Cc
       |                                      |
     equiv_B                                equiv_C
       v                                      v
    invLim Db --invLimInducedHom Db Dc φ--> invLim Dc

commutes. The proof is componentwise: at each layer `n` both composites reduce
to `[φ b]` for a common representative `b` of `x` obtained via directedness of
the `Cb` system, using the **choice-independent** component formula
`invLimEquivOfCofinal_apply_coe` (so the arbitrary cofinality witnesses chosen
for `B` vs `C` never enter).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (naturality of the cofinality iso) -/
theorem invLimEquivOfCofinal_naturality_general {K L : Type*}
    (Cb : K → AddSubgroup B) (Db : L → AddSubgroup B)
    (Cc : K → AddSubgroup C) (Dc : L → AddSubgroup C)
    (hdirCb : ∀ k k', ∃ n, Cb n ≤ Cb k ∧ Cb n ≤ Cb k')
    (hdirDb : ∀ l l', ∃ n, Db n ≤ Db l ∧ Db n ≤ Db l')
    (hCDb : ∀ k, ∃ l, Db l ≤ Cb k) (hDCb : ∀ l, ∃ k, Cb k ≤ Db l)
    (hdirCc : ∀ k k', ∃ n, Cc n ≤ Cc k ∧ Cc n ≤ Cc k')
    (hdirDc : ∀ l l', ∃ n, Dc n ≤ Dc l ∧ Dc n ≤ Dc l')
    (hCDc : ∀ k, ∃ l, Dc l ≤ Cc k) (hDCc : ∀ l, ∃ k, Cc k ≤ Dc l)
    (φ : B →+ C) (hφC : ∀ k, (Cb k).map φ ≤ Cc k) (hφD : ∀ l, (Db l).map φ ≤ Dc l) :
    (invLimInducedHom Db Dc φ hφD hdirDb).comp
        (invLimEquivOfCofinal Cb Db hdirCb hdirDb hCDb hDCb).toAddMonoidHom
      = (invLimEquivOfCofinal Cc Dc hdirCc hdirDc hCDc hDCc).toAddMonoidHom.comp
          (invLimInducedHom Cb Cc φ hφC hdirCb) := by
  refine AddMonoidHom.ext fun x => Subtype.ext (funext fun n => ?_)
  -- Cofinality witnesses at layer `n`, independent on the two sides.
  obtain ⟨kA, hkA⟩ := hDCb n                     -- `Cb kA ≤ Db n`
  obtain ⟨kB, hkB⟩ := hDCc n                     -- `Cc kB ≤ Dc n`
  -- Common refinement of `kA`, `kB` in the `Cb` system, with a representative `b`.
  obtain ⟨m, hmA, hmB⟩ := hdirCb kA kB
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective ((x : ∀ k, B ⧸ Cb k) m)
  have hxkA : (x : ∀ k, B ⧸ Cb k) kA = QuotientAddGroup.mk b := by
    have hc := (mem_invLim_iff Cb x.val).1 x.property m kA hmA
    rw [← hb, qm_mk] at hc; exact hc.symm
  have hxkB : (x : ∀ k, B ⧸ Cb k) kB = QuotientAddGroup.mk b := by
    have hc := (mem_invLim_iff Cb x.val).1 x.property m kB hmB
    rw [← hb, qm_mk] at hc; exact hc.symm
  -- Evaluate both composites at layer `n`.
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [invLimInducedHom_coe,
    invLimEquivOfCofinal_apply_coe Cb Db hdirCb hdirDb hCDb hDCb x n kA hkA,
    invLimEquivOfCofinal_apply_coe Cc Dc hdirCc hdirDc hCDc hDCc _ n kB hkB,
    invLimInducedHom_coe, hxkA, hxkB, qm_mk, invLimLayerMap_mk, invLimLayerMap_mk, qm_mk]

end InducedInvLim

section Naturality

variable {k G : Type}
  [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
-- Membership characterization of `normFiltration`, phrased purely over the
-- invariants carrier `↥A.ρ.invariants` (over a general commutative ring `k`,
-- which avoids the `k = ℤ` module diamond that appears when the invariants of a
-- `Rep ℤ G` are named directly).
theorem exists_of_mem_normFiltration (A : Rep k G) (V : OpenNormalSubgroup G)
    {w : ↥A.ρ.invariants} (hw : w ∈ normFiltration A V) :
    ∃ y, invariantsOfInvariantsAddHom A (V : Subgroup G)
        (tateNormToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) y) = w := by
  rw [normFiltration, AddSubgroup.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range] at hu
  obtain ⟨y, rfl⟩ := hu
  exact ⟨y, rfl⟩

omit [TotallyDisconnectedSpace G] in
theorem mem_normFiltration_of (B : Rep k G) (V : OpenNormalSubgroup G)
    (y' : (Rep.quotientToInvariants B (V : Subgroup G)).V) :
    invariantsOfInvariantsAddHom B (V : Subgroup G)
        (tateNormToInvariants (Rep.quotientToInvariants B (V : Subgroup G)) y')
      ∈ normFiltration B V := by
  rw [normFiltration, AddSubgroup.mem_map]
  exact ⟨_, by
    rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range]; exact ⟨y', rfl⟩, rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- **Norm-filtration naturality** (`profinite-cohom:topology` (ii)): for a
morphism `f : A ⟶ B` of `Rep k G`, the induced invariants map
`(invariantsFunctor k G).map f : A^G ⟶ B^G` carries the norm filtration
`normFiltration A V = N_{G/V} A^V` into `normFiltration B V = N_{G/V} B^V` for
every `V`. Membership-chasing (cf. `normFiltration_mono`): an element of
`normFiltration A V` is `invariantsOfInvariantsAddHom A V (N_{G/V} y)` for
`y : A^V`; the invariants map sends it to `invariantsOfInvariantsAddHom B V
(N_{G/V} (f^V y))`, where `f^V = fixedRepMap` is the layer coefficient map, by
naturality of the norm (`Rep.norm_comm`) and of the invariants-of-invariants
identification (both act by `f.hom` on underlying vectors). -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the norm filtration)
theorem normFiltration_map_le (A B : Rep k G) (f : A ⟶ B) (V : OpenNormalSubgroup G) :
    (normFiltration A V).map ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
      ≤ normFiltration B V := by
  rw [AddSubgroup.map_le_iff_le_comap]
  intro w hw
  rw [AddSubgroup.mem_comap]
  obtain ⟨y, hy⟩ := exists_of_mem_normFiltration A V hw
  have key : ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
        (invariantsOfInvariantsAddHom A (V : Subgroup G)
          (tateNormToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) y))
      = invariantsOfInvariantsAddHom B (V : Subgroup G)
          (tateNormToInvariants (Rep.quotientToInvariants B (V : Subgroup G))
            ((fixedRepMap A B f (V : Subgroup G)).hom y)) := by
    apply Subtype.ext
    have hcomm := Rep.norm_comm_apply (fixedRepMap A B f (V : Subgroup G)) y
    simp only [invariantsOfInvariantsAddHom, tateNormToInvariants,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.toAddMonoidHom_coe] at hcomm ⊢
    exact congrArg Subtype.val hcomm.symm
  rw [← hy, key]
  exact mem_normFiltration_of B V _

omit [TotallyDisconnectedSpace G] in
/-- Directedness of the norm filtration: `V ⊓ U` refines both `V` and `U`. -/
theorem normFiltration_directed (A : Rep k G) (V U : OpenNormalSubgroup G) :
    ∃ W, normFiltration A W ≤ normFiltration A V ∧ normFiltration A W ≤ normFiltration A U :=
  ⟨V ⊓ U, normFiltration_mono A inf_le_left, normFiltration_mono A inf_le_right⟩

/-- **Deliverable 2.** The componentwise map on inverse limits of norm filtrations
induced by a morphism `f : A ⟶ B`, via the invariants functor. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- `@[implicit_reducible]`: a transparent wrapper — `invLimInducedHom` at the norm filtration.
@[implicit_reducible]
noncomputable def invLimNormMap (A B : Rep k G) (f : A ⟶ B) :
    ↥(invLim (normFiltration A)) →+ ↥(invLim (normFiltration B)) :=
  invLimInducedHom (normFiltration A) (normFiltration B)
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun V => normFiltration_map_le A B f V) (normFiltration_directed A)

omit [TotallyDisconnectedSpace G] in
@[simp] theorem invLimNormMap_coe (A B : Rep k G) (f : A ⟶ B)
    (x : ↥(invLim (normFiltration A))) (V : OpenNormalSubgroup G) :
    (invLimNormMap A B f x).val V
      = invLimLayerMap (normFiltration A) (normFiltration B)
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
          (fun V => normFiltration_map_le A B f V) V (x.val V) := rfl

/-- **Deliverable 3.** The primary-component restriction of `invLimNormMap`. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- `@[implicit_reducible]`: a transparent wrapper — `invLimInducedPrimaryHom` at the norm
-- filtration.
@[implicit_reducible]
noncomputable def invLimPrimaryMap (A B : Rep k G) (f : A ⟶ B) (p : ℕ) :
    ↥(invLimPrimary (normFiltration A) p) →+ ↥(invLimPrimary (normFiltration B) p) :=
  invLimInducedPrimaryHom (normFiltration A) (normFiltration B)
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun V => normFiltration_map_le A B f V) (normFiltration_directed A) p

omit [TotallyDisconnectedSpace G] in
@[simp] theorem invLimPrimaryMap_coe (A B : Rep k G) (f : A ⟶ B) (p : ℕ)
    (x : ↥(invLimPrimary (normFiltration A) p)) (l : OpenNormalSubgroup G) :
    (invLimPrimaryMap A B f p x).val l
      = primaryComponentMap (invLimLayerMap (normFiltration A) (normFiltration B)
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
          (fun l => normFiltration_map_le A B f l) l) p (x.val l) := rfl

/-! ### Factor-2 naturality square (p-Sylow of `invLim` iso `invLimPrimary`) -/

-- The layer-finiteness instances the bridge supplies (`Finite (invariants/normFiltration V)`);
-- they are exactly what `invLimPSylow_addEquiv_invLimPrimary` needs on each side.
section
variable (A B : Rep k G) (f : A ⟶ B) (p : ℕ) [Fact p.Prime]
  [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
  [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]

omit [TotallyDisconnectedSpace G] in
/-- **Factor-2 naturality square.** The `p`-Sylow isomorphism
`invLimPSylow_addEquiv_invLimPrimary` intertwines the `p`-Sylow restriction of
`invLimNormMap A B f` (its `AddMonoidHom.codRestrict` along
`map_mem_abelianProfinitePSylow`) with `invLimPrimaryMap A B f p`. Close to
definitional: the equivalence only repackages the component families, and both
`invLimNormMap` and `invLimPrimaryMap` act by the same componentwise induced layer
maps, so after unfolding the subtype packagings both sides agree componentwise. -/
-- blueprint.tex profinite-cohom:topology (ii) / profinite-cohom:norm-padic-cofinal
theorem invLimPSylow_addEquiv_invLimPrimary_naturality :
    (invLimPSylow_addEquiv_invLimPrimary (normFiltration B) p).toAddMonoidHom.comp
        (((invLimNormMap A B f).comp
              (abelianProfinitePSylow p ↥(invLim (normFiltration A))).subtype).codRestrict
          _ (fun x => ClassFieldTheory.map_mem_abelianProfinitePSylow
              (invLimNormMap A B f) p x.property))
      = (invLimPrimaryMap A B f p).comp
          (invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p).toAddMonoidHom := by
  -- `ext` descends through the `AddMonoidHom`, the two `invLimPrimary` subtypes,
  -- and the layerwise `primaryComponent` subtype, leaving a componentwise identity
  -- of layer values in `B ⧸ normFiltration B l`.
  ext x l
  rfl

end

omit [TotallyDisconnectedSpace G] in
/-- The `V`-component of the inverse-limit model of `Ĥ⁰(G, A)` is the layer iso applied to the
projection `π_V` (`tateProfiniteπ_layerZeroIso_hom_apply`, read componentwise). -/
theorem tateProfinite_zero_addEquiv_invLim_coe_apply (A : Rep ℤ G) (V : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    (tateProfinite_zero_addEquiv_invLim A x).val V
      = (tateProfiniteLayerZeroIso A V).hom ((tateProfiniteπ A 0 (le_refl (0 : ℤ)) V) x) := by
  rw [← invLimEval_apply, tateProfiniteπ_layerZeroIso_hom_apply]

-- Length (~50 lines, a third of them comments): necessary — a componentwise diagram chase
-- through four independent facts, each an existing lemma: the layer map on representatives
-- (`invLimLayerMap_mk`), the `V`-component of the `invLim` model (extracted as
-- `tateProfinite_zero_addEquiv_invLim_coe_apply`, used twice), the projection compatibility
-- `tateProfiniteMap_comp_π`, and the finite-layer naturality
-- `tateProfiniteZeroLayerProj_layerIso_naturality`. No construction to fix; not circular.
omit [TotallyDisconnectedSpace G] in
/-- **Factor-1 naturality square** (`profinite-cohom:topology` (ii)): the
inverse-limit model equivalence `tateProfinite_zero_addEquiv_invLim` intertwines
the degree-`0` profinite map `tateProfiniteMap A B f 0` with the componentwise
norm-filtration map `invLimNormMap A B f`.  This is the whole-group (not yet
`p`-Sylow-restricted) square; the `p`-Sylow restriction is automatic in the
assembly via `abelianProfinitePSylow_congr`.

Proof route (adapting `tateProfiniteMap_zero_tateZeroFromInvariants`, dropping the
`tateZeroFromInvariants` wrapper): the equiv is injective, so match the two images
componentwise in `varprojlim_V (A^G / B_V)`.  Choose a representative `a ∈ A^G` of
the `V`-component `q_A = (layerIso A V).hom (π_A x)`.  The right-hand `V`-component
is `invLimLayerMap [a] = [f a]` (`invLimLayerMap_mk`); the left-hand `V`-component
is `(layerIso B V).hom (π_B (map x))`, which by the projection compatibility
`tateProfiniteMap_comp_π` and the finite-layer coefficient naturality
`tateProfiniteZeroLayerProj_layerIso_naturality` also reduces to `[f a]`. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- (naturality of Ĥ⁰ ≅ varprojlim model vs tateProfiniteMap)
theorem tateProfinite_zero_addEquiv_invLim_naturality (A B : Rep ℤ G) (f : A ⟶ B) :
    (tateProfinite_zero_addEquiv_invLim B).toAddMonoidHom.comp
        (tateProfiniteMap A B f 0).hom.toAddMonoidHom
      = (invLimNormMap A B f).comp
          (tateProfinite_zero_addEquiv_invLim A).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe]
  -- Reduce to a componentwise equality in `varprojlim_V (A^G / B_V)`.
  apply Subtype.ext
  funext V
  -- `q_A := V`-component of the source thread, with a representative `a ∈ A^G`.
  set qA := (tateProfinite_zero_addEquiv_invLim A x).val V with hqA
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (s := normFiltration A V) qA
  -- RHS `V`-component: `invLimLayerMap` sends `[a] ↦ [f a]`.
  have hR : (invLimNormMap A B f (tateProfinite_zero_addEquiv_invLim A x)).val V
      = (tateProfiniteZeroLayerProj B V).hom
          (((Rep.invariantsFunctor ℤ G).map f).hom a) := by
    rw [invLimNormMap_coe, ← hqA, ← ha, invLimLayerMap_mk]
    -- `tateProfiniteZeroLayerProj` is `ModuleCat.ofHom (QuotientAddGroup.mk' _)` and has no
    -- `_apply` lemma; it is `@[implicit_reducible]`, so this closing `rfl` is not a seam.
    rfl
  -- `q_A = (layerIso A V).hom (π_A x)`.
  have hqAeq : qA = (tateProfiniteLayerZeroIso A V).hom
      ((tateProfiniteπ A 0 (le_refl (0 : ℤ)) V) x) := by
    rw [hqA, tateProfinite_zero_addEquiv_invLim_coe_apply]
  -- LHS `V`-component: `(layerIso B V).hom (π_B (map x))`.
  rw [tateProfinite_zero_addEquiv_invLim_coe_apply, hR]
  -- Projection compatibility of the profinite map at `V`.
  have hcompπ := congrArg (fun mm => (ModuleCat.Hom.hom mm) x)
    (tateProfiniteMap_comp_π A B f 0 (le_refl (0 : ℤ)) V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcompπ
  -- Finite-layer coefficient naturality applied to the representative `a`.
  have hnat := tateProfiniteZeroLayerProj_layerIso_naturality
    (ShortComplex.mk (0 : A ⟶ A) f (CategoryTheory.Limits.zero_comp)) V
  have HN := congrArg (fun mm => (ModuleCat.Hom.hom mm) a) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at HN
  -- `π_A x = (layerIso A V).inv [a]`.
  have hπAinv : (tateProfiniteπ A 0 (le_refl (0 : ℤ)) V) x
      = (tateProfiniteLayerZeroIso A V).inv.hom
          ((tateProfiniteZeroLayerProj A V).hom a) := by
    have hqa : (tateProfiniteZeroLayerProj A V).hom a = qA := by rw [← ha]; rfl
    rw [hqa, hqAeq, (tateProfiniteLayerZeroIso A V).hom_inv_id_apply]
  -- Assemble: the layer projection of `π_B (map x)` is `(layerIso B V).inv [f a]`.
  have step : (tateProfiniteπ B 0 (le_refl (0 : ℤ)) V)
        ((tateProfiniteMap A B f 0).hom x)
      = (tateProfiniteLayerZeroIso B V).inv.hom
          ((tateProfiniteZeroLayerProj B V).hom
            (((Rep.invariantsFunctor ℤ G).map f).hom a)) := by
    rw [hcompπ, hπAinv]
    exact HN.symm
  rw [step]
  exact (tateProfiniteLayerZeroIso B V).inv_hom_id_apply _

/-- **General `kerPrimary` naturality.** For an additive map `φ : B →+ C` between
ambient groups carrying each filtration layer into the target layer
(`(B_ l).map φ ≤ C_ l`), the induced map carries the `p`-primary kernel layer
`kerPrimary B_ p l` into `kerPrimary C_ p l`. `kerPrimary … l` is the kernel of
`primaryProj (·/·_l) p ∘ mk`; combine the layer map `QuotientAddGroup.map φ`
(`[x] ↦ [φ x]`) with naturality of the `p`-primary retraction
`primaryProj_natural`. Stated over abstract `B, C` (no `Rep`-invariants instance
diamond); the concrete invariants-map version specialises this. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the p-adic inverse-limit model)
theorem kerPrimary_map_le {B C : Type*} [AddCommGroup B] [AddCommGroup C] {Λ : Type*}
    (B_ : Λ → AddSubgroup B) (C_ : Λ → AddSubgroup C) (p : ℕ) [Fact p.Prime]
    [∀ l, Finite (B ⧸ B_ l)] [∀ l, Finite (C ⧸ C_ l)]
    (φ : B →+ C) (hφ : ∀ l, (B_ l).map φ ≤ C_ l) (l : Λ) :
    (kerPrimary B_ p l).map φ ≤ kerPrimary C_ p l := by
  rw [AddSubgroup.map_le_iff_le_comap]
  intro x hx
  rw [AddSubgroup.mem_comap]
  simp only [kerPrimary, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply] at hx ⊢
  have hmap : B_ l ≤ (C_ l).comap φ := AddSubgroup.map_le_iff_le_comap.mp (hφ l)
  have hnat := primaryProj_natural (p := p)
    (QuotientAddGroup.map (B_ l) (C_ l) φ hmap) (QuotientAddGroup.mk x)
  rw [QuotientAddGroup.map_mk] at hnat
  rw [← ZeroMemClass.coe_eq_zero, hnat, hx]
  simp

/-! ### Induced maps on the two intermediate inverse-limit families

The canonical degree-`0` `p`-adic equiv factors through two intermediate inverse
limits: `invLim (kerPrimary (normFiltration A) p)` and the inverse limit of the
`p`-adic filtration `Q_{A^G} n = range ((p:ℤ)^n • ·)` on `A^G`. To state the
factor naturality squares for a base change `f : A ⟶ B` we need base-change-induced
additive maps on these two families. Both are built from the invariants map
`φ := ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom : A^G →+ B^G` via the
generic `invLimInducedHom` machinery, once we check `φ` carries each source layer
into the target layer. -/

section Intermediate

variable (A B : Rep k G) (f : A ⟶ B) (p : ℕ)

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 1: `kerPrimary` carries-into.** The invariants map
`φ = ((invariantsFunctor k G).map f).hom.toAddMonoidHom : A^G →+ B^G` carries the
`p`-primary kernel layer `kerPrimary (normFiltration A) p l` into
`kerPrimary (normFiltration B) p l`. Membership-chasing: `kerPrimary … l` is the
kernel of `primaryProj (·/B_l) p ∘ mk`; combine the norm-filtration naturality
`normFiltration_map_le` (which supplies the layer map
`invLimLayerMap … : A^G/B_l → B^G/B_l` with `[x] ↦ [φ x]`) with the naturality of
the `p`-primary retraction `primaryProj_natural`. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the p-adic inverse-limit model)
theorem kerPrimary_normFiltration_map_le [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (l : OpenNormalSubgroup G) :
    (kerPrimary (normFiltration A) p l).map
        ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
      ≤ kerPrimary (normFiltration B) p l := by
  exact kerPrimary_map_le (normFiltration A) (normFiltration B) p
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun l => normFiltration_map_le A B f l) l

/-- **Deliverable 2: induced map on `invLim (kerPrimary …)`.** The base-change
map `↥(invLim (kerPrimary (normFiltration A) p)) →+ ↥(invLim (kerPrimary
(normFiltration B) p))` induced by `φ`, via the generic `invLimInducedHom` engine
fed with the carries-into `kerPrimary_normFiltration_map_le` and directedness
inherited from the norm filtration (`kerPrimary_directed`). -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the p-adic inverse-limit model)
-- `@[implicit_reducible]`: a transparent wrapper — `invLimInducedHom` at the `kerPrimary`
-- filtration.
@[implicit_reducible]
noncomputable def invLimKerPrimaryMap [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)] :
    ↥(invLim (kerPrimary (normFiltration A) p))
      →+ ↥(invLim (kerPrimary (normFiltration B) p)) :=
  invLimInducedHom (kerPrimary (normFiltration A) p) (kerPrimary (normFiltration B) p)
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun l => kerPrimary_normFiltration_map_le A B f p l)
    (kerPrimary_directed (normFiltration A) p (normFiltration_directed A))

omit [TotallyDisconnectedSpace G] in
@[simp] theorem invLimKerPrimaryMap_coe [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (x : ↥(invLim (kerPrimary (normFiltration A) p))) (l : OpenNormalSubgroup G) :
    ((invLimKerPrimaryMap A B f p x).val l)
      = invLimLayerMap (kerPrimary (normFiltration A) p) (kerPrimary (normFiltration B) p)
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
          (fun l => kerPrimary_normFiltration_map_le A B f p l) l (x.val l) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer naturality of the `kerPrimary` quotient iso.** For each layer `l`,
the componentwise iso `kerPrimaryQuotEquiv` intertwines the induced kernel-layer
map (`invLimLayerMap` on `kerPrimary`) with the `p`-primary restriction of the
induced norm-filtration layer map (`primaryComponentMap` of `invLimLayerMap` on
`normFiltration`). Reduce a representative via `QuotientAddGroup.induction_on`, use
the definitional action of `kerPrimaryQuotEquiv` (= `primaryProj`) on
coercions, and close with naturality of the `p`-primary retraction
`primaryProj_natural` on the layer map. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of Ĥ⁰(G,A)(p) inverse-limit model)
theorem kerPrimaryQuotEquiv_symm_naturality [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (l : OpenNormalSubgroup G)
    (z : ↥(AddCommGroup.primaryComponent (↥A.ρ.invariants ⧸ normFiltration A l) p)) :
    invLimLayerMap (kerPrimary (normFiltration A) p) (kerPrimary (normFiltration B) p)
        ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
        (fun l => kerPrimary_normFiltration_map_le A B f p l) l
        ((kerPrimaryQuotEquiv (normFiltration A) p l).symm z)
      = (kerPrimaryQuotEquiv (normFiltration B) p l).symm
          (primaryComponentMap (invLimLayerMap (normFiltration A) (normFiltration B)
            ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
            (fun l => normFiltration_map_le A B f l) l) p z) := by
  apply (kerPrimaryQuotEquiv (normFiltration B) p l).injective
  rw [AddEquiv.apply_symm_apply]
  set w := (kerPrimaryQuotEquiv (normFiltration A) p l).symm z with hw
  have hz : z = kerPrimaryQuotEquiv (normFiltration A) p l w := by
    rw [hw, AddEquiv.apply_symm_apply]
  rw [hz]
  induction w using QuotientAddGroup.induction_on with
  | _ a =>
    -- Reduce to a coercion equality in `B^G ⧸ normFiltration B l` and close with
    -- naturality of the `p`-primary retraction on the norm-layer map
    -- `Lnorm = invLimLayerMap (normFiltration ·)`. Everything is definitional:
    -- `kerPrimaryQuotEquiv … (mk x)` coerces to `primaryProj … (mk x)`,
    -- `invLimLayerMap … (mk a)` reduces to `mk (φ a)`, and
    -- `primaryComponentMap Lnorm p` coerces to `Lnorm`; `exact` (default
    -- transparency) bridges the invariants-instance defeq that `rw`/`simp`
    -- would reject, so no `rw` touches the mixed term (avoids the diamond).
    apply Subtype.ext
    exact primaryProj_natural (p := p)
      (invLimLayerMap (normFiltration A) (normFiltration B)
        ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
        (fun l => normFiltration_map_le A B f l) l) (QuotientAddGroup.mk a)

/-- Componentwise form of `invLimPrimary_equiv_invLim_ker` (definitional): the `l`-component of
the image of a `p`-primary thread `g` is `(kerPrimaryQuotEquiv B_ p l).symm (g l)`. -/
theorem invLimPrimary_equiv_invLim_ker_apply_coe {M : Type*} [AddCommGroup M] {Λ : Type*}
    (M_ : Λ → AddSubgroup M) (q : ℕ) [Fact q.Prime] [∀ l, Finite (M ⧸ M_ l)]
    (hdir : ∀ l m, ∃ n, M_ n ≤ M_ l ∧ M_ n ≤ M_ m) (g : ↥(invLimPrimary M_ q)) (l : Λ) :
    (invLimPrimary_equiv_invLim_ker M_ q hdir g).val l
      = (kerPrimaryQuotEquiv M_ q l).symm (g.val l) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Square 1: `invLimPrimary_equiv_invLim_ker` is natural in the base change.**
The canonical equiv `invLimPrimary_equiv_invLim_ker (normFiltration ·) p`
intertwines `invLimPrimaryMap A B f p` with `invLimKerPrimaryMap A B f p`. Checked
componentwise via `kerPrimaryQuotEquiv_symm_naturality` at each layer `l`. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of Ĥ⁰(G,A)(p) inverse-limit model)
theorem invLimPrimary_equiv_invLim_ker_naturality [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)] :
    (invLimKerPrimaryMap A B f p).comp
        (invLimPrimary_equiv_invLim_ker (normFiltration A) p
          (normFiltration_directed A)).toAddMonoidHom
      = (invLimPrimary_equiv_invLim_ker (normFiltration B) p
          (normFiltration_directed B)).toAddMonoidHom.comp
          (invLimPrimaryMap A B f p) := by
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  apply Subtype.ext
  funext l
  -- Rewrite each side separately: an unscoped `rw` of the component lemmas also tries to
  -- unify their pattern with the *other* side's `↑(e _) l`, a failing defeq check that unfolds
  -- the `invLim`/`invLimPrimary` equivs (~45k heartbeats per rewrite).
  conv_lhs => rw [invLimKerPrimaryMap_coe, invLimPrimary_equiv_invLim_ker_apply_coe]
  conv_rhs => rw [invLimPrimary_equiv_invLim_ker_apply_coe, invLimPrimaryMap_coe]
  exact kerPrimaryQuotEquiv_symm_naturality A B f p l (x.val l)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The `p`-adic filtration `Q_{A^G} n = range ((p:ℤ)^n • ·)` is antitone: for
`a ≤ b`, `Q_{A^G} b ≤ Q_{A^G} a` (since `p^b • x = p^a • (p^{b-a} • x)`). -/
theorem padicFiltration_antitone {a b : ℕ} (hab : a ≤ b) :
    AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ b))
      ≤ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ a)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(p : ℤ) ^ (b - a) • x, ?_⟩
  simp only [smulAddHom_apply]
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hab]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Downward directedness of the `p`-adic filtration on `A^G`. -/
theorem padicFiltration_directed (l m : ℕ) :
    ∃ n, AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))
          ≤ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ l))
        ∧ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))
          ≤ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ m)) :=
  ⟨max l m, padicFiltration_antitone A p (le_max_left l m),
    padicFiltration_antitone A p (le_max_right l m)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Deliverable 3: `p`-adic-filtration carries-into.** `φ` carries
`Q_{A^G} n = range ((p:ℤ)^n • ·)` into `Q_{B^G} n`, immediate from
`φ (p^n • x) = p^n • φ x`. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the p-adic inverse-limit model)
theorem padicFiltration_map_le (n : ℕ) :
    (AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))).map
        ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
      ≤ AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)) := by
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨x, rfl⟩ := hw
  refine ⟨((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom x, ?_⟩
  simp only [smulAddHom_apply]
  exact (map_zsmul _ _ _).symm

/-- **Deliverable 4: induced map on `invLim (Q_{A^G})`.** The base-change map
`↥(invLim (Q_{A^G})) →+ ↥(invLim (Q_{B^G}))` induced by `φ`, via `invLimInducedHom`
fed with `padicFiltration_map_le` and `padicFiltration_directed`.
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the p-adic inverse-limit model) -/
-- `@[implicit_reducible]`: a transparent wrapper — `invLimInducedHom` at the `p`-adic filtration.
@[implicit_reducible]
noncomputable def invLimPadicFiltMap :
    ↥(invLim (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))))
      →+ ↥(invLim
        (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))) :=
  invLimInducedHom
    (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)))
    (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun n => padicFiltration_map_le A B f p n)
    (padicFiltration_directed A p)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] theorem invLimPadicFiltMap_coe
    (x : ↥(invLim (fun n : ℕ =>
      AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))))) (n : ℕ) :
    ((invLimPadicFiltMap A B f p x).val n)
      = invLimLayerMap
          (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)))
          (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
          (fun n => padicFiltration_map_le A B f p n) n (x.val n) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Factor square 3: base-change naturality of the tensor–inverse-limit
`p`-adic bridge.** The canonical `p`-adic identification
`tensorPadic_equiv_invLim_padic' : B^G ⊗ ℤ_[p] ≃+ varprojlim B^G/pⁿB^G` intertwines
the base change `φ ⊗ id_{ℤ_[p]}` (for the invariants map
`φ = ((invariantsFunctor k G).map f).hom`) with the componentwise induced map
`invLimPadicFiltMap A B f p`. This is the third factor square of the degree-`0`
`p`-adic bridge naturality, assembled with squares 1–2 in `-6-5`. The whole
mathematical content is the universe-general componentwise lemma
`tensorPadic_equiv_invLim_padic'_naturality_coe` (in `UniversalNorms.lean`); here
we package it as the `AddMonoidHom`-level square against `invLimPadicFiltMap`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (naturality of the RHS bridge B ⊗ ℤ_p) -/
theorem tensorPadic_equiv_invLim_padic'_naturality [Fact p.Prime]
    [Module.Finite ℤ (↑((Rep.invariantsFunctor k G).obj A))]
    [Module.Finite ℤ (↑((Rep.invariantsFunctor k G).obj B))]
    [Module.Finite ℤ (↑A.ρ.invariants)] [Module.Finite ℤ (↑B.ρ.invariants)]
    (x : ↑((Rep.invariantsFunctor k G).obj A) ⊗[ℤ] ℤ_[p]) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic' p
        (LinearMap.rTensor ℤ_[p]
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom.toIntLinearMap x)).val n)
      = (invLimPadicFiltMap A B f p
          (tensorPadic_equiv_invLim_padic' p x)).val n := by
  rw [invLimPadicFiltMap_coe, tensorPadic_equiv_invLim_padic'_naturality_coe]
  rfl

set_option synthInstance.maxHeartbeats 40000 in
-- The *statement* needs it: `AddEquiv.toAddMonoidHom` asks for `AddZeroClass`/`AddZero` of
-- `↥(invLim fun n => range (p ^ n • ·))`, found only through `AddSubmonoidClass.toAddZeroClass`
-- → `Pi.addZeroClass` after Mathlib's search explores the ring/field/normed classes of every
-- quotient `A^G ⧸ range (p ^ n • ·)`. Measured minimum: fails at 20000 (the default), passes at
-- 25000; 40000 keeps the §12 headroom (25000 / 0.75). The proof term itself is cheap.
omit [TotallyDisconnectedSpace G] in
/-- **Square 2 (`dual-…-6-3`): the cofinality comparison `invLimEquivOfCofinal`
is natural under base change.** For `f : A ⟶ B` the canonical cofinality iso
between `invLim (kerPrimary (normFiltration ·) p)` and `invLim (Q_{·^G})`
intertwines `invLimKerPrimaryMap` with `invLimPadicFiltMap`. This is a direct
specialisation of the abstract `invLimEquivOfCofinal_naturality_general` to the
invariants map `φ` and the two concrete filtrations, using the `-6-1`
carries-into lemmas `kerPrimary_normFiltration_map_le` / `padicFiltration_map_le`.
The cofinality/directedness witnesses `hCDA/hDCA/hCDB/hDCB` are supplied by the
caller (`-6-5`), exactly the data `normPadicCofinalEquiv` consumes; the two
directedness witnesses are pinned to `kerPrimary_directed`/`padicFiltration_directed`
so the statement is a drop-in for the equiv embedded in
`tateProfiniteZero_padic_addEquiv`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (naturality of the cofinality iso) -/
theorem invLimEquivOfCofinal_naturality [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (hCDA : ∀ k, ∃ l, (fun n : ℕ =>
            AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))) l
          ≤ kerPrimary (normFiltration A) p k)
    (hDCA : ∀ l, ∃ k, kerPrimary (normFiltration A) p k
          ≤ (fun n : ℕ =>
            AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))) l)
    (hCDB : ∀ k, ∃ l, (fun n : ℕ =>
            AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n))) l
          ≤ kerPrimary (normFiltration B) p k)
    (hDCB : ∀ l, ∃ k, kerPrimary (normFiltration B) p k
          ≤ (fun n : ℕ =>
            AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n))) l) :
    (invLimPadicFiltMap A B f p).comp
        (invLimEquivOfCofinal (kerPrimary (normFiltration A) p)
          (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)))
          (kerPrimary_directed (normFiltration A) p (normFiltration_directed A))
          (padicFiltration_directed A p) hCDA hDCA).toAddMonoidHom
      = (invLimEquivOfCofinal (kerPrimary (normFiltration B) p)
          (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))
          (kerPrimary_directed (normFiltration B) p (normFiltration_directed B))
          (padicFiltration_directed B p) hCDB hDCB).toAddMonoidHom.comp
          (invLimKerPrimaryMap A B f p) :=
  invLimEquivOfCofinal_naturality_general
    (kerPrimary (normFiltration A) p)
    (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)))
    (kerPrimary (normFiltration B) p)
    (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))
    (kerPrimary_directed (normFiltration A) p (normFiltration_directed A))
    (padicFiltration_directed A p) hCDA hDCA
    (kerPrimary_directed (normFiltration B) p (normFiltration_directed B))
    (padicFiltration_directed B p) hCDB hDCB
    ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom
    (fun l => kerPrimary_normFiltration_map_le A B f p l)
    (fun n => padicFiltration_map_le A B f p n)

/-! #### Element-form factor squares (proof-argument-agnostic)

The three factor squares above are stated as `AddMonoidHom.comp` equalities with
*fixed* directedness/cofinality witnesses.  The chain inside
`tateProfiniteZero_padic_addEquiv` (via `normPadicCofinalEquiv`) uses *different*
(proof-irrelevant, hence defeq) witnesses.  We repackage each square as a pointwise
equality whose witnesses are free parameters, so a later `rw` unifies them against
whatever anonymous proofs the unfolded `normPadicCofinalEquiv` produced. -/

omit [TotallyDisconnectedSpace G] in
/-- Element form of factor square 1 (`invLimPrimary_equiv_invLim_ker_naturality`). -/
theorem invLimPrimary_equiv_invLim_ker_naturality_apply [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (hdirA : ∀ l m, ∃ n, normFiltration A n ≤ normFiltration A l ∧
      normFiltration A n ≤ normFiltration A m)
    (hdirB : ∀ l m, ∃ n, normFiltration B n ≤ normFiltration B l ∧
      normFiltration B n ≤ normFiltration B m)
    (x : ↥(invLimPrimary (normFiltration A) p)) :
    invLimPrimary_equiv_invLim_ker (normFiltration B) p hdirB (invLimPrimaryMap A B f p x)
      = invLimKerPrimaryMap A B f p
          (invLimPrimary_equiv_invLim_ker (normFiltration A) p hdirA x) :=
  (DFunLike.congr_fun (invLimPrimary_equiv_invLim_ker_naturality A B f p) x).symm

omit [TotallyDisconnectedSpace G] in
/-- Element form of factor square 2 (`invLimEquivOfCofinal_naturality`). -/
theorem invLimEquivOfCofinal_naturality_apply [Fact p.Prime]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (hdirKA hdirQA hCDA hDCA hdirKB hdirQB hCDB hDCB)
    (w : ↥(invLim (kerPrimary (normFiltration A) p))) :
    invLimEquivOfCofinal (kerPrimary (normFiltration B) p)
        (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B.ρ.invariants) ((p : ℤ) ^ n)))
        hdirKB hdirQB hCDB hDCB (invLimKerPrimaryMap A B f p w)
      = invLimPadicFiltMap A B f p
          (invLimEquivOfCofinal (kerPrimary (normFiltration A) p)
            (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)))
            hdirKA hdirQA hCDA hDCA w) :=
  (DFunLike.congr_fun (invLimEquivOfCofinal_naturality A B f p hCDA hDCA hCDB hDCB) w).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Element form of factor square 3 (`tensorPadic_equiv_invLim_padic'_naturality`),
in the `.symm` direction: `e3⁻¹ ∘ invLimPadicFiltMap = (φ ⊗ id) ∘ e3⁻¹`. -/
theorem tensorPadic_equiv_invLim_padic'_symm_naturality_apply [Fact p.Prime]
    [Module.Finite ℤ (↑((Rep.invariantsFunctor k G).obj A))]
    [Module.Finite ℤ (↑((Rep.invariantsFunctor k G).obj B))]
    [Module.Finite ℤ (↑A.ρ.invariants)] [Module.Finite ℤ (↑B.ρ.invariants)]
    (z : ↥(invLim (fun n : ℕ =>
      AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n))))) :
    (tensorPadic_equiv_invLim_padic' p).symm (invLimPadicFiltMap A B f p z)
      = LinearMap.rTensor ℤ_[p]
          ((Rep.invariantsFunctor k G).map f).hom.toAddMonoidHom.toIntLinearMap
          ((tensorPadic_equiv_invLim_padic' p).symm z) := by
  apply (tensorPadic_equiv_invLim_padic' p).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  funext n
  refine (congrArg (fun w => (invLimPadicFiltMap A B f p w).val n)
      (AddEquiv.apply_symm_apply (tensorPadic_equiv_invLim_padic' p) z).symm).trans
    (tensorPadic_equiv_invLim_padic'_naturality A B f p
      ((tensorPadic_equiv_invLim_padic' p).symm z) n).symm

end Intermediate

/-! ### Assembly: base-change naturality of the degree-`0` `p`-adic equiv

We assemble the three factor squares (`invLimPrimary_equiv_invLim_ker_naturality`,
`invLimEquivOfCofinal_naturality`, `tensorPadic_equiv_invLim_padic'_naturality`)
plus the `TensorProduct.comm`/`congr` module-transport bridge into the base-change
naturality square for `tateProfinitePadicZero_invLimPrimary_addEquiv`, the lemma
consumed by `dual-5-1-2-2-2-2-3-1-1-1-4`.

The equiv factors (definitionally, `tateProfinitePadicZero_invLimPrimary_addEquiv_eq`)
as the bridge `padicZeroTensorBridge` (identifying `ℤ_[p] ⊗ A^G` with `A^G ⊗ ℤ_[p]`)
composed with `(tateProfiniteZero_padic_addEquiv A hd p hG).symm`.  So its naturality
reduces to (i) the naturality of the tensor bridge against `tateProfiniteMapPZero`
(`padicZeroTensorBridge_naturality`) and (ii) the naturality of
`tateProfiniteZero_padic_addEquiv` against `invLimPrimaryMap`
(`tateProfiniteZero_padic_addEquiv_naturality`, the chain of the three factor
squares plus the final module-transport `bridge1`).  This file performs the
compiling glue; the two intermediate squares are discharged by the child tasks. -/
section AssembleZeroPadic

/-- **Generic module-transport naturality for `rTensor`.**  For ℤ-linear equivs
`eA`, `eB` and ℤ-linear maps `φ`, `ψ` intertwined by them (`eB ∘ ψ = φ ∘ eA`),
the `TensorProduct.congr … (LinearEquiv.refl ℤ ℤ_[p])` transports commute with
`LinearMap.rTensor ℤ_[p] _`.  This is the abstract skeleton of the final
module-transport bridge inside `tateProfiniteZero_padic_addEquiv`: stating it over
bare modules (rather than the `A^G`/`(invariantsFunctor …).obj A` carriers) sidesteps
the `Module ℤ` diamond between `AddCommGroup.toIntModule` and the `ModuleCat`
instance `.isModule`. -/
theorem rTensor_congr_transfer {MA NA MB NB : Type*} (p : ℕ) [Fact p.Prime]
    [AddCommGroup MA] [AddCommGroup NA] [AddCommGroup MB] [AddCommGroup NB]
    [Module ℤ MA] [Module ℤ NA] [Module ℤ MB] [Module ℤ NB]
    (eA : MA ≃ₗ[ℤ] NA) (eB : MB ≃ₗ[ℤ] NB)
    (φ : NA →ₗ[ℤ] NB) (ψ : MA →ₗ[ℤ] MB)
    (h : ∀ x, eB (ψ x) = φ (eA x))
    (y : MA ⊗[ℤ] ℤ_[p]) :
    TensorProduct.congr eB (LinearEquiv.refl ℤ ℤ_[p])
        (LinearMap.rTensor ℤ_[p] ψ y)
      = LinearMap.rTensor ℤ_[p] φ
        (TensorProduct.congr eA (LinearEquiv.refl ℤ ℤ_[p]) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a s =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply]
    rw [h a]
  | add u v hu hv => simp only [map_add, hu, hv]

variable (A B : Rep ℤ G) (f : A ⟶ B) (p : ℕ) [Fact p.Prime]

/-- The `TensorProduct.comm`/`TensorProduct.congr` module-transport bridge that
`tateProfinitePadicZero_invLimPrimary_addEquiv` composes with
`(tateProfiniteZero_padic_addEquiv …).symm`: it identifies the corrected
degree-`0` target `tateProfinitePadicZero A p = ℤ_[p] ⊗ A^G` with `A^G ⊗ ℤ_[p]`
(swapping the tensor factors, then transporting the `ℤ_[p]` factor from the
`restrictScalars` `Module ℤ` structure to the plain one).  Reified here — from the
definition of `tateProfinitePadicZero_invLimPrimary_addEquiv` in `TateConnecting.lean`
— so the base-change naturality of the degree-`0` `p`-adic equiv factors cleanly. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- `@[implicit_reducible]`: a transparent wrapper — the composite `TensorProduct.comm` then
-- `TensorProduct.congr (refl) (restrictScalars relabel)`, with the two `Module ℤ` structures
-- pinned by `letI` to `TensorProduct.instModule`.
@[implicit_reducible]
noncomputable def padicZeroTensorBridge :
    tateProfinitePadicZero A p ≃+
      TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A) ℤ_[p] := by
  -- Pin the two ambient `Module ℤ` structures on the tensor carriers to
  -- `TensorProduct.instModule` (as in the definition of
  -- `tateProfinitePadicZero_invLimPrimary_addEquiv`), so this reification is
  -- *definitionally* the bridge that definition uses (`…_eq` below is `rfl`).
  letI iT : Module ℤ (TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A) ℤ_[p]) :=
    TensorProduct.instModule
  letI iTr : Module ℤ (TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A)
      ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))) :=
    TensorProduct.instModule
  exact ((TensorProduct.comm ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))
        ((Rep.invariantsFunctor ℤ G).obj A)).trans
    (TensorProduct.congr
      (LinearEquiv.refl ℤ ((Rep.invariantsFunctor ℤ G).obj A))
      (show ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj
              (ModuleCat.of ℤ_[p] ℤ_[p])) ≃ₗ[ℤ] ℤ_[p]
        from AddEquiv.toIntLinearEquiv (AddEquiv.refl ℤ_[p])))).toAddEquiv

/-- `tateProfinitePadicZero_invLimPrimary_addEquiv` is definitionally the tensor
bridge composed with `(tateProfiniteZero_padic_addEquiv …).symm` (matching its
construction in `TateConnecting.lean`). -/
theorem tateProfinitePadicZero_invLimPrimary_addEquiv_eq
    [Module.Finite ℤ A] (hd : IsDiscrete A)
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    tateProfinitePadicZero_invLimPrimary_addEquiv A hd p hG
      = (padicZeroTensorBridge A p).trans
          (tateProfiniteZero_padic_addEquiv A hd p hG).symm :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `A^G` is a finite `ℤ`-module for the `AddCommGroup.toIntModule` structure: transported
from `invariantsFunctor_moduleFinite`, which is stated over the `ModuleCat` `.isModule`. -/
theorem moduleFinite_invariants_toIntModule [Module.Finite ℤ A] :
    @Module.Finite ℤ ↥A.ρ.invariants _ _ (AddCommGroup.toIntModule _) :=
  @Module.Finite.equiv ℤ ↥A.ρ.invariants ↥A.ρ.invariants _ _
    ((Rep.invariantsFunctor ℤ G).obj A).isModule _ (AddCommGroup.toIntModule _)
    (invariantsFunctor_moduleFinite A)
    (@AddEquiv.toIntLinearEquiv ↥A.ρ.invariants ↥A.ρ.invariants _ _
      ((Rep.invariantsFunctor ℤ G).obj A).isModule (AddCommGroup.toIntModule _)
      (AddEquiv.refl ↥A.ρ.invariants))

omit [TotallyDisconnectedSpace G] in
/-- **Factor: base-change naturality of `normPadicCofinalEquiv` on the norm filtration.**
`normPadicCofinalEquiv` (for `B_ = normFiltration`, over the `AddCommGroup.toIntModule`
structure on `A^G`) intertwines `invLimPrimaryMap A B f p` with `φ ⊗ id_{ℤ_[p]}`. This is the
chain of the three factor squares (`invLimPrimary_equiv_invLim_ker_naturality_apply`,
`invLimEquivOfCofinal_naturality_apply`, `tensorPadic_equiv_invLim_padic'_symm_naturality_apply`)
through `normPadicCofinalEquiv_apply`; the finiteness/cofinality hypotheses are free. -/
theorem normPadicCofinalEquiv_normFiltration_naturality
    [Module.Finite ℤ A] [Module.Finite ℤ B]
    [∀ l, Finite (↥A.ρ.invariants ⧸ normFiltration A l)]
    [∀ l, Finite (↥B.ρ.invariants ⧸ normFiltration B l)]
    (hfinA hfinB hcofA hcofB) (g : ↥(invLimPrimary (normFiltration A) p)) :
    haveI := moduleFinite_invariants_toIntModule A
    haveI := moduleFinite_invariants_toIntModule B
    -- the tensor `A^G ⊗ ℤ_[p]` of `normPadicCofinalEquiv` is over `AddCommGroup.toIntModule`
    letI : Module ℤ ↑((Rep.invariantsFunctor ℤ G).obj A) := AddCommGroup.toIntModule _
    letI : Module ℤ ↑((Rep.invariantsFunctor ℤ G).obj B) := AddCommGroup.toIntModule _
    normPadicCofinalEquiv p (normFiltration B) hfinB (normFiltration_directed B) hcofB
        (invLimPrimaryMap A B f p g)
      = LinearMap.rTensor ℤ_[p]
          ((Rep.invariantsFunctor ℤ G).map f).hom.toAddMonoidHom.toIntLinearMap
          (normPadicCofinalEquiv p (normFiltration A) hfinA (normFiltration_directed A) hcofA
            g) := by
  -- `ℤ`-finiteness of the invariants `A^G`, `B^G` over the `AddCommGroup.toIntModule`
  -- structure; consumed by the third factor square.
  have hAfin := moduleFinite_invariants_toIntModule A
  have hBfin := moduleFinite_invariants_toIntModule B
  have hAGfinZ : @Module.Finite ℤ ↑((Rep.invariantsFunctor ℤ G).obj A) _ _
      (AddCommGroup.toIntModule _) := hAfin
  have hBGfinZ : @Module.Finite ℤ ↑((Rep.invariantsFunctor ℤ G).obj B) _ _
      (AddCommGroup.toIntModule _) := hBfin
  -- Rewrite each side separately (`conv_lhs`/`conv_rhs`): an unscoped `rw` also tries every
  -- other `DFunLike.coe` application of the goal against the lemma's pattern, and each failing
  -- check unfolds the `invLim`/`invLimPrimary`/tensor equivs.
  conv_lhs =>
    rw [normPadicCofinalEquiv_apply p _ hfinB _ hcofB (normFiltration_directed B)
        (kerPrimary_directed _ p (normFiltration_directed B)) (smulRange_pow_directed p)
        (smulRange_pow_le_kerPrimary _ p) (kerPrimary_le_smulRange_pow _ p hcofB),
      invLimPrimary_equiv_invLim_ker_naturality_apply A B f p (normFiltration_directed A)
        (normFiltration_directed B) g,
      invLimEquivOfCofinal_naturality_apply A B f p
        (kerPrimary_directed _ p (normFiltration_directed A)) (smulRange_pow_directed p)
        (smulRange_pow_le_kerPrimary _ p) (kerPrimary_le_smulRange_pow _ p hcofA)
        (kerPrimary_directed _ p (normFiltration_directed B)) (smulRange_pow_directed p)
        (smulRange_pow_le_kerPrimary _ p) (kerPrimary_le_smulRange_pow _ p hcofB),
      tensorPadic_equiv_invLim_padic'_symm_naturality_apply A B f p]
  conv_rhs =>
    rw [normPadicCofinalEquiv_apply p _ hfinA _ hcofA (normFiltration_directed A)
      (kerPrimary_directed _ p (normFiltration_directed A)) (smulRange_pow_directed p)
      (smulRange_pow_le_kerPrimary _ p) (kerPrimary_le_smulRange_pow _ p hcofA)]

/-- **Factor: base-change naturality of `tateProfiniteZero_padic_addEquiv`.**
The canonical equiv `invLimPrimary (normFiltration A) p ≃+ A^G ⊗ ℤ_[p]` intertwines
`invLimPrimaryMap A B f p` (on the `varprojlim` side) with the base change
`φ ⊗ id_{ℤ_[p]}` (on the tensor side), for `φ = (invariantsFunctor ℤ G).map f`.
This is `normPadicCofinalEquiv_normFiltration_naturality` (the three factor squares)
transported along the identity `Module ℤ` transport internal to
`tateProfiniteZero_padic_addEquiv` (`tateProfiniteZero_padic_addEquiv_apply`,
`rTensor_congr_transfer`). -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p)
theorem tateProfiniteZero_padic_addEquiv_naturality
    [Module.Finite ℤ A] [Module.Finite ℤ B] (hdA : IsDiscrete A) (hdB : IsDiscrete B)
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (g : ↥(invLimPrimary (normFiltration A) p)) :
    tateProfiniteZero_padic_addEquiv B hdB p hG (invLimPrimaryMap A B f p g)
      = LinearMap.rTensor ℤ_[p] ((Rep.invariantsFunctor ℤ G).map f).hom
          (tateProfiniteZero_padic_addEquiv A hdA p hG g) := by
  have hAfin := moduleFinite_invariants_toIntModule A
  have hBfin := moduleFinite_invariants_toIntModule B
  have hAfinq := finite_invariants_quot_normFiltration A
  have hBfinq := finite_invariants_quot_normFiltration B
  have hcofA := exists_normFiltration_le_smulRange A hdA p hG
  have hcofB := exists_normFiltration_le_smulRange B hdB p hG
  -- Expand both equivs into `normPadicCofinalEquiv` followed by the identity `Module ℤ`
  -- transport, then apply the `normPadicCofinalEquiv` square.
  rw [tateProfiniteZero_padic_addEquiv_apply B hdB p hG hBfinq (normFiltration_directed B) hcofB,
    tateProfiniteZero_padic_addEquiv_apply A hdA p hG hAfinq (normFiltration_directed A) hcofA,
    normPadicCofinalEquiv_normFiltration_naturality A B f p hAfinq hBfinq hcofA hcofB g]
  -- The remaining goal is exactly the generic module-transport bridge, with the two
  -- `TensorProduct.congr` transports being (element-wise) the identity `A^G ≃+ (…).obj A`.
  exact rTensor_congr_transfer p
    (@AddEquiv.toIntLinearEquiv ↥A.ρ.invariants ↥((Rep.invariantsFunctor ℤ G).obj A) _ _
      (AddCommGroup.toIntModule _) ((Rep.invariantsFunctor ℤ G).obj A).isModule
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl })
    (@AddEquiv.toIntLinearEquiv ↥B.ρ.invariants ↥((Rep.invariantsFunctor ℤ G).obj B) _ _
      (AddCommGroup.toIntModule _) ((Rep.invariantsFunctor ℤ G).obj B).isModule
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl })
    ((Rep.invariantsFunctor ℤ G).map f).hom
    ((Rep.invariantsFunctor ℤ G).map f).hom.toAddMonoidHom.toIntLinearMap
    (fun _ => rfl) _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Factor: base-change naturality of the tensor bridge.** `padicZeroTensorBridge`
intertwines the degree-`0` `p`-primary induced map `tateProfiniteMapPZero A B f p`
(the `⊗ ℤ_p` image `id ⊗ φ` of the invariants map on `ℤ_[p] ⊗ A^G`) with the base
change `φ ⊗ id_{ℤ_[p]}` on `A^G ⊗ ℤ_[p]`.  This is naturality of `TensorProduct.comm`
together with the (additively trivial) `congr` module transport. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the tensor bridge)
theorem padicZeroTensorBridge_naturality [Module.Finite ℤ A] [Module.Finite ℤ B]
    (y : tateProfinitePadicZero A p) :
    padicZeroTensorBridge B p ((tateProfiniteMapPZero A B f p).hom y)
      = LinearMap.rTensor ℤ_[p] ((Rep.invariantsFunctor ℤ G).map f).hom
          (padicZeroTensorBridge A p y) := by
  -- Both sides are additive in `y`, so reduce to simple tensors `s ⊗ₜ a`
  -- (`s : ℤ_[p]` via `restrictScalars`, `a : A^G`) via `TensorProduct.inductionOn`.
  induction y using TensorProduct.inductionOn with
  | add x z hx hz =>
    -- `erw` (plain `rw` fails): the three `map_add`s are stated at the maps' own
    -- (`ModuleCat`/`AddEquiv`) `Add` instances, which only agree with the `TensorProduct`
    -- `Add` that `inductionOn` produces after unfolding `ModuleCat.ExtendScalars.obj'` at
    -- default transparency (Mathlib's own `ExtendScalars.map'_comp` uses `erw` here too).
    -- A term chain (`(congrArg _ (map_add _ x z)).trans …`) only relocates that
    -- unification: it fails under `with_implicit exact` (review of worktree_000426).
    erw [map_add (tateProfiniteMapPZero A B f p).hom]
    rw [map_add (padicZeroTensorBridge B p)]
    erw [map_add (padicZeroTensorBridge A p) x z]
    rw [hx, hz]
    -- The remaining goal `rTensor (bA x) + rTensor (bA z) = rTensor (bA x + bA z)` is the
    -- additivity of `rTensor` as a *term* (a `rw`/`erw` cannot match the `+` across the
    -- `TensorProduct` module diamond, but `exact` closes it up to defeq).
    exact (map_add (LinearMap.rTensor ℤ_[p] ((Rep.invariantsFunctor ℤ G).map f).hom)
      (padicZeroTensorBridge A p x) (padicZeroTensorBridge A p z)).symm
  | tmul s a =>
    -- LHS: `tateProfiniteMapPZero = extendScalars.map φ` sends `s ⊗ₜ a ↦ s ⊗ₜ φ a`
    -- (definitional via `LinearMap.baseChange`); then the bridge swaps factors
    -- to `φ a ⊗ₜ s`.
    -- RHS: bridge sends `s ⊗ₜ a ↦ a ⊗ₜ s`, then `rTensor φ` sends `a ⊗ₜ s ↦ φ a ⊗ₜ s`.
    rfl

/-- **Base-change naturality of the degree-`0` `p`-adic equiv**
(`profinite-cohom:topology` (ii)).  The equiv
`tateProfinitePadicZero_invLimPrimary_addEquiv` intertwines the degree-`0`
`p`-primary induced map `tateProfiniteMapPZero A B f p` with the `varprojlim`-side
base-change map `invLimPrimaryMap A B f p`.  Assembled from the tensor-bridge
square (`padicZeroTensorBridge_naturality`) and the
`tateProfiniteZero_padic_addEquiv` square
(`tateProfiniteZero_padic_addEquiv_naturality`), themselves the three factor
squares `-6-2`/`-6-3`/`-6-4` plus the module-transport bridges. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p)
theorem tateProfinitePadicZero_invLimPrimary_addEquiv_naturality
    [Module.Finite ℤ A] [Module.Finite ℤ B] (hdA : IsDiscrete A) (hdB : IsDiscrete B)
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    (tateProfinitePadicZero_invLimPrimary_addEquiv B hdB p hG).toAddMonoidHom.comp
        (tateProfiniteMapPZero A B f p).hom.toAddMonoidHom
      = (invLimPrimaryMap A B f p).comp
          (tateProfinitePadicZero_invLimPrimary_addEquiv A hdA p hG).toAddMonoidHom := by
  rw [tateProfinitePadicZero_invLimPrimary_addEquiv_eq (A := B) (p := p) (hd := hdB) (hG := hG),
    tateProfinitePadicZero_invLimPrimary_addEquiv_eq (A := A) (p := p) (hd := hdA) (hG := hG)]
  refine AddMonoidHom.ext fun y => ?_
  -- Unfold the bundled composites by name, scoped to each side (`conv`), so the closing term
  -- needs no `AddMonoidHom.comp`/`AddEquiv.trans` unfolding (passes `.implicit`; ~100–125k
  -- heartbeats, against 345k for the unscoped `rw` chain).
  conv_lhs => rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply,
    LinearMap.toAddMonoidHom_coe]
  conv_rhs => rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply]
  -- Close by a term (no `rw` on the large tensor carriers, where each `kabstract` tries the
  -- pattern against every other `DFunLike.coe` subterm): transport the tensor-bridge square
  -- across `(tateProfiniteZero_padic_addEquiv B …).symm`, then use the
  -- `tateProfiniteZero_padic_addEquiv` square at `(tateProfiniteZero_padic_addEquiv A …).symm _`.
  exact (congrArg (tateProfiniteZero_padic_addEquiv B hdB p hG).symm
      ((padicZeroTensorBridge_naturality A B f p y).trans
        ((tateProfiniteZero_padic_addEquiv_naturality A B f p hdA hdB hG _).trans
          (congrArg (LinearMap.rTensor ℤ_[p] ((Rep.invariantsFunctor ℤ G).map f).hom)
            (AddEquiv.apply_symm_apply _ _))).symm)).trans
    (AddEquiv.symm_apply_apply _ _)

-- Length (~55 lines): necessary as written — the bridge is the composite `e₁.trans (e₂.trans
-- e₃.symm)` and each factor square is already its own theorem
-- (`tateProfinite_zero_addEquiv_invLim_naturality`,
-- `invLimPSylow_addEquiv_invLimPrimary_naturality`,
-- `tateProfinitePadicZero_invLimPrimary_addEquiv_naturality`); the proof only instantiates them,
-- and most lines are the explicit statements of the intermediate `have`s over long carrier
-- names. The finiteness set-up is the extracted `finite_invariants_quot_normFiltration`. A generic
-- "three naturality squares compose" lemma does not fit: factor 1 enters through its `p`-Sylow
-- restriction (`hF1`). Not circular: the factors are proved independently above.
/-- **Assembly: `q_*` naturality of the degree-`0` `p`-adic bridge**
(`profinite-cohom:topology` (ii)). The bridge iso intertwines the degree-`0`
profinite map `tateProfiniteMap A B f 0` restricted to the `p`-Sylow
(`pSylowRestrict`) with the `p`-primary base-change map `tateProfiniteMapPZero`.
Assembled from the three factor squares through
`tateProfiniteZeroPSylow_padic_bridge = e₁.trans (e₂.trans e₃.symm)`:
* factor-1 `tateProfinite_zero_addEquiv_invLim_naturality` (its `p`-Sylow
  restriction, via `abelianProfinitePSylow_congr = pSylowRestrict`);
* factor-2 `invLimPSylow_addEquiv_invLimPrimary_naturality`;
* factor-3 `tateProfinitePadicZero_invLimPrimary_addEquiv_naturality`. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p)
theorem tateProfiniteZeroPSylow_padic_bridge_naturality
    [Module.Finite ℤ A] [Module.Finite ℤ B] (hdA : IsDiscrete A) (hdB : IsDiscrete B)
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    (tateProfiniteZeroPSylow_padic_bridge B hdB p hG).toAddMonoidHom.comp
        (pSylowRestrict (tateProfiniteMap A B f 0).hom.toAddMonoidHom p)
      = (tateProfiniteMapPZero A B f p).hom.toAddMonoidHom.comp
          (tateProfiniteZeroPSylow_padic_bridge A hdA p hG).toAddMonoidHom := by
  have hfinA := finite_invariants_quot_normFiltration A
  have hfinB := finite_invariants_quot_normFiltration B
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe]
  -- Unfold the bridge `= e₁.trans (e₂.trans e₃.symm)` into its three factors.
  conv_lhs => rw [tateProfiniteZeroPSylow_padic_bridge_apply B hdB p hG]
  conv_rhs => rw [tateProfiniteZeroPSylow_padic_bridge_apply A hdA p hG x]
  -- Factor-1, restricted to the `p`-Sylow: `abelianProfinitePSylow_congr` of the
  -- factor-1 whole-group square (both underlying values agree by the square).
  have hF1 :
      abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim B)
          ((pSylowRestrict (tateProfiniteMap A B f 0).hom.toAddMonoidHom p) x)
        = (((invLimNormMap A B f).comp
              (abelianProfinitePSylow p ↥(invLim (normFiltration A))).subtype).codRestrict
            _ (fun y => ClassFieldTheory.map_mem_abelianProfinitePSylow
                (invLimNormMap A B f) p y.property))
          (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (tateProfinite_zero_addEquiv_invLim_naturality A B f) x.val
  -- Factor-2 square applied to the `p`-Sylow image of `x`.
  have hF2 := DFunLike.congr_fun
    (invLimPSylow_addEquiv_invLimPrimary_naturality (A := A) (B := B) (f := f) (p := p))
    (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x)
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hF2
  -- Compose factor-1 (restricted) with factor-2: the `e₁`–`e₂` corner.
  have step12 :
      (invLimPSylow_addEquiv_invLimPrimary (normFiltration B) p)
          (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim B)
            ((pSylowRestrict (tateProfiniteMap A B f 0).hom.toAddMonoidHom p) x))
        = invLimPrimaryMap A B f p
            ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p)
              (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x)) :=
    (congrArg (invLimPSylow_addEquiv_invLimPrimary (normFiltration B) p) hF1).trans hF2
  -- Factor-3 square (forward orientation) at `z = e₃A⁻¹ (e₂A (e₁A x))`.
  have hF3 := DFunLike.congr_fun
    (tateProfinitePadicZero_invLimPrimary_addEquiv_naturality
      (A := A) (B := B) (f := f) (p := p) hdA hdB hG)
    ((tateProfinitePadicZero_invLimPrimary_addEquiv A hdA p hG).symm
      ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p)
        (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x)))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe] at hF3
  -- `e₃B (q_p (e₃A⁻¹ W)) = invLimPrimaryMap W`, using `e₃A (e₃A⁻¹ W) = W`.
  have h3 :
      (tateProfinitePadicZero_invLimPrimary_addEquiv B hdB p hG)
          ((tateProfiniteMapPZero A B f p).hom
            ((tateProfinitePadicZero_invLimPrimary_addEquiv A hdA p hG).symm
              ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p)
                (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x))))
        = invLimPrimaryMap A B f p
            ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p)
              (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A) x)) :=
    hF3.trans (congrArg (invLimPrimaryMap A B f p) (AddEquiv.apply_symm_apply _ _))
  -- Assemble: transport `step12` across `e₃B⁻¹`, then use `h3` through `symm_apply_eq`.
  exact (congrArg (fun t => (tateProfinitePadicZero_invLimPrimary_addEquiv B hdB p hG).symm t)
      step12).trans
    ((AddEquiv.symm_apply_eq (tateProfinitePadicZero_invLimPrimary_addEquiv B hdB p hG)).mpr
      h3.symm)

end AssembleZeroPadic

end Naturality

end ContinuousCohomology
