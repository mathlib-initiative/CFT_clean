/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# The `p`-Sylow subgroup `X(p)` of an abelian profinite group

This module introduces the `p`-primary part `X(p)` used both in the `p`-part
refinement of the level-compact Tate long exact sequence (blueprint
`\label{cf:tate-les-lc}`(iii)) and in the abstract duality theorem (blueprint
`\label{dual:abstract}`). Both consumers need the *profinite* reading of `X(p)`,
so the notion lives here — low in the DAG, under `ClassFormations` — and the
duality layer imports it rather than redefining it.

The blueprint's legend (blueprint.tex ~8360, `dual:abstract`) fixes the meaning:

> Here, for an abelian **profinite** group `X` and a prime `p`, `X(p)` denotes
> the (unique) `p`-Sylow subgroup of `X`, and for a **discrete torsion** group
> its `p`-primary component.

For a *finite* abelian group these coincide with `AddCommGroup.primaryComponent`.
But for a general *profinite* abelian group they differ:
`AddCommGroup.primaryComponent` only sees elements of *finite* `p`-power order,
whereas the `p`-Sylow of `ℤ_p` is all of `ℤ_p` (which is torsion-free). This is
exactly why the torsion-based reading of `cf:tate-les-lc`(iii) fails in degrees
`≤ 0` (the profinite Tate groups there are generally not torsion), and the
faithful `p`-part must be this `p`-Sylow.

## The profinite `p`-Sylow, canonically

For a profinite abelian group `X = varprojlim Xᵢ` (the `Xᵢ` finite) the blueprint
identifies `X(p)` with `varprojlim Xᵢ(p)`; it is the *unique* `p`-Sylow subgroup
(uniqueness because `X` is abelian). We give a **canonical, choice-free**
description valid intrinsically on any abelian group:
`X(p) = ⋂_{m ≥ 1, p ∤ m} m • X`, the intersection over positive integers coprime
to `p` of the image subgroups `m • X` (the ranges of `nsmulAddMonoidHom m`). For a
profinite abelian `X` each `m • X` is closed (image of the compact `X` under the
continuous map `x ↦ m • x`), so `X(p)` is a closed subgroup, and it is exactly the
`p`-Sylow: writing `X = ∏_ℓ X(ℓ)`, any `m` coprime to `p` acts invertibly on the
`p`-part while driving the prime-to-`p` parts to `0` in the limit (e.g. for
`X = ℤ_q`, `q ≠ p`, `⋂_n qⁿ ℤ_q = 0`; for `X = ℤ_p`, every `m` coprime to `p` is a
unit so `m • ℤ_p = ℤ_p`).

## Reuse

* multiplication-by-`m` endomorphism : `nsmulAddMonoidHom` (Mathlib).
* discrete `p`-primary component : `AddCommGroup.primaryComponent` (Mathlib).
-/

@[expose] public section

namespace ClassFieldTheory

/-- **The `p`-Sylow subgroup `X(p)` of an abelian profinite group** (blueprint
`dual:abstract`, the `X(p)` legend). Defined canonically as the intersection over
all positive integers `m` coprime to `p` of the image subgroups `m • X`
(`= (nsmulAddMonoidHom m).range`).

For a profinite abelian `X` this is the (unique) `p`-Sylow subgroup: each `m • X`
is a closed subgroup, and the intersection kills every prime-to-`p` part while
fixing the `p`-part. For `X = ℤ_p` it gives `ℤ_p` (all `m` coprime to `p` are
units), and for `X = ℤ_q` with `q ≠ p` it gives `0` — matching the blueprint,
unlike `AddCommGroup.primaryComponent`, which only sees finite-order elements.

Stated intrinsically for any `AddCommGroup`; the profinite hypotheses are not
needed for the definition, only for the "`= p`-Sylow / closed" interpretation. -/
-- blueprint.tex dual:abstract / cf:tate-les-lc (the `X(p)` = p-Sylow legend)
def abelianProfinitePSylow (p : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  ⨅ m : {m : ℕ // 0 < m ∧ ¬ p ∣ m}, (nsmulAddMonoidHom (α := X) m.val).range

-- A transparent one-line wrapper (an `⨅` of the ranges of the known maps
-- `nsmulAddMonoidHom m`); `mem_abelianProfinitePSylow` below is its API lemma.  Tagged
-- `implicit_reducible` so that unfolding it is not a seam (PORT_STANDARD.md rule 2).
attribute [implicit_reducible] abelianProfinitePSylow

/-- Membership in `abelianProfinitePSylow`: `x ∈ X(p)` iff for every positive `m`
coprime to `p` there is `y` with `m • y = x` (i.e. `x` is `m`-divisible for all
`m` coprime to `p`). -/
theorem mem_abelianProfinitePSylow {p : ℕ} {X : Type*} [AddCommGroup X] {x : X} :
    x ∈ abelianProfinitePSylow p X ↔
      ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∃ y : X, m • y = x := by
  simp only [abelianProfinitePSylow, AddSubgroup.mem_iInf, AddMonoidHom.mem_range]
  constructor
  · intro h m hm hp
    obtain ⟨y, hy⟩ := h ⟨m, hm, hp⟩
    exact ⟨y, by simpa using hy⟩
  · intro h m
    obtain ⟨y, hy⟩ := h m.val m.property.1 m.property.2
    exact ⟨y, by simpa using hy⟩

/-- An additive-group homomorphism sends the `p`-Sylow subgroup into the
`p`-Sylow subgroup: if `x` is `m`-divisible for every `m` coprime to `p`
(`x = m • y`), then `f x = m • f y` is too. This is the functoriality that lets
each map of the `cf:tate-les-lc`(iii) sequence restrict to a homomorphism between
the `p`-Sylow parts. -/
theorem map_mem_abelianProfinitePSylow {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) {x : X} (hx : x ∈ abelianProfinitePSylow p X) :
    f x ∈ abelianProfinitePSylow p Y := by
  rw [mem_abelianProfinitePSylow] at hx ⊢
  intro m hm hp
  obtain ⟨y, hy⟩ := hx m hm hp
  exact ⟨f y, by rw [← map_nsmul, hy]⟩

/-- **Comap of the `p`-Sylow along an additive equivalence.** For an `AddEquiv`
`e : X ≃+ Y`, pulling back `Y(p)` along `e` recovers `X(p)`.  Each defining image
subgroup `m • Y` pulls back to `m • X` (surjectivity gives a preimage, injectivity
lets us factor it through `m •`), and comap commutes with the defining `⨅`. -/
theorem comap_abelianProfinitePSylow_addEquiv {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (e : X ≃+ Y) (p : ℕ) :
    (abelianProfinitePSylow p Y).comap e.toAddMonoidHom = abelianProfinitePSylow p X := by
  ext x
  simp only [AddSubgroup.mem_comap, mem_abelianProfinitePSylow, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro h m hm hp
    obtain ⟨y, hy⟩ := h m hm hp
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply, hy]
  · intro h m hm hp
    obtain ⟨z, hz⟩ := h m hm hp
    exact ⟨e z, by rw [← map_nsmul, hz]⟩

/-!
## Relation to the discrete `p`-primary component (blueprint.tex ~7548–7642)

The blueprint reads `X(p)`, for a *discrete torsion* group `X`, as the `p`-primary
component `AddCommGroup.primaryComponent X p` (elements of `p`-power order). The
canonical `abelianProfinitePSylow` used uniformly in `tateLES_pPart` always
*contains* the primary component (`primaryComponent_le_abelianProfinitePSylow`),
and the two agree for **finite** or, more generally, **reduced** torsion groups.

**They do not agree for a general discrete torsion group.** Counterexample: the
Prüfer group `ℤ(q^∞)` for a prime `q ≠ p` is *divisible*, so `m • X = X` for every
`m`, hence `abelianProfinitePSylow p X = ⊤`; but every element has `q`-power order,
so `AddCommGroup.primaryComponent X p = ⊥`. The obstruction is exactly a nonzero
prime-to-`p` *divisible* part. So the faithful degree-`≥ 1` object is
`AddCommGroup.primaryComponent`, and the exactness that the degree-`≥ 1` half of
`tateLES_pPart` needs is the exactness of the **primary-component** functor on
torsion groups, proved below.
-/

/-- **The `p`-primary component is contained in the profinite `p`-Sylow**
(`p` prime). If `p ^ k • x = 0` then `x` is `m`-divisible for every `m` coprime
to `p` (Bézout: `a·m + b·p^k = 1` gives `x = m • (a • x)`), so
`x ∈ ⋂_{p ∤ m} m • X = abelianProfinitePSylow p X`.

The reverse inclusion holds for *reduced* torsion groups but **fails** for
divisible torsion groups (e.g. the Prüfer `q`-group, `q ≠ p`), so this is only an
inclusion in general — see the module note above. -/
-- blueprint.tex cf:tate-les-lc (X(p) legend; primary component ≤ profinite p-Sylow)
theorem primaryComponent_le_abelianProfinitePSylow {p : ℕ} (hp : p.Prime)
    (X : Type*) [AddCommGroup X] :
    AddCommGroup.primaryComponent X p ≤ abelianProfinitePSylow p X := by
  intro x hx
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨k, hk⟩ := hx
  rw [mem_abelianProfinitePSylow]
  intro m hm hpm
  -- `m` is coprime to `p` (prime, not dividing `m`), hence to `p^k`.
  have hcop : Nat.Coprime m (p ^ k) :=
    (Nat.Coprime.pow_right k ((hp.coprime_iff_not_dvd.mpr hpm).symm))
  set q : ℕ := p ^ k with hq
  set a : ℤ := Int.gcdA (m : ℤ) ((q : ℕ) : ℤ) with ha
  set b : ℤ := Int.gcdB (m : ℤ) ((q : ℕ) : ℤ) with hb
  -- Bézout: `1 = m * a + q * b` over `ℤ`.
  have hbez : (1 : ℤ) = (m : ℤ) * a + (q : ℤ) * b := by
    have hgab := Int.gcd_eq_gcd_ab (m : ℤ) ((q : ℕ) : ℤ)
    have hg1 : Int.gcd (m : ℤ) ((q : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [hg1] at hgab
    simpa [ha, hb] using hgab
  refine ⟨a • x, ?_⟩
  -- `m • (a • x) = (m*a) • x = (1 - q*b) • x = x - b • (q • x) = x`.
  have hpx : (q : ℕ) • x = 0 := hk
  calc m • (a • x)
      = ((m : ℤ) * a) • x := by
        rw [← natCast_zsmul (n := m), mul_smul]
    _ = ((1 : ℤ) - (q : ℤ) * b) • x := by rw [hbez]; ring_nf
    _ = x - b • (((q : ℕ) : ℤ) • x) := by
        rw [sub_smul, one_smul, mul_comm, mul_smul]
    _ = x := by
        rw [natCast_zsmul, hpx, smul_zero, sub_zero]

/-- For a **finite** abelian group the profinite `p`-Sylow subgroup `X(p)`
coincides with the (Mathlib) `p`-primary component `AddCommGroup.primaryComponent`.
Every element is torsion, so the divisible-torsion (Prüfer) pathology that
separates them in general cannot occur.  This is the finite-layer bridge used in
the compactness route to the `p`-primary membership crux (blueprint.tex
~7615–7642, `\label{cf:tate-les-lc}`(iii)): once `δ⁰(x)` is shown to land in a
*finite* group, profinite-`p`-divisibility (`abelianProfinitePSylow`) upgrades to
genuine `p`-power torsion (`primaryComponent`).

Proof of the nontrivial `⊆`: with `n = exp X = pᵏ·m` (`m = ordCompl[p] n`,
`p ∤ m`), membership in `X(p)` gives `y` with `m • y = x`; then
`pᵏ • x = pᵏ • (m • y) = n • y = 0`, so `x` has `p`-power order. -/
-- blueprint.tex cf:tate-les-lc (iii): for finite groups X(p) = primaryComponent
theorem abelianProfinitePSylow_eq_primaryComponent {p : ℕ} (hp : p.Prime)
    (X : Type*) [AddCommGroup X] [Finite X] :
    abelianProfinitePSylow p X = AddCommGroup.primaryComponent X p := by
  refine le_antisymm (fun x hx => ?_)
    (primaryComponent_le_abelianProfinitePSylow hp X)
  set n := AddMonoid.exponent X with hn
  have hn0 : n ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  set k := n.factorization p with hk
  set m := ordCompl[p] n with hm
  have hmpos : 0 < m := Nat.ordCompl_pos p hn0
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hpk_m : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [mem_abelianProfinitePSylow] at hx
  obtain ⟨y, hy⟩ := hx m hmpos hpm
  rw [AddCommGroup.mem_primaryComponent]
  refine ⟨k, ?_⟩
  rw [← hy, smul_smul, hpk_m, hn]
  exact AddMonoid.exponent_nsmul_eq_zero y

/-- An additive-group homomorphism sends the `p`-primary component into the
`p`-primary component: if `p ^ k • x = 0` then `p ^ k • f x = f (p ^ k • x) = 0`. -/
theorem map_mem_primaryComponent {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) {x : X} (hx : x ∈ AddCommGroup.primaryComponent X p) :
    f x ∈ AddCommGroup.primaryComponent Y p := by
  rw [AddCommGroup.mem_primaryComponent] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- **Restriction of an additive homomorphism to `p`-primary components.**
This is the discrete-torsion (`X(p) = AddCommGroup.primaryComponent`) analogue of
`pPrimaryMap`, used for the degree-`≥ 1` half of `tateLES_pPart`. -/
-- blueprint.tex cf:tate-les-lc (p-primary component functor on torsion groups)
def primaryComponentMap {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) :
    AddCommGroup.primaryComponent X p →+ AddCommGroup.primaryComponent Y p :=
  (f.comp (AddCommGroup.primaryComponent X p).subtype).codRestrict
    _ (fun x => map_mem_primaryComponent f p x.property)

-- A transparent wrapper: the codRestriction of the known composite
-- `f ∘ (primaryComponent X p).subtype` along `map_mem_primaryComponent`.  Tagged
-- `implicit_reducible` so that unfolding it is not a seam (PORT_STANDARD.md rule 2).
attribute [implicit_reducible] primaryComponentMap

/-- **Exactness of the `p`-primary-component functor on torsion groups**
(blueprint.tex ~7548–7642, discrete-torsion half). Given an exact pair
`f : X →+ Y`, `g : Y →+ Z` of abelian groups with `X` torsion and `p` prime, the
restrictions `X(p) → Y(p) → Z(p)` to `p`-primary components are again exact.

This is the functoriality that turns the degree-`≥ 1` (discrete torsion) part of
the unbounded two-sided Tate sequence into an exact `p`-part sequence. The key
input is that a torsion group decomposes as `⨁_ℓ X(ℓ)` and every homomorphism
respects the decomposition: an element `y ∈ Y(p)` lying in `ker g = range f`
lifts to the `p`-component `x_p = (mc) • x` of any preimage `x` (Bézout with the
prime-to-`p` part `m` of `addOrderOf x`), which lies in `X(p)` and still maps to
`y`. -/
-- blueprint.tex cf:tate-les-lc (Prop. (iii); primary-component functor is exact)
theorem exact_primaryComponentMap {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (hX : IsAddTorsion X) {p : ℕ} (hp : p.Prime)
    (f : X →+ Y) (g : Y →+ Z) (hfg : Function.Exact f g) :
    Function.Exact (primaryComponentMap f p) (primaryComponentMap g p) := by
  -- Length review (PORT_STANDARD rule 7, ~50 lines).  Is the length necessary?  Yes: the
  -- mathematical content is one Bézout split of a torsion element into its `p`-part and its
  -- prime-to-`p` part (`ordProj`/`ordCompl` of `N`, `Int.gcdA/gcdB`), and every step is
  -- either that arithmetic or the `ℕ`/`ℤ` smul cast bookkeeping it forces.  Is there a
  -- general lemma to extract?  The candidate is "multiplying a torsion element by the
  -- prime-to-`p` part of its order lands it in the `p`-primary component and preserves its
  -- image when that image is `p`-primary"; Mathlib's `AddCommGroup.primaryComponent` API
  -- has no such single-element statement, and this is its only consumer in the port, so it
  -- stays inline (a second consumer should trigger the extraction).  Is the strategy
  -- suboptimal or circular?  Neither: elementary Bézout is deliberately chosen over the
  -- primary-component direct-sum decomposition (which would need the `DirectSum` transport
  -- machinery for a one-off), and nothing here is proved from the theorem it serves.
  intro b
  constructor
  · intro hb
    -- `g (b : Y) = 0`, so `(b : Y) ∈ range f`.
    have hgy : g (b : Y) = 0 := by
      have h0 := congrArg (Subtype.val) hb
      simpa [primaryComponentMap] using h0
    obtain ⟨x, hx⟩ := (hfg (b : Y)).mp hgy
    -- `x` has finite additive order `n`; split it into `p`-part and prime-to-`p` part.
    obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp (hX x)
    obtain ⟨a', hay⟩ := (AddCommGroup.mem_primaryComponent).mp b.property
    set N : ℕ := n * p ^ a' with hNdef
    have hN0 : N ≠ 0 := Nat.mul_ne_zero hn.ne' (pow_ne_zero _ hp.pos.ne')
    have hNx : N • x = 0 := by
      rw [hNdef, mul_comm, mul_smul, hnx, smul_zero]
    set bexp : ℕ := N.factorization p with hbexp
    set mcop : ℕ := ordCompl[p] N with hmcop
    have hsplit : p ^ bexp * mcop = N :=
      Nat.ordProj_mul_ordCompl_eq_self N p
    have hndvd : ¬ p ∣ mcop := Nat.not_dvd_ordCompl hp hN0
    have hcop : Nat.Coprime mcop (p ^ bexp) :=
      Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hndvd).symm)
    set c : ℤ := Int.gcdA (mcop : ℤ) ((p ^ bexp : ℕ) : ℤ) with hc
    set d : ℤ := Int.gcdB (mcop : ℤ) ((p ^ bexp : ℕ) : ℤ) with hd
    have hbez : (1 : ℤ) = (mcop : ℤ) * c + ((p ^ bexp : ℕ) : ℤ) * d := by
      have hgab := Int.gcd_eq_gcd_ab (mcop : ℤ) ((p ^ bexp : ℕ) : ℤ)
      have hg1 : Int.gcd (mcop : ℤ) ((p ^ bexp : ℕ) : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop
      rw [hg1] at hgab
      simpa [hc, hd] using hgab
    -- The `p`-part of `x`.
    set xp : X := ((mcop : ℤ) * c) • x with hxpdef
    have hxpmem : p ^ bexp • xp = 0 := by
      rw [hxpdef, ← natCast_zsmul (n := p ^ bexp), ← mul_smul]
      rw [show ((p ^ bexp : ℕ) : ℤ) * ((mcop : ℤ) * c)
            = c * ((p ^ bexp * mcop : ℕ) : ℤ) by push_cast; ring]
      rw [hsplit, mul_smul, natCast_zsmul, hNx, smul_zero]
    -- `p ^ bexp • (b : Y) = 0`, since `a' ≤ bexp`.
    have hpby : p ^ bexp • (b : Y) = 0 := by
      have hale : a' ≤ bexp :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hN0).mp ⟨n, by rw [hNdef]; ring⟩
      rw [← Nat.sub_add_cancel hale, pow_add, mul_smul, hay, smul_zero]
    -- `f xp = (b : Y)`.
    have hfxp : f xp = (b : Y) := by
      rw [hxpdef, map_zsmul, hx]
      have hmc : (mcop : ℤ) * c = 1 - ((p ^ bexp : ℕ) : ℤ) * d := by
        linarith [hbez]
      rw [hmc, sub_smul, one_smul, mul_comm, mul_smul, natCast_zsmul, hpby, smul_zero, sub_zero]
    exact ⟨⟨xp, bexp, hxpmem⟩, Subtype.ext hfxp⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero (a : X))

/-!
## The finite-layer core: `N` is an automorphism of the `p`-part

The single non-continuous boundary `δ⁰ : Θ⁰(G,A'') → H¹(G,A')` of
`cf:tate-les-lc`(iii) is handled by lifting to a finite layer `U` with
`#(G/U) = N·pᵏ`, `(N,p) = 1`. The blueprint's key algebraic input
(blueprint.tex ~7548–7642) is that `Ĥ¹(G/U, (A')ᵁ)` is annihilated by `#(G/U)`,
so multiplication by `N` (coprime to `p`) is an *automorphism* of its `p`-part.

The following lemmas isolate that input as pure abelian-group algebra about
`abelianProfinitePSylow`, independent of the cohomology: for any abelian group
`H` annihilated by `N·pᵏ` with `p ∤ N` and `0 < N`,

* every element of `H(p)` is killed by `pᵏ` (`pow_smul_mem_eq_zero`), and
* multiplication by `N` is a bijection of `H(p)` (`bijective_nsmul_pSylow`).

The annihilation hypothesis `hann` is what
`TateCohomology.card_smul_tateCohomology` supplies at the layer.
-/

section FiniteLayer

variable {H : Type*} [AddCommGroup H] {p N k : ℕ}

/-- **Elements of the `p`-Sylow part are `pᵏ`-torsion.** If `H` is annihilated by
`N·pᵏ` with `0 < N` and `p ∤ N`, then every `x ∈ H(p)` satisfies `pᵏ • x = 0`:
by definition `x = N • y` for some `y` (divisibility by `N`, which is coprime to
`p`), so `pᵏ • x = (N·pᵏ) • y = 0`. -/
-- blueprint.tex cf:tate-les-lc (iii), finite-layer boundary argument (~7548–7642)
theorem pow_smul_mem_eq_zero (hN : 0 < N) (hp : ¬ p ∣ N)
    (hann : ∀ h : H, (N * p ^ k) • h = 0) {x : H}
    (hx : x ∈ abelianProfinitePSylow p H) : p ^ k • x = 0 := by
  rw [mem_abelianProfinitePSylow] at hx
  obtain ⟨y, hy⟩ := hx N hN hp
  -- `p ^ k • x = p ^ k • (N • y) = (N * p ^ k) • y = 0`
  calc p ^ k • x = p ^ k • (N • y) := by rw [hy]
    _ = (p ^ k * N) • y := by rw [smul_smul]
    _ = (N * p ^ k) • y := by rw [Nat.mul_comm]
    _ = 0 := hann y

private theorem isCoprime_N_pk (hp' : p.Prime) (hp : ¬ p ∣ N) :
    IsCoprime (N : ℤ) ((p : ℤ) ^ k) := by
  have hcop : Nat.Coprime N (p ^ k) :=
    (Nat.coprime_comm.mp ((hp'.coprime_iff_not_dvd).mpr hp)).pow_right k
  have := (Nat.isCoprime_iff_coprime (m := N) (n := p ^ k)).mpr hcop
  simpa using this

/-- **Multiplication by `N` is injective on the `p`-Sylow part.** With `H`
annihilated by `N·pᵏ`, `p ∤ N` and `p` prime: if `x ∈ H(p)` and `N • x = 0` then
`x = 0`. Since `gcd(N, pᵏ) = 1` there are `a, b` with `a·N + b·pᵏ = 1`, and both
`N • x = 0` (hypothesis) and `pᵏ • x = 0` (`pow_smul_mem_eq_zero`). -/
-- blueprint.tex cf:tate-les-lc (iii), finite-layer boundary argument (~7548–7642)
theorem nsmul_pSylow_eq_zero (hp' : p.Prime) (hN : 0 < N) (hp : ¬ p ∣ N)
    (hann : ∀ h : H, (N * p ^ k) • h = 0) {x : H}
    (hx : x ∈ abelianProfinitePSylow p H) (hNx : N • x = 0) : x = 0 := by
  obtain ⟨a, b, hab⟩ := isCoprime_N_pk hp' hp (k := k)
  have hpk : p ^ k • x = 0 := pow_smul_mem_eq_zero hN hp hann hx
  have hNx' : (N : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hNx
  have hpk' : ((p : ℤ) ^ k) • x = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul]; exact hpk
  calc x = ((1 : ℤ)) • x := (one_zsmul x).symm
    _ = (a * (N : ℤ) + b * (p : ℤ) ^ k) • x := by rw [hab]
    _ = a • ((N : ℤ) • x) + b • (((p : ℤ) ^ k) • x) := by
        rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hNx', hpk', smul_zero, smul_zero, add_zero]

/-- **Multiplication by `N` is surjective on the `p`-Sylow part.** With `H`
annihilated by `N·pᵏ`, `p ∤ N` and `p` prime: every `x ∈ H(p)` is `N • (a • x)`
for `a` from a Bézout relation `a·N + b·pᵏ = 1`, and `a • x` again lies in `H(p)`
(a subgroup). -/
-- blueprint.tex cf:tate-les-lc (iii), finite-layer boundary argument (~7548–7642)
theorem exists_nsmul_pSylow (hp' : p.Prime) (hN : 0 < N) (hp : ¬ p ∣ N)
    (hann : ∀ h : H, (N * p ^ k) • h = 0) {x : H}
    (hx : x ∈ abelianProfinitePSylow p H) :
    ∃ z ∈ abelianProfinitePSylow p H, N • z = x := by
  obtain ⟨a, b, hab⟩ := isCoprime_N_pk hp' hp (k := k)
  have hpk : p ^ k • x = 0 := pow_smul_mem_eq_zero hN hp hann hx
  have hpk' : ((p : ℤ) ^ k) • x = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul]; exact hpk
  refine ⟨a • x, (abelianProfinitePSylow p H).zsmul_mem hx a, ?_⟩
  have hNa : N • (a • x) = (N : ℤ) • (a • x) := (natCast_zsmul _ _).symm
  rw [hNa, smul_comm]
  calc a • ((N : ℤ) • x)
      = a • ((N : ℤ) • x) + b • (((p : ℤ) ^ k) • x) := by rw [hpk', smul_zero, add_zero]
    _ = (a * (N : ℤ) + b * (p : ℤ) ^ k) • x := by rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = (1 : ℤ) • x := by rw [hab]
    _ = x := one_zsmul x

/-- **Multiplication by `N` is a bijection of the `p`-Sylow part** (blueprint.tex
`cf:tate-les-lc`(iii), ~7548–7642). If `H` is annihilated by `N·pᵏ` with `p`
prime, `0 < N` and `p ∤ N`, then `x ↦ N • x` is a bijection of
`abelianProfinitePSylow p H`. This is the algebraic heart of the non-continuous
boundary step: `Ĥ¹(G/U,(A')ᵁ)` is annihilated by `#(G/U) = N·pᵏ`, so `N`
(coprime to `p`) acts invertibly on its `p`-part. -/
-- blueprint.tex cf:tate-les-lc (iii), finite-layer boundary argument (~7548–7642)
theorem bijective_nsmul_pSylow (hp' : p.Prime) (hN : 0 < N) (hp : ¬ p ∣ N)
    (hann : ∀ h : H, (N * p ^ k) • h = 0) :
    Function.Bijective
      (fun x : abelianProfinitePSylow p H => (N • x : abelianProfinitePSylow p H)) := by
  constructor
  · intro x y hxy
    have : N • (x : H) = N • (y : H) := by
      have := congrArg (Subtype.val) hxy
      simpa using this
    have hzero : N • ((x : H) - (y : H)) = 0 := by
      rw [smul_sub, this, sub_self]
    have hmem : (x : H) - (y : H) ∈ abelianProfinitePSylow p H :=
      (abelianProfinitePSylow p H).sub_mem x.property y.property
    have := nsmul_pSylow_eq_zero hp' hN hp hann hmem hzero
    have : (x : H) = (y : H) := by rw [sub_eq_zero] at this; exact this
    exact Subtype.ext this
  · intro x
    obtain ⟨z, hz, hzx⟩ := exists_nsmul_pSylow hp' hN hp hann x.property
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    simpa using hzx

end FiniteLayer

/-!
## The compact layer: `m` coprime to `p` is surjective onto `X(p)`

The finite-layer core above assumes a *finite* annihilation `N·pᵏ` of the whole
group. The compactness/continuity route to the `p`-primary membership crux
(`tateδ0_pSylow_mem_primaryComponent`) instead works with a **compact** ambient
group `T` and **no** annihilation hypothesis: `X(p) = ⋂_{p∤n} n•T` is the pro-`p`
part, on which an integer `m` coprime to `p` acts invertibly (it is a unit in
`ℤ_p`). The genuinely topological content is that mult-by-`m` is *surjective onto
`X(p)`* — the preimage can be chosen **inside** `X(p)`, not merely in `T`
(otherwise the divisible prime-to-`p` / Prüfer pathology reappears).

Unlike the algebraic `FiniteLayer` core this needs compactness of `T`: it fails
for a general discrete group. The proof is a Cantor-intersection (finite
intersection property) argument: for `x ∈ X(p)` the closed compact sets
`Pₙ = {y : m•y = x} ∩ n•T` are nonempty (because `x ∈ (m·n)•T`) and form a
directed family under `⊇` (as `n` ranges over positive integers coprime to `p`,
with `P_{n₁·n₂} ⊆ P_{n₁} ∩ P_{n₂}`), so their intersection is nonempty; any point
in it is a preimage of `x` lying in every `n•T`, i.e. in `X(p)`.
-/

section CompactLayer

variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] {p m : ℕ}

/-- **Cantor-intersection core for the profinite `p`-Sylow of a compact group.**
For a compact Hausdorff abelian topological group `T`, a prime `p` and a *closed*
constraint set `C ⊆ T` which meets every `n • T` with `n` positive and coprime to
`p`, some point of `C` lies in `abelianProfinitePSylow p T = ⋂_{p ∤ n} n • T`.

This is the shared skeleton of the two compact-layer lemmas below
(`exists_nsmul_pSylow_eq_of_compact`, `exists_pSylow_sub_mem_of_forall`): the sets
`Pₙ = C ∩ n•T` are closed in the compact `T`, hence compact, nonempty by
hypothesis, and directed under `⊇` (via `n = i·j`), so Cantor's intersection
theorem gives a common point; it lies in every `n•T`, i.e. in `X(p)`. -/
-- blueprint.tex cf:tate-les-lc (iii) / dual:abstract (ii) Step 3 (the Cantor step)
theorem exists_mem_abelianProfinitePSylow_of_isClosed (hp : p.Prime)
    {C : Set T} (hC : IsClosed C)
    (hCn : ∀ n : ℕ, 0 < n → ¬ p ∣ n → (C ∩ Set.range (fun z : T => n • z)).Nonempty) :
    ∃ h ∈ abelianProfinitePSylow p T, h ∈ C := by
  -- The directed family of closed sets `Pₙ = C ∩ (n•T)`, indexed by positive
  -- integers coprime to `p`.
  set t : {n : ℕ // 0 < n ∧ ¬ p ∣ n} → Set T := fun n =>
    C ∩ Set.range (fun z : T => n.val • z) with ht
  have hcont : ∀ n : ℕ, Continuous (fun z : T => n • z) := fun n =>
    continuous_const_smul n
  -- each `Pₙ` is closed …
  have htcl : ∀ n, IsClosed (t n) := by
    intro n
    refine hC.inter ?_
    have hcpt : IsCompact (Set.range (fun z : T => n.val • z)) := by
      rw [← Set.image_univ]; exact isCompact_univ.image (hcont n.val)
    exact hcpt.isClosed
  -- … hence compact (closed in a compact space) …
  have htc : ∀ n, IsCompact (t n) := fun n => (htcl n).isCompact
  -- … the index type is nonempty (take `n = 1`) …
  have hne : Nonempty {n : ℕ // 0 < n ∧ ¬ p ∣ n} := ⟨⟨1, one_pos, hp.not_dvd_one⟩⟩
  -- … each `Pₙ` is nonempty by hypothesis …
  have htn : ∀ n, (t n).Nonempty := fun n => hCn n.val n.property.1 n.property.2
  -- … and the family is directed under `⊇` (via `n = i·j`).
  have htd : Directed (· ⊇ ·) t := by
    intro i j
    refine ⟨⟨i.val * j.val, Nat.mul_pos i.property.1 j.property.1, ?_⟩, ?_, ?_⟩
    · rw [hp.dvd_mul]; push Not; exact ⟨i.property.2, j.property.2⟩
    · rintro h ⟨hh1, w, hw⟩
      refine ⟨hh1, j.val • w, ?_⟩
      change i.val • (j.val • w) = h
      rw [smul_smul]; exact hw
    · rintro h ⟨hh1, w, hw⟩
      refine ⟨hh1, i.val • w, ?_⟩
      change j.val • (i.val • w) = h
      rw [smul_smul, Nat.mul_comm]; exact hw
  -- Cantor: the intersection is nonempty; a common point lies in every `n•T`.
  obtain ⟨h, hh⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  rw [Set.mem_iInter] at hh
  refine ⟨h, ?_, (hh ⟨1, one_pos, hp.not_dvd_one⟩).1⟩
  rw [mem_abelianProfinitePSylow]
  intro n hn hnp
  exact (hh ⟨n, hn, hnp⟩).2

/-- **Multiplication by `m` (coprime to `p`) is surjective onto the profinite
`p`-Sylow of a compact abelian group.** For a compact Hausdorff abelian
topological group `T`, a prime `p`, and `0 < m` with `p ∤ m`, every `x ∈ X(p)`
has a preimage `x'` *inside* `X(p)` with `m • x' = x`.

This is the topological half of the `p`-primary membership crux
(`tateδ0_pSylow_mem_primaryComponent`, blueprint.tex ~7548–7642,
`\label{cf:tate-les-lc}`(iii)): on the pro-`p` part `X(p) = ⋂_{p∤n} n•T` an
integer `m` coprime to `p` is a `ℤ_p`-unit and acts invertibly. Compactness is
essential — the statement fails for a general (discrete) group, where the
prime-to-`p` divisible (Prüfer) part obstructs choosing the preimage inside
`X(p)`. Proof: Cantor's intersection theorem applied to the directed family of
nonempty compact closed sets `Pₙ = {y : m•y = x} ∩ n•T`. -/
-- blueprint.tex cf:tate-les-lc (iii): compact-group surjectivity onto X(p) (~7548–7642)
theorem exists_nsmul_pSylow_eq_of_compact (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    {x : T} (hx : x ∈ abelianProfinitePSylow p T) :
    ∃ x' ∈ abelianProfinitePSylow p T, m • x' = x := by
  -- Length review (PORT_STANDARD rule 7): the Cantor-intersection skeleton this proof
  -- and `exists_pSylow_sub_mem_of_forall` shared (about 40 lines each, twice) is now the
  -- general lemma `exists_mem_abelianProfinitePSylow_of_isClosed` above; what is left here
  -- is the only genuinely local content: `x ∈ (m·n)•T` gives `y = n•z` with `m•y = x`,
  -- i.e. the sets `Pₙ` are nonempty.
  have hCn : ∀ n : ℕ, 0 < n → ¬ p ∣ n →
      (((fun y : T => m • y) ⁻¹' {x}) ∩ Set.range (fun z : T => n • z)).Nonempty := by
    intro n hn hnp
    have hmn0 : 0 < m * n := Nat.mul_pos hm hn
    have hmnp : ¬ p ∣ m * n := by
      rw [hp.dvd_mul]; push Not; exact ⟨hpm, hnp⟩
    rw [mem_abelianProfinitePSylow] at hx
    obtain ⟨z, hz⟩ := hx (m * n) hmn0 hmnp
    refine ⟨n • z, ?_, z, rfl⟩
    change m • (n • z) = x
    rw [smul_smul]; exact hz
  exact exists_mem_abelianProfinitePSylow_of_isClosed hp
    (isClosed_singleton.preimage (continuous_const_smul m)) hCn

/-- **Cantor-intersection lift into the profinite `p`-Sylow modulo a closed
subgroup.** For a compact Hausdorff abelian topological group `T`, a prime `p`,
and a closed subgroup `K ≤ T` such that for every positive `n` coprime to `p` the
multiplication-by-`n` map hits every coset of `K` (`∀ y, ∃ z, n • z - y ∈ K`),
every `y : T` admits an element `h` of the profinite `p`-Sylow
`abelianProfinitePSylow p T` with `h - y ∈ K`.

This is the compact-group half of the `p`-torsion character-vanishing argument
for the `ℤ`-free `p`-part duality bridge (`dual:abstract`(ii) Step 3,
injectivity core): taking `K = ker χ` for a `pᵏ`-torsion continuous character
`χ`, the divisibility hypothesis holds because multiplication by `n` (coprime to
`p`) is invertible on the `pᵏ`-torsion image of `χ`, and the produced `h` lies in
`T(p)` where `χ` vanishes, forcing `χ y = χ h = 0`.

Proof: Cantor's intersection theorem for the directed family of nonempty compact
closed sets `Pₙ = {h : h - y ∈ K} ∩ n•T` (`n` positive coprime to `p`); any point
of the intersection lies in every `n•T`, i.e. in `T(p)`, and in `K + y`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (compact Cantor lift into T(p) modulo a closed subgroup)
theorem exists_pSylow_sub_mem_of_forall (hp : p.Prime)
    {K : AddSubgroup T} (hK : IsClosed (K : Set T))
    (hdiv : ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ y : T, ∃ z : T, n • z - y ∈ K)
    (y : T) :
    ∃ h ∈ abelianProfinitePSylow p T, h - y ∈ K := by
  -- Length review (PORT_STANDARD rule 7): the shared Cantor-intersection skeleton was
  -- extracted to `exists_mem_abelianProfinitePSylow_of_isClosed`; only the nonemptiness of
  -- `Pₙ`, which is exactly the divisibility hypothesis `hdiv`, is local to this lemma.
  refine exists_mem_abelianProfinitePSylow_of_isClosed (T := T) hp
    (C := (fun h : T => h - y) ⁻¹' (K : Set T))
    (hK.preimage (continuous_id.sub continuous_const)) ?_
  intro n hn hnp
  obtain ⟨z, hz⟩ := hdiv n hn hnp y
  exact ⟨n • z, hz, z, rfl⟩

/-- **The profinite `p`-Sylow subgroup of a compact abelian group is closed.**
`abelianProfinitePSylow p T = ⨅_{p∤m} range (m • ·)` is an intersection of the
images of the compact space `T` under the continuous maps `x ↦ m • x`; each image
is closed (compact in a Hausdorff space), so the intersection is closed. -/
theorem isClosed_abelianProfinitePSylow (p : ℕ) :
    IsClosed (abelianProfinitePSylow p T : Set T) := by
  rw [abelianProfinitePSylow, AddSubgroup.coe_iInf]
  refine isClosed_iInter (fun n => ?_)
  rw [AddMonoidHom.coe_range]
  -- Rewrite the coercion through the API lemma `nsmulAddMonoidHom_apply` rather than by `rfl`
  -- (PORT_STANDARD §0: no `have … := rfl` / `rw` defeq ladders).
  have hfun : ⇑(nsmulAddMonoidHom (α := T) n.val) = fun y => n.val • y :=
    funext fun y => nsmulAddMonoidHom_apply n.val y
  rw [hfun]
  have hcpt : IsCompact (Set.range (fun y : T => n.val • y)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (continuous_const_smul n.val)
  exact hcpt.isClosed

/-- **The comap of the profinite `p`-Sylow along a continuous hom into a compact
target is closed.**  If `f : X →+ T` is continuous and `T` is a compact Hausdorff
abelian topological group, then `(abelianProfinitePSylow p T).comap f` is a closed
subgroup of `X` (preimage of the closed `p`-Sylow `T(p)` under the continuous `f`).
Only `AddGroup X` is needed, so this applies when `X` is the (not-declared-abelian)
additive incarnation of a profinite group. -/
theorem isClosed_comap_abelianProfinitePSylow {X : Type*} [AddGroup X]
    [TopologicalSpace X] (f : X →+ T) (hf : Continuous f) (p : ℕ) :
    IsClosed ((abelianProfinitePSylow p T).comap f : Set X) := by
  rw [AddSubgroup.coe_comap]
  exact (isClosed_abelianProfinitePSylow p).preimage hf

end CompactLayer

/-!
## TODO: the canonical functorial `p`-Sylow retraction (task
`class-formations-6-5-5-1-1`)

The profinite `p`-part refinement of `cf:tate-les-lc`(iii) (blueprint.tex
~7548–7642) needs a **canonical, choice-free** continuous idempotent projection
`pSylowRetraction p X : X →+ X` onto `abelianProfinitePSylow p X` that is
*natural* in continuous homomorphisms `f : X →+ Y` (i.e.
`f ∘ pSylowRetraction p X = pSylowRetraction p Y ∘ f`). A per-group
`Classical.choose`d retraction does not give naturality, which is exactly the
property that makes the `p`-Sylow functor exact.

The faithful construction realises `X = varprojlim Xᵢ` as an inverse limit of
finite abelian layers, uses the functorial finite-group Sylow projector
`Xᵢ ↠ Xᵢ(p) ↪ Xᵢ`, and passes it to the limit; naturality is inherited from the
layerwise finite naturality. This requires infrastructure (the inverse-limit
presentation of a profinite abelian group, and the functorial finite-abelian
projector) that is currently missing from both Mathlib and this project. Rather
than commit a placeholder `def`, the construction is deferred to the children of
task `class-formations-6-5-5-1-1`:

* `class-formations-6-5-5-1-1-1` — inverse-limit presentation of a profinite
  abelian group as `varprojlim` of its finite abelian quotients;
* `class-formations-6-5-5-1-1-2` — canonical functorial `p`-Sylow projector for
  finite abelian groups;
* `class-formations-6-5-5-1-1-3` — assembly of `pSylowRetraction p X` and its
  idempotent / range / retraction / continuity properties;
* `class-formations-6-5-5-1-1-4` — naturality of `pSylowRetraction`.
-/

end ClassFieldTheory
