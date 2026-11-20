/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.Abstract

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatementPPart

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingUnbounded

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualExactRow


/-!
# Budget-safe ladder maps for the pos `p`-primary bijectivity `θᵢ(p)`, `i ≥ 2`
(`dual-5-2-2-1`)

Task `dual-5-2-2-1`.  The pos, `p`-primary analog of `GeneralBijectivityLadder`
(`dual-4-4-ladder-defs`): the budget-safe extraction of the top-level ladder
maps and `θ`-verticals for the general-`A`, `i ≥ 2` bijectivity of the restricted
map `thetaGeTwoPrimaryMap` (`CFT/Duality/Abstract.lean`).  As in the `i ≤ 0`
branch, the pieces are defined here as **top-level** declarations so the eventual
`dual-5-2-2` assembly references them by *name* and never `whnf`-unfolds the
whole map/ladder stack in one shot (`ELABORATION.md`).

## Blueprint

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (`i ≥ 2`).  The five
lemma runs over the same `ℤ`-free presentation `0 → R → F → A → 0` as the
`i ≤ 0` general branch, transported to `i ≥ 2` by the swapped profinite pairing
`cor:profinite-cup-pairing-swapped`, and restricted to the `p`-parts.  The five
lemma diagram (degrees `i-1`, `i` on the source `Hom(-,C)`-side; target degrees
`2-i`, `3-i` on the `A`-side):

```
 Θ^{i-1}(F̃)(p) → Θ^{i-1}(R̃)(p) → Θ^i(Ã)(p) → Θ^i(F̃)(p) → Θ^i(R̃)(p)   (upper)
   │θ₁              │θ₂            │θ₃          │θ₄          │θ₅
 D(F,3-i)(p) →   D(R,3-i)(p) →   D(A,2-i)(p)→ D(F,2-i)(p)→ D(R,2-i)(p)   (lower)
```

where `F̃ = Hom(F,C)`, `R̃ = Hom(R,C)`, `Ã = Hom(A,C)`, the source `p`-parts are
the `AddCommGroup.primaryComponent` of the discrete degree-`≥ 1` Tate groups
(`TateDisc`), and `D(M,j)(p)` is the `ℚ/ℤ`-dual of the target `p`-Sylow comap
subgroup `(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom` of the profinite
degree-`≤ 0` Tate group (`2-i ≤ 0`).

## This module (`dual-5-2-2-1`, defs)

* **`ThetaResolutionVerticalsPos`** — the incarnation-data bundle for the F/R/A
  corners (analog of `ThetaResolutionVerticals`), packaging the presentation
  `0 → R → F → A → 0` and, per module `M ∈ {A, F, R}`, the projection-compatible
  target profinite incarnation `eTgtM`/`hTgtπM` at degree `2-i` that
  `thetaGeTwoPrimaryMap`/`thetaGeTwoCts` consume.
* **`ladderThetaAPos`/`ladderThetaFPos`/`ladderThetaRPos`** — the three
  `θ`-verticals, the restricted `thetaGeTwoPrimaryMap` maps read through the
  bundle incarnations (analog of `ladderThetaA/F/R`).
* **`ladderThetaFPos_bijective`/`ladderThetaRPos_bijective`** — the `ℤ`-free pos
  corner iso, re-exporting `thetaGeTwoCts_bijective_free` (already proved,
  `dual-4-3-3`) at the F/R corners (analog of `ladderThetaF/R_bijective`); the
  assembly consumes them at degrees `i` (θ₄, θ₅) and `i-1` (θ₁, θ₂) by
  instantiating the bundle at the two degrees.
* **`ladderMapF1Pos`/`ladderMapF3Pos`/`ladderMapF4Pos`** — the same-degree
  (functoriality) upper maps of the `p`-part level-compact Tate LES
  (`cf:tate-les-lc`(iii), `TateLESStatementPPart`), the `primaryComponentMap`
  restrictions of `S.mapj`/`S.mapι` (analog of `ladderMapF1/F3/F4`).

## Deferred to the continuation of `dual-5-2-2-1` (see task `notes`)

* the **upper connecting map** `ladderMapF2Pos` (the positive-degree `δ` of the
  `p`-part LES, `tateδUnbounded` at degree `i-1 ≥ 1` restricted to
  `primaryComponent` and recast `(i-1)+1 = i`); and
* the **lower row maps** `ladderMapGrhoPos`/`GpiPos`/`G2Pos` — the `ℚ/ℤ`-duals of
  the A-side `p`-part Tate LES at the target degrees `2-i, 3-i ≤ 0` (so `p`-Sylow,
  not `primaryComponent`), through the target incarnations `eTgt*`, absorbing the
  swapped-pairing graded sign `(-1)^(i*(2-i)).natAbs`
  (`profiniteCupSwapped_graded_comm`) on the connecting rung.

These two clusters require pinning the negative-degree `p`-Sylow-comap codomains
to match the `θ`-vertical codomains and are recorded precisely in the task notes.
Every declaration here elaborates in isolation well under the elaboration budget.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The incarnation-data bundle `ThetaResolutionVerticalsPos`

Analog of `ThetaResolutionVerticals` (the `i ≤ 0` bundle), but for the pos
`i ≥ 2` regime: the source is discrete and the *target* `Ĥ²⁻ⁱ(G,M)` (`2-i ≤ 0`)
is profinite, so the incarnation data is a **target** projection-compatible
profinite incarnation `eTgtM`/`hTgtπM` (as consumed by `thetaGeTwoCts`), one per
corner `M ∈ {A, F, R}`, rather than the source incarnation `eSrcM` of the
`i ≤ 0` bundle. -/

-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (θ-vertical incarnation data, i ≥ 2)
structure ThetaResolutionVerticalsPos (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : IsDiscrete C) (p : ℕ) (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (A F R : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    [Module.Finite ℤ R] [Module.Free ℤ R] where
  /-- `A` is a discrete `G`-module. -/
  hAd : IsDiscrete A
  /-- `F` is a discrete `G`-module. -/
  hFd : IsDiscrete F
  /-- `R` is a discrete `G`-module. -/
  hRd : IsDiscrete R
  /-- The inclusion `R → F`. -/
  ρ : R ⟶ F
  /-- The projection `F → A`. -/
  π : F ⟶ A
  /-- The composite `ρ ≫ π` is zero. -/
  hρπ : ρ ≫ π = 0
  /-- The presentation `0 → R → F → A → 0` is short exact. -/
  hSE : (ShortComplex.mk ρ π hρπ).ShortExact
  /-- Projection-compatible profinite incarnation of the `A`-corner target
  `Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`). -/
  eTgtA : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i))
  /-- Cone-leg law of `eTgtA`. -/
  hTgtπA : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
      (tateProfiniteπ A (2 - i) hj U) (eTgtA (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a
  /-- Projection-compatible profinite incarnation of the `F`-corner target
  `Ĥ²⁻ⁱ(G,F)`. -/
  eTgtF : Additive ↥(tateProfiniteProfiniteGrp F (2 - i) hj) ≃+ ↥(tateProfinite F (2 - i))
  /-- Cone-leg law of `eTgtF`. -/
  hTgtπF : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp F (2 - i) hj)),
      (tateProfiniteπ F (2 - i) hj U) (eTgtF (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram F (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a
  /-- Projection-compatible profinite incarnation of the `R`-corner target
  `Ĥ²⁻ⁱ(G,R)`. -/
  eTgtR : Additive ↥(tateProfiniteProfiniteGrp R (2 - i) hj) ≃+ ↥(tateProfinite R (2 - i))
  /-- Cone-leg law of `eTgtR`. -/
  hTgtπR : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp R (2 - i) hj)),
      (tateProfiniteπ R (2 - i) hj U) (eTgtR (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram R (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a

/-! ## The `ℤ`-free `p`-part restriction bridge (`dual:abstract`(ii) Step 3)

The already-proved re-export `thetaGeTwoCts_bijective_free` (`dual-4-3-3`) gives
bijectivity of the **full** continuous adjoint map `thetaGeTwoCts A C … eTgt`
(from the whole discrete source `TateDisc (homRep A C) i` onto the continuous
`ℚ/ℤ`-dual of the whole profinite target `Ĥ²⁻ⁱ(G,A)`).  The five-lemma assembly
of `dual-5-2-2-4`, however, consumes the four outer corners as bijectivity of the
**`p`-primary restriction** `thetaGeTwoPrimaryMap A C … eTgt` (from the discrete
`p`-primary component of the source onto the continuous dual of the target
`p`-Sylow comap subgroup).

`thetaGeTwoPrimaryMap_bijective_free` bridges the two for a `ℤ`-free `A`: the
full-map bijection restricts to the `p`-parts because `thetaGeTwoCts` is a perfect
(Pontryagin) duality and the `p`-Sylow / `p`-primary decomposition is functorial.
The genuinely mathematical content (a profinite Pontryagin `p`-part argument) is
isolated in `dual-5-2-2-4-1-1`; the `F`/`R` corner facts below apply it. -/

/-! ### The `ℤ`-free `p`-part restriction bridge, split into injectivity/surjectivity cores

For a finitely generated `ℤ`-free discrete `A` the `p`-primary
restriction `thetaGeTwoPrimaryMap A C … eTgt` is bijective.

The full continuous adjoint `thetaGeTwoCts A C … eTgt` is a topological iso
(`thetaGeTwoCts_bijective_free`, `dual-4-3-3`), i.e. a perfect duality between the
discrete source `Ĥⁱ(G,Hom(A,C))` and the continuous `ℚ/ℤ`-dual of the profinite
target `Ĥ²⁻ⁱ(G,A)`.  `thetaGeTwoPrimaryMap` is its restriction to the source
`p`-primary component `AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p`
and to the target `p`-Sylow comap subgroup
`(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom`; the restriction is again
bijective because Pontryagin duality carries the `p`-primary source component onto
the dual of the target `p`-Sylow (the prime-to-`p` part is annihilated on both
sides).

The two directions are genuinely distinct arguments and are isolated as separate,
strictly-smaller obligations:

* **injectivity** (`thetaGeTwoPrimaryMap_injective_free`, deferred to
  `dual-5-2-2-4-1-1`): a `p`-power-torsion continuous character of the compact
  abelian profinite target that vanishes on the `p`-Sylow `Grp(p)` is `0` (on the
  prime-to-`p` part multiplication by `p` is a topological automorphism, so
  `p^n χ = 0` forces `χ = 0` there too);
* **surjectivity** (`thetaGeTwoPrimaryMap_surjective_free`, deferred to
  `dual-5-2-2-4-1-2`): every continuous character of the closed pro-`p` subgroup
  `Grp(p)` extends to a `p`-primary character of the whole target (Pontryagin:
  the dual of a closed subgroup is a quotient of the dual), whose preimage under
  the full iso lies in the source `p`-primary component.

`thetaGeTwoPrimaryMap_bijective_free` combines the two via
`Function.Bijective = Injective ∧ Surjective`. -/

/-- **A `p`-power-torsion continuous character vanishing on the profinite `p`-Sylow is
zero** on a compact Hausdorff abelian group: its kernel is closed and every prime-to-`p`
multiple hits each of its cosets (Bézout), so the Cantor lift
`exists_pSylow_sub_mem_of_forall` moves any point into the `p`-Sylow modulo the kernel.
Extracted from the injectivity core `thetaGeTwoPrimaryMap_injective_free` below. -/
private theorem eq_zero_of_pow_nsmul_eq_zero_of_vanish_pSylow {T : Type*} [AddCommGroup T]
    [TopologicalSpace T] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] {p : ℕ}
    (hp : p.Prime) (χ : T →ₜ+ QModZd) (k : ℕ) (hpt : ∀ w, (p ^ k) • χ w = 0)
    (hvanish : ∀ h ∈ abelianProfinitePSylow p T, χ h = 0) : χ = 0 := by
  -- The kernel of `χ` is closed (`QModZd` is discrete).
  set K : AddSubgroup T := χ.toAddMonoidHom.ker with hKdef
  have hK : IsClosed (K : Set T) := by
    have hpre : (K : Set T) = χ ⁻¹' {0} := by
      ext w; simp [hKdef, AddMonoidHom.mem_ker]
    rw [hpre]
    exact isClosed_singleton.preimage (map_continuous χ)
  -- Divisibility: for `n` coprime to `p`, mult-by-`n` hits every coset of `K = ker χ`,
  -- because `n` is invertible on the `pᵏ`-torsion image of `χ` (Bézout, `p` prime).
  have hdiv : ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : T, ∃ z, n • z - w ∈ K := by
    intro n hn hpn w
    have hcop : Nat.Coprime n (p ^ k) :=
      (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpn)).pow_right k
    have hIC : IsCoprime (n : ℤ) ((p : ℤ) ^ k) := by
      have h := (Nat.isCoprime_iff_coprime (m := n) (n := p ^ k)).mpr hcop
      simpa using h
    obtain ⟨a, b, hab⟩ := hIC
    refine ⟨a • w, ?_⟩
    rw [hKdef, AddMonoidHom.mem_ker]
    -- `χ (n • (a • w) - w) = 0`.
    have hpkw : ((p : ℤ) ^ k) • χ w = 0 := by
      rw [← Nat.cast_pow, natCast_zsmul]; exact hpt w
    change χ (n • (a • w) - w) = 0
    rw [map_sub, map_nsmul, map_zsmul]
    -- reduce to a `ℤ`-linear identity on `χ w`.
    rw [← natCast_zsmul, smul_smul]
    have hna : (n : ℤ) * a = 1 - b * (p : ℤ) ^ k := by linear_combination hab
    rw [hna, sub_smul, one_smul, mul_zsmul, hpkw, smul_zero, sub_zero, sub_self]
  -- Cantor lift into `T(p)`: for every `y`, some `h ∈ T(p)` has `χ h = χ y`; but
  -- `χ` vanishes on `T(p)`, so `χ y = 0`.  Hence `χ = 0`.
  ext y
  obtain ⟨h, hmem, hsub⟩ := exists_pSylow_sub_mem_of_forall hp hK hdiv y
  have hker : χ (h - y) = 0 := by
    have hh := hsub; rw [hKdef, AddMonoidHom.mem_ker] at hh; simpa using hh
  have hxy : χ h = χ y := sub_eq_zero.mp (by rw [← map_sub]; exact hker)
  have hzero : χ y = 0 := by rw [← hxy]; exact hvanish h hmem
  rw [hzero]; simp

-- Long proof (≈46 lines), the three questions.  (1) Necessary?  Yes: reduce to a trivial
-- kernel, show `χ = Φ ↑x` is `pᵏ`-torsion and vanishes on the profinite `p`-Sylow (each one
-- API call plus `Additive`/subtype bookkeeping), conclude by injectivity of the full iso.
-- (2) Extraction: done — the compact-group character argument (closed kernel, Bézout
-- divisibility, Cantor lift) is `eq_zero_of_pow_nsmul_eq_zero_of_vanish_pSylow`; no
-- construction is at fault.  (3) Strategy: direct, not circular.
/-- **Injectivity core of the `ℤ`-free `p`-part restriction bridge**
(`dual:abstract`(ii) Step 3): the `p`-primary restriction
`thetaGeTwoPrimaryMap A C … eTgt` is injective for finitely generated `ℤ`-free
discrete `A`.  A `p`-power-torsion continuous character of the compact abelian
profinite target that vanishes on the `p`-Sylow `Grp(p)` is `0`; combined with
injectivity of the full iso `thetaGeTwoCts` this forces the source element into
the zero of the `p`-primary component.  Proof deferred to `dual-5-2-2-4-1-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (ℤ-free p-part restriction bridge, injectivity core)
theorem thetaGeTwoPrimaryMap_injective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Injective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) := by
  -- `thetaGeTwoPrimaryMap` is an `AddMonoidHom`, so injectivity reduces to a trivial
  -- kernel.  Let `x` be a `p`-primary source class with `thetaGeTwoPrimaryMap x = 0`.
  rw [injective_iff_map_eq_zero]
  intro x hx
  set Φ := thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ with hΦ
  set χ := Φ (x : TateDisc (homRep A C) i) with hχ
  -- `x ∈ primaryComponent p` gives `pᵏ • ↑x = 0`, hence the character `χ = Φ(↑x)` is
  -- `pᵏ`-torsion (`Φ` is the `AddMonoidHom` `thetaGeTwoCtsHom`).
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp x.property
  have hΦeq : ∀ z, thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ z = Φ z :=
    fun z => thetaGeTwoCtsHom_apply A C fmC hCd i hi hj eTgt hTgtπ z
  have hχtors : (p ^ k) • χ = 0 := by
    have h1 : (p ^ k) • χ
        = thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ
            ((p ^ k) • (x : TateDisc (homRep A C) i)) := by
      rw [map_nsmul, hΦeq, hχ]
    rw [h1, hk, map_zero]
  -- pointwise `pᵏ`-torsion of the values of `χ`.
  have hpt : ∀ w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj),
      (p ^ k) • χ w = 0 := by
    intro w
    have h := DFunLike.congr_fun hχtors w
    simpa using h
  -- `χ` vanishes on the target profinite `p`-Sylow `T(p) = H` (from `hx`).
  have hHeq := comap_abelianProfinitePSylow_addEquiv eTgt p
  have hvanish : ∀ h ∈ abelianProfinitePSylow p
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)), χ h = 0 := by
    intro h hh
    have hmemH : h ∈ (abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap
        eTgt.toAddMonoidHom := by rw [hHeq]; exact hh
    have hzero : (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) x
        (⟨h, hmemH⟩ : ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap
          eTgt.toAddMonoidHom)) = 0 := by
      rw [hx]; rfl
    rw [thetaGeTwoPrimaryMap_apply_apply] at hzero
    rw [hχ, hΦ]
    exact hzero
  have hχ0 : χ = 0 := eq_zero_of_pow_nsmul_eq_zero_of_vanish_pSylow hp χ k hpt hvanish
  -- `Φ` is injective (`thetaGeTwoCts_bijective_free`); `χ = Φ(↑x) = 0 = Φ 0` forces `↑x = 0`.
  have hinj : Function.Injective Φ :=
    (thetaGeTwoCts_bijective_free A C hA fmC hCd i hi hj eTgt hTgtπ).1
  have hx0 : (x : TateDisc (homRep A C) i) = 0 := by
    apply hinj
    have hval : Φ (x : TateDisc (homRep A C) i) = 0 := by rw [← hχ]; exact hχ0
    rw [hval, hΦ, thetaGeTwoCts_map_zero]
  exact Subtype.ext (by simpa using hx0)

-- Long proof (≈50 lines), the three questions.  (1) Necessary?  Mostly: one Bézout split
-- along `addOrderOf x = pᵏ · m`, but the two kill relations are `ℕ`/`ℤ`-cast bookkeeping.
-- (2) Extraction: this lemma IS the extraction (it was steps (5)–(7) of
-- `thetaGeTwoPrimaryMap_surjective_free`); the private twin in `FreeBijectivityOnePrimary`
-- (`map_eq_zero_of_pow_nsmul_eq_zero_of_primaryComponent`) states a different consequence.
-- No construction is at fault.  (3) Strategy: direct.
/-- **Primary splitting of a torsion element**: in an abelian group, an element `x` of
finite additive order is the sum of a `p`-primary piece `xp` and a piece `xq` killed by some
`m > 0` prime to `p` (Bézout on `addOrderOf x = p ^ k * m`).  Extracted from the surjectivity
core `thetaGeTwoPrimaryMap_surjective_free` below. -/
private theorem exists_primary_add_coprime_nsmul_eq_zero {X : Type*} [AddCommGroup X]
    {p : ℕ} (hp : p.Prime) (x : X) (hx : IsOfFinAddOrder x) :
    ∃ (xp xq : X) (m : ℕ), xp ∈ AddCommGroup.primaryComponent X p ∧ 0 < m ∧ ¬ p ∣ m ∧
      m • xq = 0 ∧ xp + xq = x := by
  set n : ℕ := addOrderOf x with hn_def
  have hn0 : 0 < n := hx.addOrderOf_pos
  have hnx : n • x = 0 := addOrderOf_nsmul_eq_zero x
  have hn0' : n ≠ 0 := hn0.ne'
  -- (5) Split the annihilator `n = a * m` into its `p`-part `a = p ^ k` and its
  -- prime-to-`p` part `m` (`p` prime): `a * m = n`, `¬ p ∣ m`, `0 < m`, `Coprime a m`.
  have hamn0 : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hpm0 : ¬ p ∣ (n / p ^ (n.factorization p)) :=
    Nat.not_dvd_ordCompl hp hn0'
  have hmpos0 : 0 < n / p ^ (n.factorization p) := Nat.ordCompl_pos p hn0'
  have hcop0 : Nat.Coprime (p ^ (n.factorization p)) (n / p ^ (n.factorization p)) :=
    (Nat.coprime_ordCompl hp hn0').pow_left _
  set k : ℕ := n.factorization p with hk_def
  set a : ℕ := p ^ k with ha_def
  set m : ℕ := n / a with hm_def
  -- (6) Bézout: `1 = a * u + m * v` over `ℤ`.
  obtain ⟨u, v, hbez⟩ : ∃ u v : ℤ, (1 : ℤ) = (a : ℤ) * u + (m : ℤ) * v := by
    refine ⟨Int.gcdA (a : ℤ) (m : ℤ), Int.gcdB (a : ℤ) (m : ℤ), ?_⟩
    have hgab := Int.gcd_eq_gcd_ab (a : ℤ) (m : ℤ)
    have hg1 : Int.gcd (a : ℤ) (m : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop0
    rw [hg1] at hgab
    exact_mod_cast hgab
  -- (7) The `p`-primary piece `xp` and the prime-to-`p` piece `xq` of `x`.
  set xp : X := ((m : ℤ) * v) • x with hxp_def
  set xq : X := ((a : ℤ) * u) • x with hxq_def
  have hcoef : (m : ℤ) * v + (a : ℤ) * u = 1 := by linarith [hbez]
  have hsum : xp + xq = x := by
    rw [hxp_def, hxq_def, ← add_smul, hcoef, one_smul]
  have hcastam : (a : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hamn0
  -- `a • xp = 0` (so `xp` is `p`-power torsion).
  have haxp : (a : ℤ) • xp = 0 := by
    rw [hxp_def, smul_smul,
      show (a : ℤ) * ((m : ℤ) * v) = (n : ℤ) * v by rw [← mul_assoc, hcastam],
      mul_comm (n : ℤ) v, mul_smul, natCast_zsmul, hnx, smul_zero]
  -- `m • xq = 0` (so `xq` is prime-to-`p` torsion).
  have hmxq : m • xq = 0 := by
    have h0 : (m : ℤ) • xq = 0 := by
      rw [hxq_def, smul_smul,
        show (m : ℤ) * ((a : ℤ) * u) = (n : ℤ) * u by
          rw [← mul_assoc, mul_comm (m : ℤ) (a : ℤ), hcastam],
        mul_comm (n : ℤ) u, mul_smul, natCast_zsmul, hnx, smul_zero]
    rwa [natCast_zsmul] at h0
  have hxp_mem : xp ∈ AddCommGroup.primaryComponent (X) p := by
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨k, ?_⟩
    have haxp' : a • xp = 0 := by rw [← natCast_zsmul]; exact haxp
    rw [ha_def] at haxp'
    exact haxp'
  exact ⟨xp, xq, m, hxp_mem, hmpos0, hpm0, hmxq, hsum⟩

-- Long proof (≈59 lines), the three questions.  (1) Necessary?  Yes: closedness of the
-- `p`-Sylow comap (topology bookkeeping on `aSideTopology`), Pontryagin extension, pull-back
-- through the full iso, primary splitting, and the restriction-back computation.
-- (2) Extraction: done — the primary splitting is `exists_primary_add_coprime_nsmul_eq_zero`
-- and the hand-rolled `nsmul` evaluation was replaced by `ContinuousAddMonoidHom.nsmul_apply`;
-- no construction is at fault.  (3) Strategy: direct, not circular.
/-- **Surjectivity core of the `ℤ`-free `p`-part restriction bridge**
(`dual:abstract`(ii) Step 3): the `p`-primary restriction
`thetaGeTwoPrimaryMap A C … eTgt` is surjective for finitely generated `ℤ`-free
discrete `A`.  Every continuous character of the closed pro-`p` subgroup
`Grp(p)` extends to a `p`-primary character of the whole profinite target
(Pontryagin: the dual of a closed subgroup is a quotient of the dual); its
preimage under the full iso `thetaGeTwoCts` lies in the source `p`-primary
component and restricts back to the given character.  Proof deferred to
`dual-5-2-2-4-1-2`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (ℤ-free p-part restriction bridge, surjectivity core)
theorem thetaGeTwoPrimaryMap_surjective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Surjective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) := by
  classical
  intro ψ
  -- (1) The target `p`-Sylow comap subgroup `H` is closed in the profinite target `Z`
  -- (mirrors `compactSpace_tateProfinitePSylowComap`): `eTgt` is continuous into the
  -- compact Hausdorff `aSideTopology`, and `abelianProfinitePSylow` is closed there.
  have hHclosed : IsClosed
      ((abelianProfinitePSylow p ↑(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom :
        Set (Additive ↑(tateProfiniteProfiniteGrp A (2 - i) hj))) := by
    let := aSideTopology A (2 - i)
    have htop : aSideTopology A (2 - i) = aSideTopologyNonpos A (2 - i) hj := dite_eq_left hj
    have hTAG : @IsTopologicalAddGroup ↑(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) _ :=
      isTopologicalAddGroup_aSideTopology A (2 - i)
    have hT2 : @T2Space ↑(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
      rw [htop]; exact t2Space_aSide A (2 - i) hj
    have hCS : @CompactSpace ↑(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
      rw [htop]; exact compactSpace_aSide A (2 - i) hj
    have hf : Continuous (⇑eTgt) := continuous_eTgt_into_aSide A i hj eTgt hTgtπ
    exact isClosed_comap_abelianProfinitePSylow eTgt.toAddMonoidHom hf p
  -- (2) Pontryagin character extension: `ψ` extends to a continuous character `χ` of the
  -- whole profinite target (`qmodzd_extend_closed_subgroup`, `dual-5-2-2-2-lowerexact-1`).
  obtain ⟨χ, hχ⟩ := qmodzd_extend_closed_subgroup
    ((abelianProfinitePSylow p ↑(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)
    hHclosed ψ
  -- (3) The full ℤ-free adjoint iso is surjective (`thetaGeTwoCts_bijective_free`,
  -- `dual-4-3-3`): pull `χ` back to a source class `x'`.
  obtain ⟨x', hx'⟩ :=
    (thetaGeTwoCts_bijective_free A C hA fmC hCd i hi hj eTgt hTgtπ).surjective χ
  -- (4) `x'` is torsion (`Iî(G,Hom(A,C))` is torsion for `i ≥ 1`).
  have htor : IsAddTorsion ↑(tateProfinite (homRep A C) i) :=
    isTorsion_tateProfinite_general (A := homRep A C) (by omega : (1 : ℤ) ≤ i)
  obtain ⟨xp, xq, m, hxp_mem, hmpos0, hpm0, hmxq, hsum⟩ :=
    exists_primary_add_coprime_nsmul_eq_zero hp x' (htor x')
  -- (5) Split `x' = xp + xq` into its `p`-primary piece and a piece killed by `m`, `¬ p ∣ m`.
  -- (6) Assemble.  Write `Ψ` for the bundled additive adjoint map; `Ψ x' = χ`.
  set Ψ := thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ with hΨ_def
  have hΨx' : Ψ x' = χ := by rw [hΨ_def, thetaGeTwoCtsHom_apply]; exact hx'
  have hadd : Ψ xp + Ψ xq = χ := by rw [← map_add, hsum, hΨx']
  refine ⟨⟨xp, hxp_mem⟩, ?_⟩
  ext y
  rw [thetaGeTwoPrimaryMap_apply_apply]
  change thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ xp (↑y) = ψ y
  -- `Ψ xq` vanishes on `↑y ∈ H`: `↑y` is `m`-divisible (`H` is the `p`-Sylow),
  -- and `m • (Ψ xq) = 0` since `m • xq = 0`.
  have hmem : eTgt (↑y) ∈ abelianProfinitePSylow p ↑(tateProfinite A (2 - i)) := by
    have h2 := AddSubgroup.mem_comap.mp y.property
    rwa [AddEquiv.coe_toAddMonoidHom] at h2
  obtain ⟨w, hw⟩ := (mem_abelianProfinitePSylow.mp hmem) m hmpos0 hpm0
  have hy_eq : (↑y : Additive ↑(tateProfiniteProfiniteGrp A (2 - i) hj))
      = m • eTgt.symm w := by
    apply eTgt.injective
    rw [map_nsmul, eTgt.apply_symm_apply]; exact hw.symm
  have hmΨ0 : m • (Ψ xq) = 0 := by rw [← map_nsmul, hmxq, map_zero]
  have hΨxq0 : (Ψ xq) (↑y) = 0 := by
    rw [hy_eq, map_nsmul, ← ContinuousAddMonoidHom.nsmul_apply, hmΨ0]; simp
  -- Conclude: `Ψ xp (↑y) = χ (↑y) - Ψ xq (↑y) = ψ y`.
  have key : (Ψ xp) (↑y) + (Ψ xq) (↑y) = ψ y := by
    rw [← ContinuousAddMonoidHom.add_apply, hadd, hχ y]
  rw [hΨxq0, add_zero] at key
  exact key

/-- **`ℤ`-free `p`-part restriction bridge** (`dual:abstract`(ii) Step 3): for a
finitely generated `ℤ`-free discrete `A` the `p`-primary restriction
`thetaGeTwoPrimaryMap A C … eTgt` is bijective.  Combines the injectivity core
(`thetaGeTwoPrimaryMap_injective_free`) and the surjectivity core
(`thetaGeTwoPrimaryMap_surjective_free`) via `Function.Bijective = Injective ∧
Surjective`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (ℤ-free p-part restriction bridge)
theorem thetaGeTwoPrimaryMap_bijective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) :=
  ⟨thetaGeTwoPrimaryMap_injective_free A C hA fmC hCd p hp i hi hj eTgt hTgtπ,
    thetaGeTwoPrimaryMap_surjective_free A C hA fmC hCd p hp i hi hj eTgt hTgtπ⟩

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

/-! ## The three `θ`-verticals (restricted `thetaGeTwoPrimaryMap`) -/

/-- **Middle vertical `θ₃ = θ(A)(p)`** (`dual:abstract`(ii) Step 3): the restricted
`p`-primary adjoint map `Θ^i(Hom(A,C))(p) → D(A,2-i)(p)`, i.e.
`thetaGeTwoPrimaryMap` of the `A`-corner read through the target incarnation
`eTgtA`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (middle vertical θ(A)(p))
-- Transparent wrapper (`thetaGeTwoPrimaryMap` at the `A`-corner fields of `V`), tagged
-- for the functoriality squares of `PosFunctorialitySquares`.
@[implicit_reducible]
noncomputable def ladderThetaAPos :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap
          V.eTgtA.toAddMonoidHom) →ₜ+ QModZd) :=
  thetaGeTwoPrimaryMap A C fmC hCd p i hi hj V.eTgtA V.hTgtπA

/-- **Outer vertical `θ(F)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free corner): the
restricted `p`-primary adjoint map `Θ^i(Hom(F,C))(p) → D(F,2-i)(p)` of the
`F`-corner, read through `eTgtF`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (outer vertical θ(F)(p))
-- Transparent wrapper (`thetaGeTwoPrimaryMap` at the `F`-corner fields of `V`), tagged
-- for the functoriality squares of `PosFunctorialitySquares`.
@[implicit_reducible]
noncomputable def ladderThetaFPos :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) i) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite F (2 - i))).comap
          V.eTgtF.toAddMonoidHom) →ₜ+ QModZd) :=
  thetaGeTwoPrimaryMap F C fmC hCd p i hi hj V.eTgtF V.hTgtπF

/-- **Outer vertical `θ(R)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free corner): the
restricted `p`-primary adjoint map `Θ^i(Hom(R,C))(p) → D(R,2-i)(p)` of the
`R`-corner, read through `eTgtR`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (outer vertical θ(R)(p))
-- Transparent wrapper (`thetaGeTwoPrimaryMap` at the `R`-corner fields of `V`), tagged
-- for the functoriality squares of `PosFunctorialitySquares`.
@[implicit_reducible]
noncomputable def ladderThetaRPos :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep R C) i) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite R (2 - i))).comap
          V.eTgtR.toAddMonoidHom) →ₜ+ QModZd) :=
  thetaGeTwoPrimaryMap R C fmC hCd p i hi hj V.eTgtR V.hTgtπR

/-! ## The four corner-bijectivity facts (`ℤ`-free pos corner iso)

Re-exports of `thetaGeTwoCts_bijective_free` (`dual-4-3-3`) at the `ℤ`-free
corners `F`/`R`.  The `dual-5-2-2` assembly instantiates the bundle at degree `i`
(for `θ₄`, `θ₅`) and at degree `i-1` (for `θ₁`, `θ₂`), giving the four outer
corner isos of the five-lemma ladder. -/

/-- **`θ(F)` is a topological iso** (`ℤ`-free corner, `dual-4-3-3`): the full
`F`-corner adjoint map `thetaGeTwoCts F C … eTgtF` is bijective; re-export of
`thetaGeTwoCts_bijective_free`.  Consumed at `θ₄` (degree `i`) and `θ₁`
(degree `i-1`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (outer corner θ(F) bijective; cf:nakayama-tate-profinite)
theorem ladderThetaFPos_bijective :
    Function.Bijective (thetaGeTwoCts F C fmC hCd i hi hj V.eTgtF V.hTgtπF) :=
  thetaGeTwoCts_bijective_free F C V.hFd fmC hCd i hi hj V.eTgtF V.hTgtπF

/-- **`θ(R)` is a topological iso** (`ℤ`-free corner, `dual-4-3-3`): the full
`R`-corner adjoint map `thetaGeTwoCts R C … eTgtR` is bijective; re-export of
`thetaGeTwoCts_bijective_free`.  Consumed at `θ₅` (degree `i`) and `θ₂`
(degree `i-1`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (outer corner θ(R) bijective; cf:nakayama-tate-profinite)
theorem ladderThetaRPos_bijective :
    Function.Bijective (thetaGeTwoCts R C fmC hCd i hi hj V.eTgtR V.hTgtπR) :=
  thetaGeTwoCts_bijective_free R C V.hRd fmC hCd i hi hj V.eTgtR V.hTgtπR

/-- **The `F`-corner `p`-primary vertical is bijective** (`dual:abstract`(ii)
Step 3, `ℤ`-free corner): the restricted map `V.ladderThetaFPos`
(`= thetaGeTwoPrimaryMap F C … V.eTgtF V.hTgtπF`) is bijective.  This is the
`p`-part restriction bridge `thetaGeTwoPrimaryMap_bijective_free` applied at the
`ℤ`-free `F`-corner (`Module.Free ℤ F`, `V.hFd`).  Consumed by the `dual-5-2-2-4`
FiveLemmaLadder as the corner bijectivities `bij₄` (degree `i`, θ₄) and `bij₁`
(degree `i-1`, θ₁, via the raised transport of `dual-5-2-2-4-2`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (F-corner p-primary vertical bijective)
theorem ladderThetaFPos_bijective_primary (hp : p.Prime) :
    Function.Bijective (V.ladderThetaFPos) :=
  thetaGeTwoPrimaryMap_bijective_free F C V.hFd fmC hCd p hp i hi hj V.eTgtF V.hTgtπF

/-- **The `R`-corner `p`-primary vertical is bijective** (`dual:abstract`(ii)
Step 3, `ℤ`-free corner): the restricted map `V.ladderThetaRPos`
(`= thetaGeTwoPrimaryMap R C … V.eTgtR V.hTgtπR`) is bijective.  This is the
`p`-part restriction bridge `thetaGeTwoPrimaryMap_bijective_free` applied at the
`ℤ`-free `R`-corner (`Module.Free ℤ R`, `V.hRd`).  Consumed by the `dual-5-2-2-4`
FiveLemmaLadder as the corner bijectivities `bij₅` (degree `i`, θ₅) and `bij₂`
(degree `i-1`, θ₂, via the raised transport of `dual-5-2-2-4-2`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (R-corner p-primary vertical bijective)
theorem ladderThetaRPos_bijective_primary (hp : p.Prime) :
    Function.Bijective (V.ladderThetaRPos) :=
  thetaGeTwoPrimaryMap_bijective_free R C V.hRd fmC hCd p hp i hi hj V.eTgtR V.hTgtπR

end ThetaResolutionVerticalsPos

/-! ## Upper same-degree maps (`p`-primary components of the level-compact Tate LES)

The functoriality (same-degree) upper maps of the `p`-part level-compact Tate LES
of the dual sequence, exposed generically over any `LevelCompactSES`, as the
`primaryComponentMap` restrictions of the LES functoriality maps `S.mapι`/`S.mapj`
(`cf:tate-les-lc`(iii)).  The `dual-5-2-2` assembly instantiates the bundle
`S := hSES` at `groupCohomology.dualSC SA C` as in the `i ≤ 0` branch.  In the pos regime the
source degrees `i-1, i ≥ 1` are discrete torsion, so the `p`-part is
`AddCommGroup.primaryComponent` and the restriction is `primaryComponentMap`. -/

section Upper

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃) (p : ℕ)

/-- **Ladder upper map `f₁`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^{i-1}(B₂)(p) → Θ^{i-1}(B₃)(p)`, the `p`-primary restriction of `S.mapj (i-1)`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₁ = (mapj (i-1))(p))
-- Transparent wrapper (`primaryComponentMap` of a known LES map), tagged so consumers see
-- through it at `.implicit` (as `ladderMapF2Pos`).
@[implicit_reducible]
noncomputable def ladderMapF1Pos (i : ℤ) :
    AddCommGroup.primaryComponent (↥(tateProfinite B₂ (i - 1))) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₃ (i - 1))) p :=
  primaryComponentMap (S.mapj (i - 1)).hom.toAddMonoidHom p

/-- **Ladder upper map `f₂`** (`dual:abstract`(ii) Step 3): the connecting map
`Θ^{i-1}(B₃)(p) → Θ^i(B₁)(p)` of the `p`-part level-compact Tate LES, the
`p`-primary restriction of the positive-degree connecting map
`tateδUnbounded … (i-1)` recast along `(i-1)+1 = i`.  Unlike the `i ≤ 0` branch
(`ladderMapF2`, which uses `LevelCompactSES.delta` restricted to `n ≤ -1`), the
pos connecting map lives at source degree `i-1 ≥ 1`, so it is drawn from the
general unbounded connecting family `tateδUnbounded`; `LevelCompactSES` does not
store the short-exactness datum `hSE`, so it is threaded here as a parameter. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper connecting map f₂ = δ^{i-1}(p) recast to degree i)
-- Transparent wrapper (`primaryComponentMap` of the recast connecting composite), tagged so the
-- `θ₃ ∘ f₂` evaluation in `GeneralBijectivityPosPrimaryDeltaF2` unfolds it at `.implicit`.
@[implicit_reducible]
noncomputable def ladderMapF2Pos
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact) (i : ℤ) :
    AddCommGroup.primaryComponent (↥(tateProfinite B₃ (i - 1))) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₁ i)) p :=
  primaryComponentMap
    ((tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
        S.hi S.hj S.hUN hSE (i - 1) ≫
      eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom) p

/-- **Ladder upper map `f₃`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^i(B₁)(p) → Θ^i(B₂)(p)`, the `p`-primary restriction of `S.mapι i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₃ = (mapι i)(p))
-- Transparent wrapper (`primaryComponentMap` of a known LES map), tagged so consumers see
-- through it at `.implicit` (as `ladderMapF2Pos`).
@[implicit_reducible]
noncomputable def ladderMapF3Pos (i : ℤ) :
    AddCommGroup.primaryComponent (↥(tateProfinite B₁ i)) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₂ i)) p :=
  primaryComponentMap (S.mapι i).hom.toAddMonoidHom p

/-- **Ladder upper map `f₄`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^i(B₂)(p) → Θ^i(B₃)(p)`, the `p`-primary restriction of `S.mapj i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₄ = (mapj i)(p))
-- Transparent wrapper (`primaryComponentMap` of a known LES map), tagged so consumers see
-- through it at `.implicit` (as `ladderMapF2Pos`).
@[implicit_reducible]
noncomputable def ladderMapF4Pos (i : ℤ) :
    AddCommGroup.primaryComponent (↥(tateProfinite B₂ i)) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₃ i)) p :=
  primaryComponentMap (S.mapj i).hom.toAddMonoidHom p

end Upper

/-! ## Lower same-degree maps (`ℚ/ℤ`-dual of the A-side profinite Tate LES, `2-i ≤ 0`)

The two functoriality (same-degree) lower maps of the pos, `p`-primary five-lemma
diagram: `ladderMapGrhoPos` (the `ρ`-rung) and `ladderMapGpiPos` (the `π`-rung).
Unlike the `i ≤ 0` branch (`ladderMapGrho`/`ladderMapGpi`,
`CFT/Duality/GeneralBijectivityLadder.lean`), the target degrees `2-i ≤ 0` here are
**profinite** (compact), so the `A`-side `p`-part is the `p`-Sylow closed subgroup
`abelianProfinitePSylow p …` of the profinite incarnation (NOT the discrete
`primaryComponent`), and the `ℚ/ℤ`-dual is taken over the exact comap codomains of
the `θ`-verticals `(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom`.

Both are the topological `ℚ/ℤ`-dual `ContinuousAddMonoidHom.compLeft QModZd φ` of a
**continuous** underlying map `φ` between the two compact comap subgroups (as in
`thetaLeZeroPrimaryMap`, `CFT/Duality/PrimaryComponentPackaging.lean`), where `φ`
is the restriction of the `ProfiniteGrp`-level functoriality morphism
`tateProfiniteProfiniteGrpMap` — continuous by construction (a `ProfiniteGrp`
morphism) — to the `p`-Sylow comap subgroups (well-defined by
`map_mem_pSylow`/the carrier compatibility `eTgt_tateProfiniteProfiniteGrpMap`).

The connecting rung `ladderMapG2Pos` (`D(R,3-i)(p) → D(A,2-i)(p)`, with the
swapped-pairing graded sign) is a genuinely different construction — it needs a
*second* incarnation for the `R`-corner at the raised degree `3-i` and the
nonpositive-degree connecting map `δ : Ĥ²⁻ⁱ(G,A) → Ĥ³⁻ⁱ(G,R)` (`2-i ≤ 0`, a
different regime from `tateProfiniteδPosDisc`), plus the sign bookkeeping
(`profiniteCupSwapped_graded_comm`).  It is filed as the child task
`dual-5-2-2-1-1-2`. -/

/-- The forgetful functor `ProfiniteGrp ⥤ Type` preserves limits of small diagrams (it factors
through `Profinite`).  Shared by the two layerwise carrier comparisons below. -/
private theorem preservesLimit_forget_profiniteGrp {J : Type} [SmallCategory J]
    (K : J ⥤ ProfiniteGrp.{0}) : PreservesLimit K (forget ProfiniteGrp) := by
  have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
    inferInstance
  have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
    HasForget₂.forget_comp
  rwa [e] at h1

section Lower

variable {M N : Rep ℤ G} [Module.Finite ℤ M] [Module.Finite ℤ N]

/-- **`ProfiniteGrp`-level functoriality morphism on the profinite Tate group**
(`profinite-cohom:tate-les`, `i ≤ 0`).  The morphism of profinite groups
`Ĥⁿ(G,M) ⟶ Ĥⁿ(G,N)` induced by a coefficient map `f : M ⟶ N`, as the cofiltered
`limMap` of the finite-layer coefficient natural transformation
`tateProfiniteFiniteLayerNatTrans` (`CFT/ProfiniteCohomology/TateLES.lean`).  Being
a `ProfiniteGrp` morphism it is automatically continuous — this is exactly the
witness of `continuous_tateProfiniteMap` — which is what makes the restricted lower
map `φ` continuous below without any topological data on the bare incarnation
`≃+` `eTgt`. -/
-- blueprint.tex profinite-cohom:tate-les (induced ProfiniteGrp morphism, n ≤ 0)
@[implicit_reducible]
noncomputable def tateProfiniteProfiniteGrpMap (f : M ⟶ N) (n : ℤ) (hn : n ≤ 0) :
    tateProfiniteProfiniteGrp M n hn ⟶ tateProfiniteProfiniteGrp N n hn :=
  limMap (Functor.whiskerRight (tateProfiniteFiniteLayerNatTrans M N f n hn)
    (forget₂ FiniteGrp ProfiniteGrp))

-- Long proof (≈58 lines), the three questions.  (1) Necessary?  Yes: the carrier comparison
-- is layerwise (`Concrete.limit_ext`) and each layer chains three identities (`limMap_π`, the
-- two cone-leg laws `hTgtπM`/`hTgtπN`, `tateProfiniteMap_comp_π`), plus `Additive` ↔
-- `Multiplicative` bookkeeping.  (2) Extraction: the forget-preserves-limits block shared with
-- the connecting analog is `preservesLimit_forget_profiniteGrp`; the defining maps
-- (`tateProfiniteProfiniteGrpMap`, `tateProfiniteFiniteLayerMap`) are now `implicit_reducible`.
-- (3) Strategy: direct.
omit [TotallyDisconnectedSpace G] in
/-- **Carrier compatibility of the `ProfiniteGrp` functoriality morphism with
`tateProfiniteMap`** (`profinite-cohom:tate-les`, `n ≤ 0`).  Read through the two
projection-compatible incarnations `eTgtM`/`eTgtN` (the `hTgtπ` cone-leg laws), the
underlying additive map of `tateProfiniteProfiniteGrpMap f n hn` corresponds to the
`ModuleCat`-level coefficient map `tateProfiniteMap M N f n`.  This is the analog of
`tateProfiniteProfiniteGrpMapLC_carrier` for the non-`LC` `ProfiniteGrp`
incarnation, proved layerwise via the projection compatibilities `hTgtπM`/`hTgtπN`,
`limMap_π`, and `tateProfiniteMap_comp_π`.  It witnesses that `φ` restricts to the
`p`-Sylow comap subgroups. -/
-- blueprint.tex profinite-cohom:tate-les (ProfiniteGrp morphism carrier = tateProfiniteMap, n ≤ 0)
theorem eTgt_tateProfiniteProfiniteGrpMap (f : M ⟶ N) (n : ℤ) (hn : n ≤ 0)
    (eTgtM : Additive ↥(tateProfiniteProfiniteGrp M n hn) ≃+ ↥(tateProfinite M n))
    (hTgtπM : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp M n hn)),
        (tateProfiniteπ M n hn U) (eTgtM (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram M n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtN : Additive ↥(tateProfiniteProfiniteGrp N n hn) ≃+ ↥(tateProfinite N n))
    (hTgtπN : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp N n hn)),
        (tateProfiniteπ N n hn U) (eTgtN (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (a : Additive ↥(tateProfiniteProfiniteGrp M n hn)) :
    eTgtN (Additive.ofMul ((tateProfiniteProfiniteGrpMap f n hn) (Additive.toMul a)))
      = tateProfiniteMap M N f n (eTgtM a) := by
  -- Reduce to equality in `Additive ↥(profinite N)` via the injective equiv `eTgtN`.
  apply eTgtN.symm.injective
  rw [AddEquiv.symm_apply_apply]
  -- `Additive.toMul` is injective; compare in the multiplicative `ProfiniteGrp` limit.
  apply Additive.toMul.injective
  change (tateProfiniteProfiniteGrpMap f n hn) (Additive.toMul a)
      = Additive.toMul (eTgtN.symm (tateProfiniteMap M N f n (eTgtM a)))
  have := preservesLimit_forget_profiniteGrp
    (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp)
  -- Compare the two elements of the profinite limit layerwise.
  apply Concrete.limit_ext (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp)
  intro U
  set φU := (_root_.tateCohomologyFunctor n).map (fixedRepMap M N f (U : Subgroup G)) with hφU
  -- LHS layer: `tateProfiniteProfiniteGrpMap = limMap (whiskerRight …)`; use `limMap_π`.
  have hlimMap := limMap_π (Functor.whiskerRight
    (tateProfiniteFiniteLayerNatTrans M N f n hn) (forget₂ FiniteGrp ProfiniteGrp)) U
  have hLHS : limit.π (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
        ((tateProfiniteProfiniteGrpMap f n hn) (Additive.toMul a))
      = (Functor.whiskerRight (tateProfiniteFiniteLayerNatTrans M N f n hn)
          (forget₂ FiniteGrp ProfiniteGrp)).app U
          (limit.π (tateProfiniteFiniteDiagram M n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
            (Additive.toMul a)) := by
    have h := congrArg (fun m => m (Additive.toMul a)) hlimMap
    simp only [ProfiniteGrp.comp_apply] at h
    exact h
  rw [hLHS]
  -- The `M`-layer limit projection equals the transported layer projection `tateProfiniteπ`.
  have hMπ : limit.π (tateProfiniteFiniteDiagram M n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
        (Additive.toMul a)
      = tateProfiniteπ M n hn U (eTgtM a) := by
    have h := hTgtπM U (Additive.toMul a)
    rw [ofMul_toMul] at h
    exact h.symm
  -- The `N`-layer limit projection of the `eTgtN.symm`-transported target equals `tateProfiniteπ`.
  have hNπ : limit.π (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
        (Additive.toMul (eTgtN.symm (tateProfiniteMap M N f n (eTgtM a))))
      = tateProfiniteπ N n hn U (tateProfiniteMap M N f n (eTgtM a)) := by
    have h := hTgtπN U (Additive.toMul (eTgtN.symm (tateProfiniteMap M N f n (eTgtM a))))
    rw [ofMul_toMul, AddEquiv.apply_symm_apply] at h
    exact h.symm
  -- Per-layer coefficient compatibility of `tateProfiniteMap` (`tateProfiniteMap_comp_π`).
  have hcomp : tateProfiniteπ N n hn U (tateProfiniteMap M N f n (eTgtM a))
      = φU.hom (tateProfiniteπ M n hn U (eTgtM a)) := by
    have := congrArg (fun m => m (eTgtM a)) (tateProfiniteMap_comp_π M N f n hn U)
    simpa only [ModuleCat.comp_apply] using this
  -- The whiskered `FiniteGrp` layer map is `AddMonoidHom.toMultiplicative` of `φU.hom`;
  -- unfold its action on the limit projection (`Multiplicative` ↔ `Additive` bookkeeping),
  -- then assemble the three layer identities without rewriting the fragile limit goal.
  change Multiplicative.ofAdd (φU.hom (Multiplicative.toAdd
      (limit.π (tateProfiniteFiniteDiagram M n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
        (Additive.toMul a))))
    = limit.π (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U
        (Additive.toMul (eTgtN.symm (tateProfiniteMap M N f n (eTgtM a))))
  exact (congrArg (fun t => Multiplicative.ofAdd (φU.hom t)) hMπ).trans
    ((congrArg Multiplicative.ofAdd hcomp.symm).trans hNπ.symm)

/-- **The restricted continuous functoriality map `φ` on the `p`-Sylow comap
subgroups** (`dual:abstract`(ii) Step 3).  The restriction of the `ProfiniteGrp`
functoriality morphism `tateProfiniteProfiniteGrpMap f n hn` to the `p`-Sylow comap
subgroups `(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom`, well-defined by
the carrier compatibility (`eTgt_tateProfiniteProfiniteGrpMap`) together with
`map_mem_pSylow`, and continuous because `tateProfiniteProfiniteGrpMap` is a
`ProfiniteGrp` morphism.  Its topological `ℚ/ℤ`-dual is the lower ladder map. -/
-- blueprint.tex dual:abstract (ii) Step 3 (restricted continuous A-side functoriality on p-Sylow)
-- Transparent wrapper (`codRestrict` of the `ProfiniteGrp` map on the `p`-Sylow comap, bundled with
-- its continuity; cf. the tagged `pSylowMap`), tagged for the `ext x; rfl` ladder legs of
-- `PSylowANegExactRow`.
@[implicit_reducible]
noncomputable def pSylowComapCtsMap (f : M ⟶ N) (p : ℕ) (n : ℤ) (hn : n ≤ 0)
    (eTgtM : Additive ↥(tateProfiniteProfiniteGrp M n hn) ≃+ ↥(tateProfinite M n))
    (hTgtπM : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp M n hn)),
        (tateProfiniteπ M n hn U) (eTgtM (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram M n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtN : Additive ↥(tateProfiniteProfiniteGrp N n hn) ≃+ ↥(tateProfinite N n))
    (hTgtπN : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp N n hn)),
        (tateProfiniteπ N n hn U) (eTgtN (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram N n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite M n)).comap eTgtM.toAddMonoidHom)
      →ₜ+ ↥((abelianProfinitePSylow p ↥(tateProfinite N n)).comap eTgtN.toAddMonoidHom) :=
  ⟨((MonoidHom.toAdditive (tateProfiniteProfiniteGrpMap f n hn).hom.toMonoidHom).comp
      ((abelianProfinitePSylow p ↥(tateProfinite M n)).comap
        eTgtM.toAddMonoidHom).subtype).codRestrict
      ((abelianProfinitePSylow p ↥(tateProfinite N n)).comap eTgtN.toAddMonoidHom)
      (fun x => by
        rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
        change eTgtN (Additive.ofMul
            ((tateProfiniteProfiniteGrpMap f n hn) (Additive.toMul (x : _)))) ∈ _
        rw [eTgt_tateProfiniteProfiniteGrpMap f n hn eTgtM hTgtπM eTgtN hTgtπN (x : _)]
        exact map_mem_pSylow (tateProfiniteMap M N f n) p (AddSubgroup.mem_comap.mp x.property)),
    by
      apply Continuous.subtype_mk
      exact ((tateProfiniteProfiniteGrpMap f n hn).hom.continuous_toFun).comp
        continuous_subtypeVal⟩

end Lower

/-! ## The lower connecting rung infrastructure (`ℚ/ℤ`-dual of the A-side connecting
map `δ : Ĥ²⁻ⁱ(G,A) → Ĥ³⁻ⁱ(G,R)` at nonpositive degrees, restricted to `p`-Sylow)

The connecting rung `ladderMapG2Pos` (`D(R,3-i)(p) → D(A,2-i)(p)`) is a genuinely
different construction from the two functoriality rungs: its A-side connecting map
`δ` lives at **nonpositive** source degree `2-i ≤ -1` (`i ≥ 3`), a different regime
from `tateProfiniteδPosDisc` (which needs `1 ≤ n`), and its `R`-corner lives at the
*raised* degree `3-i`.  We mirror the functoriality pattern:

* `tateProfiniteConnectingProfiniteGrpMap` — the connecting analog of
  `tateProfiniteProfiniteGrpMap`: a genuine `ProfiniteGrp` morphism
  `Ĥ²⁻ⁱ(G,A) ⟶ Ĥ³⁻ⁱ(G,R)` (hence continuous by construction), the witness of
  `continuous_tateProfiniteδNeg`, recast along `(2-i)+1 = 3-i` by `eqToHom`;
* `eTgt_tateProfiniteConnectingProfiniteGrpMap` — its carrier-compatibility with
  the `ModuleCat`-level connecting map `tateProfiniteδNeg` through the two
  projection-compatible incarnations (analog of
  `eTgt_tateProfiniteProfiniteGrpMap`; proof deferred to `dual-5-2-2-1-1-2-1`);
* `pSylowComapConnectingCtsMap` — the continuous restriction of the connecting
  `ProfiniteGrp` morphism to the `p`-Sylow comap subgroups (analog of
  `pSylowComapCtsMap`).

The rung requires the trivializing `U₀`/`IsFixedBy` data of the profinite
negative-degree connecting family; these are not stored in the bundle, so they are
threaded as explicit parameters, exactly as the `dual-5-2-2` assembly threads the
two-degree incarnations `Vim1`/`Vi`. -/

section LowerConnecting

/-- **`ProfiniteGrp`-level connecting morphism on the profinite Tate group**
(`profinite-cohom:tate-les`, `n ≤ -1`).  The morphism of profinite groups
`Ĥⁿ(G,S.X₃) ⟶ Ĥᵐ(G,S.X₁)` (`m = n+1`) induced by the connecting map `δ` of the
short exact sequence `S = (0 → S.X₁ → S.X₂ → S.X₃ → 0)`, drawn from the
continuity witness `continuous_tateProfiniteδNeg` (a genuine `ProfiniteGrp`
morphism, hence automatically continuous) and recast along `n+1 = m` by `eqToHom`.
This is the connecting analog of `tateProfiniteProfiniteGrpMap`, and it is what
makes the restricted lower connecting map continuous below. -/
-- blueprint.tex profinite-cohom:tate-les (induced ProfiniteGrp connecting morphism, n ≤ -1)
noncomputable def tateProfiniteConnectingProfiniteGrpMap (S : ShortComplex (Rep ℤ G))
    (hSE : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n m : ℤ) (hn : n ≤ -1) (hm : n + 1 = m) :
    tateProfiniteProfiniteGrp S.X₃ n (by omega) ⟶ tateProfiniteProfiniteGrp S.X₁ m (by omega) :=
  Classical.choose (continuous_tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn) ≫
    eqToHom (by subst hm; rfl)

omit [TotallyDisconnectedSpace G] in
/-- **Characterisation of `tateProfiniteConnectingProfiniteGrpMap`** (`m = n + 1`): at every
trivializing layer `V ≤ U₀` it is compatible with the finite-layer connecting map
`tateProfiniteConnectingFiniteLayerMap` through the two `ProfiniteGrp` limit projections.  This
is the specification of the `Classical.choose` witness of `continuous_tateProfiniteδNeg`;
consumers use it instead of unfolding the definition. -/
-- blueprint.tex profinite-cohom:tate-les (ProfiniteGrp connecting morphism, layer compatibility)
theorem tateProfiniteConnectingProfiniteGrpMap_comp_π (S : ShortComplex (Rep ℤ G))
    (hSE : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℤ) (hn : n ≤ -1)
    (V : {V : OpenNormalSubgroup G // V ≤ U₀}) :
    tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl ≫ limit.π
        (tateProfiniteFiniteDiagram S.X₁ (n + 1) (by omega)
          ⋙ forget₂ FiniteGrp ProfiniteGrp) V.val
      = limit.π
          (tateProfiniteFiniteDiagram S.X₃ n (by omega)
            ⋙ forget₂ FiniteGrp ProfiniteGrp) V.val
        ≫ (forget₂ FiniteGrp ProfiniteGrp).map
            (tateProfiniteConnectingFiniteLayerMap S hSE U₀ h₁ h₂ h₃ n hn V) := by
  rw [tateProfiniteConnectingProfiniteGrpMap, eqToHom_refl, Category.comp_id]
  exact (continuous_tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).choose_spec V

-- Long proof (≈81 lines), the three questions.  (1) Necessary?  Yes: as for
-- `eTgt_tateProfiniteProfiniteGrpMap`, plus the cofinality step (equality is known only at the
-- trivializing subfamily `{V ≤ U₀}`, transported to every layer by `limit.w`).  (2) Extraction:
-- `preservesLimit_forget_profiniteGrp` is shared, and the layer law of the chosen morphism is
-- extracted as `tateProfiniteConnectingProfiniteGrpMap_comp_π`; the rest of the per-layer chain
-- differs from the non-connecting one (`tateProfiniteδNeg_comp_π`), so no further common lemma.
-- (3) Strategy: direct.
omit [TotallyDisconnectedSpace G] in
/-- **Carrier compatibility of the `ProfiniteGrp` connecting morphism with
`tateProfiniteδNeg`** (`profinite-cohom:tate-les`, `n ≤ -1`).  Read through the two
projection-compatible incarnations `eTgt₃`/`eTgt₁` (the `hTgtπ` cone-leg laws), the
underlying additive map of `tateProfiniteConnectingProfiniteGrpMap` corresponds to
the `ModuleCat`-level connecting map `tateProfiniteδNeg` (recast along `n+1 = m`).
Analog of `eTgt_tateProfiniteProfiniteGrpMap` for the connecting morphism, proved
layerwise via the projection compatibilities `hTgtπ₃`/`hTgtπ₁`, `limMap_π`, and
`tateProfiniteδNeg_comp_π`.  It witnesses that the connecting `φ` restricts to the
`p`-Sylow comap subgroups. -/
-- blueprint.tex profinite-cohom:tate-les (ProfiniteGrp connecting morphism carrier = δNeg, n ≤ -1)
theorem eTgt_tateProfiniteConnectingProfiniteGrpMap (S : ShortComplex (Rep ℤ G))
    (hSE : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n m : ℤ) (hn : n ≤ -1) (hm : n + 1 = m)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega)) ≃+ ↥(tateProfinite S.X₃ n))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega))),
        (tateProfiniteπ S.X₃ n (by omega) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₁ : Additive ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega)) ≃+ ↥(tateProfinite S.X₁ m))
    (hTgtπ₁ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega))),
        (tateProfiniteπ S.X₁ m (by omega) U) (eTgt₁ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₁ m (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (a : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega))) :
    eTgt₁ (Additive.ofMul
        ((tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n m hn hm) (Additive.toMul a)))
      = (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn ≫ eqToHom (by subst hm; rfl)).hom (eTgt₃ a) := by
  -- Collapse the degree-recast `eqToHom` to the identity (`m = n + 1`).
  subst hm
  simp only [eqToHom_refl, Category.comp_id]
  -- Reduce to an equality in the profinite `ProfiniteGrp` limit via the injective equiv
  -- `eTgt₁` and `Additive.toMul`, exactly as in `eTgt_tateProfiniteProfiniteGrpMap`.
  apply eTgt₁.symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  set φ := tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl
    with hφdef
  change φ (Additive.toMul a)
      = Additive.toMul (eTgt₁.symm
          ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a)))
  set D₃ := tateProfiniteFiniteDiagram S.X₃ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp
    with hD₃
  set D₁ := tateProfiniteFiniteDiagram S.X₁ (n + 1) (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp
    with hD₁
  have := preservesLimit_forget_profiniteGrp D₁
  -- **Key.** Equality holds after every projection at the trivializing subfamily `{V ≤ U₀}`:
  -- both sides project to the same finite-layer Tate boundary of the common projection of `a`.
  have hkey : ∀ V : {V : OpenNormalSubgroup G // V ≤ U₀},
      limit.π D₁ V.val (φ (Additive.toMul a))
        = limit.π D₁ V.val (Additive.toMul (eTgt₁.symm
            ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a)))) := by
    intro V
    set δU := TateCohomology.δ (layerShortExact S hSE U₀ h₁ h₂ h₃ V.val V.property) n with hδU
    -- LHS layer: the characterisation `tateProfiniteConnectingProfiniteGrpMap_comp_π`.
    have hLHS := congrArg (fun t => t (Additive.toMul a))
      (tateProfiniteConnectingProfiniteGrpMap_comp_π S hSE U₀ h₁ h₂ h₃ n hn V)
    simp only [ProfiniteGrp.comp_apply] at hLHS
    -- Source-layer limit projection equals the transported layer projection `tateProfiniteπ`.
    have hMπ : limit.π D₃ V.val (Additive.toMul a)
        = tateProfiniteπ S.X₃ n (by omega) V.val (eTgt₃ a) := by
      have h := hTgtπ₃ V.val (Additive.toMul a)
      rw [ofMul_toMul] at h
      exact h.symm
    -- Target-layer limit projection of the `eTgt₁.symm`-transported target.
    have hNπ : limit.π D₁ V.val (Additive.toMul (eTgt₁.symm
            ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a))))
        = tateProfiniteπ S.X₁ (n + 1) (by omega) V.val
            ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a)) := by
      have h := hTgtπ₁ V.val (Additive.toMul (eTgt₁.symm
        ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a))))
      rw [ofMul_toMul, AddEquiv.apply_symm_apply] at h
      exact h.symm
    -- Per-layer connecting compatibility of `tateProfiniteδNeg` (`tateProfiniteδNeg_comp_π`).
    have hcomp : tateProfiniteπ S.X₁ (n + 1) (by omega) V.val
          ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a))
        = δU.hom (tateProfiniteπ S.X₃ n (by omega) V.val (eTgt₃ a)) := by
      have h := congrArg (fun m => ModuleCat.Hom.hom m (eTgt₃ a))
        (tateProfiniteδNeg_comp_π S hSE U₀ h₁ h₂ h₃ n hn V)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h
    -- Assemble: the finite-layer connecting map through `forget₂` is defeq to
    -- `Multiplicative.ofAdd ∘ δU.hom ∘ Multiplicative.toAdd`, so the three layer identities
    -- chain (via defeq of the `Multiplicative`/`Additive` bookkeeping) to close the goal
    -- without rewriting the fragile limit projections.
    exact hLHS.trans
      ((congrArg (fun t => Multiplicative.ofAdd (δU.hom t)) hMπ).trans
        ((congrArg Multiplicative.ofAdd hcomp.symm).trans hNπ.symm))
  -- The subfamily `{V ≤ U₀}` is cofinal, so layerwise equality there determines equality of
  -- the two profinite elements: reduce every layer `U` to `V := U ⊓ U₀ ≤ U₀` via the cone
  -- transition `limit.w`, then apply `hkey`.
  apply Concrete.limit_ext D₁
  intro U
  have hle : (U ⊓ U₀ : OpenNormalSubgroup G) ≤ U := inf_le_left
  have hw := limit.w D₁ (homOfLE hle)
  have e1 := congrArg (fun t => t (φ (Additive.toMul a))) hw
  have e2 := congrArg (fun t => t (Additive.toMul (eTgt₁.symm
      ((tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a))))) hw
  simp only [ProfiniteGrp.comp_apply] at e1 e2
  exact e1.symm.trans
    ((congrArg (fun z => (D₁.map (homOfLE hle)) z) (hkey ⟨U ⊓ U₀, inf_le_right⟩)).trans e2)

/-- **The restricted continuous connecting map `φ` on the `p`-Sylow comap
subgroups** (`dual:abstract`(ii) Step 3).  The restriction of the `ProfiniteGrp`
connecting morphism `tateProfiniteConnectingProfiniteGrpMap` to the `p`-Sylow comap
subgroups, well-defined by the carrier compatibility
(`eTgt_tateProfiniteConnectingProfiniteGrpMap`) together with `map_mem_pSylow`, and
continuous because the `ProfiniteGrp` morphism is.  Its topological `ℚ/ℤ`-dual is
the lower connecting rung `ladderMapG2Pos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (restricted continuous A-side connecting map on p-Sylow)
-- Transparent wrapper (`codRestrict` of the connecting `ProfiniteGrp` map on the `p`-Sylow comap,
-- bundled with its continuity; cf. `pSylowComapCtsMap`), tagged for `PSylowANegExactRow`.
@[implicit_reducible]
noncomputable def pSylowComapConnectingCtsMap (S : ShortComplex (Rep ℤ G))
    (hSE : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (n m : ℤ) (hn : n ≤ -1) (hm : n + 1 = m)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega)) ≃+ ↥(tateProfinite S.X₃ n))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega))),
        (tateProfiniteπ S.X₃ n (by omega) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₁ : Additive ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega)) ≃+ ↥(tateProfinite S.X₁ m))
    (hTgtπ₁ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega))),
        (tateProfiniteπ S.X₁ m (by omega) U) (eTgt₁ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₁ m (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ n)).comap eTgt₃.toAddMonoidHom)
      →ₜ+ ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₁ m)).comap eTgt₁.toAddMonoidHom) :=
  ⟨((MonoidHom.toAdditive
        (tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n m hn hm).hom.toMonoidHom).comp
      ((abelianProfinitePSylow p ↥(tateProfinite S.X₃ n)).comap
        eTgt₃.toAddMonoidHom).subtype).codRestrict
      ((abelianProfinitePSylow p ↥(tateProfinite S.X₁ m)).comap eTgt₁.toAddMonoidHom)
      (fun x => by
        rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
        change eTgt₁ (Additive.ofMul
            ((tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n m hn hm)
              (Additive.toMul (x : _)))) ∈ _
        rw [eTgt_tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n m hn hm
          eTgt₃ hTgtπ₃ eTgt₁ hTgtπ₁ (x : _)]
        exact map_mem_pSylow (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn ≫ eqToHom (by subst hm; rfl))
          p (AddSubgroup.mem_comap.mp x.property)),
    by
      apply Continuous.subtype_mk
      set φ := tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n m hn hm
      exact φ.hom.continuous_toFun.comp continuous_subtypeVal⟩

end LowerConnecting

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

/-- **Ladder lower functoriality map along `ρ`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(F,2-i)(p) → D(R,2-i)(p)` of the A-side row map
`ρ_* = tateProfiniteMap R F ρ (2-i)`, restricted to the `p`-Sylow comap subgroups.
Built as `compLeft QModZd φ` of the continuous restriction `φ = pSylowComapCtsMap`
of the `ProfiniteGrp` functoriality morphism (analog of `ladderMapGrho`, `i ≤ 0`,
but over the profinite `2-i ≤ 0` `p`-Sylow comaps rather than discrete
`primaryComponent`).  The assembly consumes this at `Vi` (`g₄`, degree `2-i`) and
at `Vim1` (`g₁`, degree `3-i`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower map g₄/g₁ = dual of ρ_* on p-Sylow)
-- Transparent wrapper (`compLeft QModZd` of `pSylowComapCtsMap V.ρ`), tagged for the functoriality
-- squares of `PosFunctorialitySquares`.
@[implicit_reducible]
noncomputable def ladderMapGrhoPos :
    (↥((abelianProfinitePSylow p ↥(tateProfinite F (2 - i))).comap V.eTgtF.toAddMonoidHom)
        →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite R (2 - i))).comap V.eTgtR.toAddMonoidHom)
        →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF)).toAddMonoidHom

/-- **Ladder lower functoriality map along `π`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(A,2-i)(p) → D(F,2-i)(p)` of the A-side row map
`π_* = tateProfiniteMap F A π (2-i)`, restricted to the `p`-Sylow comap subgroups
(analog of `ladderMapGpi`, `i ≤ 0`).  The assembly consumes this at `Vi` (`g₃`,
degree `2-i`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower map g₃ = dual of π_* on p-Sylow)
-- Transparent wrapper (`compLeft QModZd` of `pSylowComapCtsMap V.π`), tagged for the functoriality
-- squares of `PosFunctorialitySquares`.
@[implicit_reducible]
noncomputable def ladderMapGpiPos :
    (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap V.eTgtA.toAddMonoidHom)
        →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite F (2 - i))).comap V.eTgtF.toAddMonoidHom)
        →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA)).toAddMonoidHom

/-- **Ladder lower connecting rung `g₂`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(R,3-i)(p) → D(A,2-i)(p)` of the A-side connecting map
`δ : Ĥ²⁻ⁱ(G,A) → Ĥ³⁻ⁱ(G,R)` of the presentation `0 → R → F → A → 0` at the
target degrees (`S.X₁ = R`, `S.X₃ = A`), restricted to the `p`-Sylow comap
subgroups.  Built as `compLeft QModZd φ` of the continuous restriction
`φ = pSylowComapConnectingCtsMap` of the `ProfiniteGrp` connecting morphism, scaled
by the connecting-rung sign.

Unlike the two functoriality rungs, the `R`-corner lives at the **raised** degree
`3-i`, which requires the profinite regime `3-i ≤ 0`, i.e. `i ≥ 3`; the second
projection-compatible incarnation `eTgtR3`/`hTgtπR3` for `R` at degree `3-i` is
taken as an explicit parameter (the `A`-corner datum at `2-i` comes from the
bundle, `V.eTgtA`).  The A-side `δ` is at the nonpositive source degree `2-i ≤ -1`,
so it is drawn from `tateProfiniteδNeg`/`continuous_tateProfiniteδNeg` (a different
regime from `tateProfiniteδPosDisc`), whose trivializing `U₀`/`IsFixedBy` data is
threaded as explicit parameters, recast along `(2-i)+1 = 3-i`.

Analog of `ladderMapG2` (`CFT/Duality/GeneralBijectivityLadder.lean`, the `i ≤ 0`
branch).  The absorbed sign is the connecting-rung blueprint δ-move sign
`(-1)^{|i-1|+1}` (exactly as in `ladderMapG2` at `m = i-1`; blueprint
`cup:delta-both-tate` second-factor move `(δα̂)∪α = (-1)^{p+1}α̂∪(δα)` at
`p = i-1`).  It carries **no** additional swapped-pairing graded sign: the
swapped-pairing sign `(-1)^{|i(2-i)|}` (`cor:profinite-cup-pairing-swapped`) is
already baked into each swapped-cup θ-vertical `thetaGeTwoCts`, so adding it here
would over-count.  This value is *pinned* by the δ-square-commuting proof
`ladderSquare2Pos` (`dual-5-2-2-3-3`): it is exactly the sign for which the square
`g₂(θ₂ u) = θ₃(f₂ u)` reduces to the pos δ-rung engine
`thetaGeTwoDeltaLadderRung` (whose clean identity `TA + (-1)^{|m|}•TR = 0` carries
no graded sign) — a machine-checked refutation shows the graded-signed variant
fails at `i = 3`.  The boundary `i = 2` (target degree `3-i = 1`, a discrete
corner) is a different corner shape and is handled separately by the assembly. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower connecting rung g₂ = sign • dual of δ on p-Sylow)
-- blueprint.tex cup:delta-both-tate (δ-move sign (-1)^{p+1}); dual-5-2-2-3-3 (sign pinned)
noncomputable def ladderMapG2Pos (hi3 : 3 ≤ i) (U₀ : OpenNormalSubgroup G)
    (hFixR : IsFixedBy R (U₀ : Subgroup G)) (hFixF : IsFixedBy F (U₀ : Subgroup G))
    (hFixA : IsFixedBy A (U₀ : Subgroup G))
    (eTgtR3 : Additive ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))
        ≃+ ↥(tateProfinite R (3 - i)))
    (hTgtπR3 : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))),
        (tateProfiniteπ R (3 - i) (by omega) U) (eTgtR3 (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram R (3 - i) (by omega)
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite R (3 - i))).comap eTgtR3.toAddMonoidHom)
        →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap V.eTgtA.toAddMonoidHom)
        →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) •
    (ContinuousAddMonoidHom.compLeft QModZd
      (pSylowComapConnectingCtsMap (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE U₀ hFixR hFixF hFixA
        p (2 - i) (3 - i) (by omega) (by ring) V.eTgtA V.hTgtπA eTgtR3 hTgtπR3)).toAddMonoidHom

end ThetaResolutionVerticalsPos

end TateCohomology
