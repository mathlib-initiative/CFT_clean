/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensor

public import CFT.RepresentationTheory.Homological.TateCohomology.IhomShortExact

public import CFT.RepresentationTheory.Homological.TateCohomology.LongExactSequence

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsion

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso


/-!
# Global dual short-exactness from `p`-divisibility (`dual:abstract`(ii) Step 3)

The `i ≥ 3` positive-branch `FiveLemmaLadder` assembly of the general-bijectivity
proof needs the **global** short-exactness of the contravariant dual sequence

  `hSD : (groupCohomology.dualSC SA C).ShortExact`

for `SA : 0 → R → F → A → 0` a `ℤ`-free presentation of `A`.  For a general
finitely generated `A` this is **false**: epi of `Hom(F,C) → Hom(R,C)` is
equivalent to `Ext¹_ℤ(A,C) = 0`, which by the structure theorem is
`⊕_j C/m_jC` over the torsion orders `m_j` of `A`.  With `C` only `p`-divisible
(`IsPDivisible C p`, i.e. `C/pC = 0`), `C/m_jC = 0` holds only for **`p`-power**
`m_j`.  The blueprint (`dual:abstract-hypotheses`,
`prop:profinite-cup-compat-divisible-pos` (v'-β)) says exactly this: `C`
`p`-divisible supplies the global short-exactness *after* the `A/T_{p'}` reduction
(`dual:ii-content`, Step 3) makes every torsion order of `A` a power of `p`.

## Main declarations

* `TateCohomology.exists_linearMap_extend_of_pDivisible_pPowerTorsion_cokernel` —
  the pure `ℤ`-module extension lemma (Smith-normal-form content): for an
  injective `i : R →ₗ[ℤ] F` between finitely generated free `ℤ`-modules whose
  cokernel has only `p`-power torsion, any `ψ : R →ₗ[ℤ] C` into a `p`-divisible
  `C` extends along `i`.  (Proof deferred to `dual-5-2-2-4-4-1`.)
* `TateCohomology.dualSC_shortExact_of_pDivisible` — the provider theorem: for a
  short exact `ℤ`-free presentation `SA` with `SA.X₃` having no prime-to-`p`
  torsion and `C` `p`-divisible, `(groupCohomology.dualSC SA C).ShortExact`.

blueprint.tex dual:abstract (ii) / dual:ii-content (Step 3), dual:abstract-hypotheses
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

namespace TateCohomology

universe u

-- Long proof (55 lines), the three questions.  (1) Necessary?  Mostly: the idea is one line (a
-- prime `d ≠ p` dividing `a j` puts `(a j / d) • bM (f j)` into `N`), but reading off the
-- `bM (f j)`-coordinate through `coord_apply_embedding_eq_smul_coord` and the final `natAbs`
-- arithmetic are bookkeeping.  (2) Extraction: this lemma IS the extraction, out of the
-- 117-line `exists_linearMap_extend_of_pDivisible_pPowerTorsion_cokernel`; no construction is at
-- fault.  (3) Strategy: direct, not circular.
/-- **Invariant factors of a sublattice saturated away from `p` are powers of `p`.** If
`N ≤ F` contains `x` as soon as it contains `n • x` for some `n` prime to `p` (`hcoker`),
every invariant factor of a Smith normal form of `N` is, up to sign, a power of `p`: a prime
`d ≠ p` dividing `a j` would put `(a j / d) • bM (f j)` into `N`, whose `bM (f j)`-coordinate
must then be a multiple of `a j`. -/
private theorem exists_natAbs_smithNormalForm_a_eq_pow
    {F : Type u} [AddCommGroup F] [Module ℤ F] {ι : Type*}
    {N : Submodule ℤ F} {n : ℕ} (snf : Module.Basis.SmithNormalForm N ι n)
    (p : ℕ) (hp : p.Prime)
    (hcoker : ∀ (x : F) (n : ℕ), ¬ p ∣ n → n • x ∈ N → x ∈ N) (j : Fin n) :
    ∃ s : ℕ, (snf.a j).natAbs = p ^ s := by
  -- Pin the submodule `ℤ`-module structure on `↥N` (the `AddCommGroup.toIntModule` vs
  -- `Submodule.module` diamond over the concrete base `ℤ`).
  let : Module ℤ N := N.module
  -- The SNF relation with the ambient (`zsmul`) `ℤ`-action.
  have hsnf : (snf.bN j : F) = snf.a j • snf.bM (snf.f j) :=
    (snf.snf j).trans (Int.cast_smul_eq_zsmul ℤ (snf.a j) (snf.bM (snf.f j)))
  -- The invariant factor is nonzero (`bN` is a basis).
  have ha_ne : snf.a j ≠ 0 := by
    intro h0
    refine snf.bN.ne_zero j ?_
    have hz : (snf.bN j : F) = 0 := by rw [hsnf, h0, zero_zsmul]
    simpa using hz
  refine ⟨(snf.a j).natAbs.primeFactorsList.length, ?_⟩
  refine Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr (ha_ne)) ?_
  intro d hd hdvd
  by_contra hdp
  -- `(d : ℤ) ∣ a j`, so `a j = d * bb`.
  have hdvdZ : (d : ℤ) ∣ snf.a j :=
    (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.natAbs_dvd.mpr (dvd_refl _))
  obtain ⟨bb, hbb⟩ := hdvdZ
  -- `p ∤ d` (both prime, `d ≠ p`).
  have hpd : ¬ p ∣ d := by
    intro hpdd
    rcases hd.eq_one_or_self_of_dvd p hpdd with h1 | h2
    · exact hp.ne_one h1
    · exact hdp h2.symm
  -- `x := bb • bM (f j)` has `d • x = bN j ∈ N`, so by `hcoker`, `x ∈ N`.
  set x : F := bb • snf.bM (snf.f j) with hx
  have hmem : (d : ℕ) • x ∈ N := by
    have hxd : (d : ℕ) • x = (snf.bN j : F) := by
      rw [hsnf, hbb, hx, ← natCast_zsmul, ← mul_zsmul]
    rw [hxd]; exact (snf.bN j).2
  have hxmem : x ∈ N := hcoker x d hpd hmem
  -- The `bM (f j)`-coordinate of any element of `N` is a multiple of `a j`;
  -- for `x` it equals `bb`, so `a j ∣ bb`.
  let x' : N := ⟨x, hxmem⟩
  have hx' : (x' : F) = x := rfl
  have hcoord : snf.bM.repr x (snf.f j) = bb := by
    simp [hx]
  -- `bM.coord (f j) ∘ subtype = a j • bN.coord j` on `N`; evaluate at `x'`.
  have key := LinearMap.congr_fun (snf.coord_apply_embedding_eq_smul_coord (i := j)) x'
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.subtype_apply, hx',
      Module.Basis.coord_apply, hcoord, smul_eq_mul] at key
  have hdiv : snf.a j ∣ bb := ⟨snf.bN.coord j x', key⟩
  -- `a j = d * bb` and `a j ∣ bb` with `d ≥ 2` force `bb = 0`, hence `a j = 0`.
  have hbbne : bb ≠ 0 := by
    intro h0; exact ha_ne (by rw [hbb, h0, mul_zero])
  have hnat : (snf.a j).natAbs = d * bb.natAbs := by
    rw [hbb, Int.natAbs_mul, Int.natAbs_natCast]
  have hdvdnat : d * bb.natAbs ∣ bb.natAbs := by
    rw [← hnat]; exact Int.natAbs_dvd_natAbs.mpr hdiv
  have hbbpos : 0 < bb.natAbs := Int.natAbs_pos.mpr hbbne
  have hle := Nat.le_of_dvd hbbpos hdvdnat
  have hd2 := hd.two_le
  nlinarith [hbbpos, hd2, hle]

-- Long proof (82 lines), the three questions.  (1) Necessary?  Yes: Smith normal form, the
-- invariant factors are `p`-powers, `C` is `p^s`-divisible, solve on each basis vector, assemble
-- `φ` by `linearCombination` (`Basis.constr` is blocked by the `Module ℤ`/`zsmul` diamond) and
-- transport back through `LinearEquiv.ofInjective`.  (2) Extraction: the invariant-factor step
-- (50 lines) is now `exists_natAbs_smithNormalForm_a_eq_pow`; what remains is one step per
-- line of the blueprint argument.  No construction is at fault.  (3) Strategy: the standard
-- `Ext¹_ℤ(A, C) = 0` argument, not circular.
/-- **`ℤ`-module extension along an injection with `p`-power-torsion cokernel into
a `p`-divisible target** (`dual:abstract-hypotheses`, the `Ext¹_ℤ(A,C)=0` content
of Step 3).  Let `i : R →ₗ[ℤ] F` be an injective map of finitely generated free
`ℤ`-modules whose cokernel is `p`-power torsion (encoded as: any `x` with
`n • x ∈ range i` for some `n` coprime to `p` already lies in `range i`).  If `C`
is `p`-divisible (`∀ c, ∃ c', p • c' = c`) then every `ψ : R →ₗ[ℤ] C` extends
along `i`: there is `φ : F →ₗ[ℤ] C` with `φ ∘ₗ i = ψ`.

Mathematically: put `i` into Smith normal form, `F = ⊕ ℤ·bMⱼ`, `R = ⊕ ℤ·(aⱼ•bMⱼ)`,
so the cokernel torsion is `⊕ ℤ/(aⱼ)`; the `p`-power-torsion hypothesis forces
each invariant factor `aⱼ` to be a unit times a power of `p`, and `p`-divisibility
of `C` gives divisibility by every such `aⱼ`, so each generator of `R` lifts. -/
-- blueprint.tex dual:abstract-hypotheses (Ext¹_ℤ(A,C)=0 for A p-power torsion, C p-divisible)
theorem exists_linearMap_extend_of_pDivisible_pPowerTorsion_cokernel
    {R F : Type u} [AddCommGroup R] [Module ℤ R] [Module.Finite ℤ R] [Module.Free ℤ R]
    [AddCommGroup F] [Module ℤ F] [Module.Finite ℤ F] [Module.Free ℤ F]
    (i : R →ₗ[ℤ] F) (hi : Function.Injective i)
    {C : Type u} [AddCommGroup C] [Module ℤ C]
    (p : ℕ) (hp : p.Prime)
    (hCp : ∀ c : C, ∃ c' : C, (p : ℤ) • c' = c)
    (hcoker : ∀ (x : F) (n : ℕ), ¬ p ∣ n →
      n • x ∈ LinearMap.range i → x ∈ LinearMap.range i)
    (ψ : R →ₗ[ℤ] C) :
    ∃ φ : F →ₗ[ℤ] C, φ ∘ₗ i = ψ := by
  classical
  -- Pin the submodule `ℤ`-module structure on `↥(range i)` (avoid the
  -- `AddCommGroup.toIntModule` vs `Submodule.module` diamond over the concrete base `ℤ`).
  let : Module ℤ (LinearMap.range i) := (LinearMap.range i).module
  -- A basis of `F` and the Smith normal form of the submodule `range i ≤ F`.
  let b := Module.Free.chooseBasis ℤ F
  obtain ⟨n, snf⟩ := (LinearMap.range i).smithNormalForm b
  -- `e : R ≃ₗ range i` induced by the injection.
  let e := LinearEquiv.ofInjective i hi
  -- The SNF relation, restated with the ambient (`zsmul`) `ℤ`-action to avoid the
  -- `Module ℤ`/`zsmul` instance diamond in later rewrites.
  have hsnf : ∀ j, (snf.bN j : F) = snf.a j • snf.bM (snf.f j) := fun j =>
    (snf.snf j).trans (Int.cast_smul_eq_zsmul ℤ (snf.a j) (snf.bM (snf.f j)))
  -- `C` is `p^s`-divisible for every `s` (iterate `hCp`).
  have hpdiv : ∀ (s : ℕ) (c : C), ∃ c', ((p : ℤ) ^ s) • c' = c := by
    intro s
    induction s with
    | zero => intro c; exact ⟨c, by simp⟩
    | succ s ih =>
        intro c
        obtain ⟨d, hd⟩ := ih c
        obtain ⟨c', hc'⟩ := hCp d
        exact ⟨c', by rw [pow_succ, mul_smul, hc', hd]⟩
  -- Every invariant factor is (up to sign) a power of `p`.
  have hpow : ∀ j, ∃ s : ℕ, (snf.a j).natAbs = p ^ s :=
    exists_natAbs_smithNormalForm_a_eq_pow snf p hp hcoker
  -- For each `j`, solve `a j • v = ψ (e.symm (bN j))` using `p^s`-divisibility of `C`.
  have hsolve : ∀ j, ∃ v : C, snf.a j • v = ψ (e.symm (snf.bN j)) := by
    intro j
    obtain ⟨s, hs⟩ := hpow j
    obtain ⟨v0, hv0⟩ := hpdiv s (ψ (e.symm (snf.bN j)))
    have hcast : ((p : ℤ) ^ s) = ((snf.a j).natAbs : ℤ) := by rw [hs]; push_cast; ring
    rcases Int.natAbs_eq (snf.a j) with heq | heq
    · exact ⟨v0, by rw [heq, ← hcast, hv0]⟩
    · refine ⟨-v0, ?_⟩
      rw [zsmul_neg, heq, neg_zsmul, ← hcast, hv0, neg_neg]
  choose sol hsol using hsolve
  -- Assemble `φ` from `sol` along the basis `bM` (freely `0` off the image of `f`).
  set v := fun k => if hk : k ∈ Set.range snf.f then sol hk.choose else 0 with hv_def
  have hvj : ∀ j, v (snf.f j) = sol j := by
    intro j
    have hk : snf.f j ∈ Set.range snf.f := ⟨j, rfl⟩
    simp only [hv_def, hk, ↓reduceDIte]
    congr 1
    exact snf.f.injective hk.choose_spec
  -- `φ` is the `ℤ`-linear extension of `v` along `bM` (`Basis.constr` is avoided because
  -- of the `Module ℤ`/`zsmul` instance diamond; built directly from `linearCombination`).
  set φ : F →ₗ[ℤ] C := (Finsupp.linearCombination ℤ v).comp (snf.bM.repr : F →ₗ[ℤ] _)
    with hφdef
  have hφ : ∀ k, φ (snf.bM k) = v k := fun k => by
    rw [hφdef, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.linearCombination_single]
    exact (Int.cast_smul_eq_zsmul ℤ 1 (v k)).trans (one_zsmul (v k))
  have hφz : ∀ (a : ℤ) (k), φ (a • snf.bM k) = a • v k := fun a k => by
    rw [map_zsmul, hφ k]
  -- `φ` extends `ψ` along the subtype `range i ↪ F`; transport back through `e`.
  refine ⟨φ, ?_⟩
  have hcomp : φ ∘ₗ (LinearMap.range i).subtype
      = ψ ∘ₗ e.symm.toLinearMap := by
    apply snf.bN.ext
    intro j
    change φ ((LinearMap.range i).subtype (snf.bN j)) = ψ (e.symm.toLinearMap (snf.bN j))
    rw [Submodule.subtype_apply, hsnf j, hφz (snf.a j) (snf.f j), hvj j]
    exact hsol j
  refine LinearMap.ext (fun r => ?_)
  have h1 : i r = (LinearMap.range i).subtype (e r) := rfl
  rw [LinearMap.comp_apply, h1, ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]
  exact congrArg ψ (e.symm_apply_apply r)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Global dual short-exactness from `p`-divisibility** (`dual:abstract`(ii)
Step 3).  Let `SA : 0 → R → F → A → 0` be a short exact sequence in `Rep ℤ G`
with `R`, `F` finitely generated free `ℤ`-modules (a `ℤ`-free presentation of
`A = SA.X₃`), where `A` has **no prime-to-`p` torsion** (`primeToPTorsion p hp
SA.X₃ = ⊥`, i.e. all torsion of `A` is a power of `p`), and let `C` be a
`p`-divisible coefficient module (`IsPDivisible C p`).  Then the contravariant
dual sequence

  `0 → Hom(A, C) → Hom(F, C) → Hom(R, C) → 0`   (`groupCohomology.dualSC SA C`)

is short exact.

*Mono* and *middle exactness* are the always-available left-exactness of the
contravariant functor `Hom(-, C)` (they use no hypothesis on `C`; the same
argument as `ihom_shortExact_of_injective`).  *Epi* is the only place the
divisibility/torsion hypotheses enter: it reduces (via `Rep.epi_iff_surjective`
and `precompIH_hom_apply`) to extending an arbitrary `ℤ`-linear `ψ : R → C` along
the mono `SA.f`, and the cokernel `p`-power-torsion condition needed by
`exists_linearMap_extend_of_pDivisible_pPowerTorsion_cokernel` is exactly the
`primeToPTorsion … = ⊥` hypothesis transported across the exactness iso
`F / range(SA.f) ≅ A`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (Step 3): C p-divisible ⇒ dual SES exact
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β)
theorem dualSC_shortExact_of_pDivisible
    (SA : ShortComplex (Rep.{0} ℤ G)) (hSA : SA.ShortExact) (C : Rep.{0} ℤ G)
    [Module.Finite ℤ SA.X₁.V] [Module.Free ℤ SA.X₁.V]
    [Module.Finite ℤ SA.X₂.V] [Module.Free ℤ SA.X₂.V]
    [Module.Finite ℤ SA.X₃.V]
    (p : ℕ) (hp : p.Prime) (hCp : IsPDivisible C p)
    (hApp : primeToPTorsion p hp SA.X₃ = ⊥) :
    (groupCohomology.dualSC SA C).ShortExact := by
  have hfinj : Function.Injective SA.f.hom.toLinearMap :=
    (Rep.mono_iff_injective SA.f).1 hSA.mono_f
  have hex : Function.Exact SA.f.hom.toLinearMap SA.g.hom.toLinearMap :=
    TateCohomology.shortExact_function_exact hSA
  -- Mono and middle exactness are the always-available left-exactness of `Hom(-, C)`.
  have hLE : groupCohomology.DualLeftExact SA C :=
    groupCohomology.dualLeftExact_of_shortExact_source hSA C
  refine ShortComplex.ShortExact.mk' ?_ hLE.mono_f ?_
  · -- exactness at the middle (from the packaged `DualLeftExact` content)
    apply Functor.reflects_exact_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact hLE.exact
  · -- epi: extend maps along `SA.f` using `p`-divisibility of `C` at `p`-power orders
    rw [groupCohomology.dualSC_g, groupCohomology.pre_app_eq_precompIH]
    -- BUMP (A.1): after the rewrite the goal's objects are `(groupCohomology.dualSC SA C).X₂/X₃`
    -- (a `def`
    -- seam), so `Rep.epi_iff_surjective` no longer unifies at `implicit`; `change` first.
    change Epi (groupCohomology.precompIH SA.f C)
    rw [Rep.epi_iff_surjective]
    intro ψ
    -- The cokernel `p`-power-torsion condition, from `primeToPTorsion … = ⊥`.
    have hker : LinearMap.ker SA.g.hom.toLinearMap
        = LinearMap.range SA.f.hom.toLinearMap := LinearMap.exact_iff.1 hex
    have hcoker : ∀ (x : SA.X₂.V) (n : ℕ), ¬ p ∣ n →
        n • x ∈ LinearMap.range SA.f.hom.toLinearMap →
        x ∈ LinearMap.range SA.f.hom.toLinearMap := by
      intro x n hn hmem
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero p))
      rw [← hker] at hmem ⊢
      rw [LinearMap.mem_ker] at hmem ⊢
      rw [map_nsmul] at hmem
      have hmemT : SA.g.hom.toLinearMap x ∈ primeToPTorsion p hp SA.X₃ :=
        mem_primeToPTorsion.mpr ⟨n, hn0, hn, hmem⟩
      rw [hApp, Submodule.mem_bot] at hmemT
      exact hmemT
    obtain ⟨φ, hφ⟩ := exists_linearMap_extend_of_pDivisible_pPowerTorsion_cokernel
      SA.f.hom.toLinearMap hfinj p hp hCp hcoker ψ
    refine ⟨φ, ?_⟩
    change (groupCohomology.precompIH SA.f C).hom.toLinearMap φ = ψ
    rw [groupCohomology.precompIH_hom_apply]
    exact hφ

end TateCohomology
