/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Norm-cycle right-exactness of the `V`-layer SES (the `factor''` residual)

This module supplies the sole irreducible residual of the `factor''` `|Q|`
double-count chase (task
`…-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-4-3-2-3-1-1-1-1-normcyclelift`): the
**norm-cycle right-exactness** of the `G/V`-layer short exact sequence.

Given a short exact sequence `0 → X₁ →f X₂ →g X₃ → 0` of representations of a
*finite* group `Γ` (here `Γ = G/V`), a norm-cycle `w₃ ∈ X₃` (`N_Γ w₃ = 0`) that
lies in the image of `g` need NOT lift to a norm-cycle `g`-preimage in `X₂`: a
raw preimage `b₀` has `N_Γ b₀ ∈ ker g = im f`, and the resulting invariant
`a ∈ X₁^Γ` need not be a norm value.  The lift exists exactly when
`Ĥ⁰(Γ, X₁) = 0` (the source-layer Tate-triviality datum `hTate` threaded in by
`…-normcyclelift-1`), which makes every invariant of `X₁` a norm value.

The refutation that `QShortExact` alone (`H¹(Q, X₁) = 0`) is insufficient — and
that the genuine datum is `Ĥ⁰(G/V, X₁) = 0` — is recorded in the task history
(counterexample `k = ℤ`, `Γ = ℤ/2`, `0 → ℤ_triv → ℤ[ℤ/2] → ℤ_sign → 0`).

The mathematics is a clean element chase:

* `b₀` a raw `g`-preimage of `w₃`;
* `N_Γ b₀ ∈ ker g = im f`, say `N_Γ b₀ = f a`, and `a ∈ X₁^Γ` (`f` mono + equiv.);
* `Ĥ⁰(Γ, X₁) = 0 ⇒ a = N_Γ a'` for some `a'`;
* `b := b₀ − f a'` satisfies `g b = w₃` and `N_Γ b = f a − f a = 0`.

Only `TateCohomology.Rep.norm` naturality (`Rep.norm_comm_apply`), the invariants /
norm-image identification `Ĥ⁰ ≅ Aᴳ/N_G A`, and the `H = ⊤` restriction iso
(`tateCohomologyResTopIso`) are used; no `tateδ`, no transport, no U-layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteRestrictedNormCycleLift (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

/-! ### Generic finite-group facts -/

section Generic

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ]

/-- **`Ĥ⁰(Γ, M) = 0 ⇒ the norm surjects onto the invariants.**  If the Tate
cohomology `Ĥ⁰(Γ, M)` vanishes, then every invariant `y ∈ Mᴳ` is a norm value
`N_Γ x = y` for some `x ∈ M`.  This unwinds `Ĥ⁰ ≅ Mᴳ / N_Γ M` and the
surjectivity of the concrete norm `normCoinvariantsToInvariants M` onto the
invariants. -/
theorem invariants_le_range_norm_of_isZero_tateCohomology_zero
    {M : Rep k Γ} (hM : IsZero (tateCohomology M 0))
    (y : M) (hy : y ∈ M.ρ.invariants) :
    ∃ x : M, M.ρ.norm x = y := by
  -- `Ĥ⁰ = 0 ⇒ cokernel (normCoinvariantsToInvariants M) = 0 ⇒ the norm is epi.`
  have hzc : IsZero (cokernel (TateCohomology.normCoinvariantsToInvariants M)) :=
    hM.of_iso (TateCohomology.tateCohomologyIsoNormQuotient M ≪≫
      TateCohomology.cokernelTateToNorm0 M).symm
  have hπ : cokernel.π (TateCohomology.normCoinvariantsToInvariants M) = 0 :=
    hzc.eq_zero_of_tgt _
  have : Epi (TateCohomology.normCoinvariantsToInvariants M) :=
    Abelian.epi_of_cokernel_π_eq_zero _ hπ
  have hsurj : Function.Surjective (TateCohomology.normCoinvariantsToInvariants M).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨c, hc⟩ := hsurj ⟨y, hy⟩
  -- lift the coinvariant class `c` to an actual vector `x`
  have hepi : Function.Surjective ((Rep.coinvariantsMk k Γ).app M).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨x, hx⟩ := hepi c
  refine ⟨x, ?_⟩
  have hkey := congrArg (fun t => t x)
    (TateCohomology.normMk_subtype (A := M))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hkey
  -- `hkey : subtype (N (mk x)) = norm x`
  have : ((Rep.coinvariantsMk k Γ).app M).hom x = c := hx
  rw [this] at hkey
  rw [hc] at hkey
  -- now `hkey : (⟨y, hy⟩ : invariants).val = norm x`, i.e. `y = norm x`
  exact hkey.symm

/-- **Reverse of `invariants_le_range_norm_of_isZero_tateCohomology_zero`.**  If the
norm surjects onto the invariants of a finite-group module `M` (every
`Γ`-invariant is a norm value), then the degree-`0` Tate cohomology
`Ĥ⁰(Γ, M) = M^Γ / N_Γ M` vanishes.  This is the honest `IsZero`-endpoint bridge
consumed by the whole-group-kernel residual `Θ⁰` vanishing
(`dual-abstract-htate-flexibility-reroute-1-1-2-1`): it reduces the categorical
`IsZero` obligation to the elementary norm-surjectivity-on-invariants statement.
Route: norm surjectivity ⇒ `normCoinvariantsToInvariants M` epi (via
`normMk_subtype`) ⇒ `cokernel` is zero (`isZero_cokernel_of_epi`) ⇒ `IsZero` via
`tateCohomologyIsoNormQuotient ≪≫ cokernelTateToNorm0`. -/
-- blueprint.tex cf:tate-les-lc(i) (Θ⁰ endpoint: norm-surjectivity ⟹ IsZero)
theorem isZero_tateCohomology_zero_of_invariants_le_range_norm
    {M : Rep k Γ}
    (hsurj : ∀ y : M, y ∈ M.ρ.invariants → ∃ x : M, M.ρ.norm x = y) :
    IsZero (tateCohomology M 0) := by
  -- `normCoinvariantsToInvariants M` is surjective on the invariants.
  have hepi_surj :
      Function.Surjective (TateCohomology.normCoinvariantsToInvariants M).hom := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hsurj y hy
    refine ⟨((Rep.coinvariantsMk k Γ).app M).hom x, ?_⟩
    have hkey := congrArg (fun t => t x)
      (TateCohomology.normMk_subtype (A := M))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hkey
    -- `hkey : (N (mk x)).val = norm x`
    exact Subtype.ext (hkey.trans hx)
  have : Epi (TateCohomology.normCoinvariantsToInvariants M) :=
    (ModuleCat.epi_iff_surjective _).2 hepi_surj
  have hzc : IsZero (cokernel (TateCohomology.normCoinvariantsToInvariants M)) :=
    isZero_cokernel_of_epi _
  exact hzc.of_iso (TateCohomology.tateCohomologyIsoNormQuotient M ≪≫
    TateCohomology.cokernelTateToNorm0 M)

/-- **The norm-cycle lift for a short exact sequence of `Rep k Γ`, `Γ` finite.**
Given `0 → X₁ →f X₂ →g X₃ → 0` short exact and the source-layer degree-`0` Tate
vanishing `Ĥ⁰(Γ, X₁) = 0`, any norm-cycle `w₃ ∈ X₃` (`N_Γ w₃ = 0`) in the image
of `g` lifts to a norm-cycle `g`-preimage `b ∈ X₂` (`g b = w₃`, `N_Γ b = 0`). -/
theorem normCycle_lift_of_isZero_tateCohomology_zero
    {X₁ X₂ X₃ : Rep k Γ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hfg : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hfg).ShortExact)
    (hTate0 : IsZero (tateCohomology X₁ 0))
    (w₃ : X₃) (hw : X₃.ρ.norm w₃ = 0)
    (hr : ∃ b₀ : X₂, g.hom b₀ = w₃) :
    ∃ b : X₂, g.hom b = w₃ ∧ X₂.ρ.norm b = 0 := by
  obtain ⟨b₀, hb₀⟩ := hr
  -- `g (N b₀) = N (g b₀) = N w₃ = 0`
  have hgN : g.hom (X₂.ρ.norm b₀) = 0 := by
    rw [← Rep.norm_comm_apply g b₀, hb₀, hw]
  -- exactness: `N b₀ ∈ ker g = im f`
  have hrk :
      LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap := by
    have hE : (ShortComplex.mk f g hfg).Exact := hSE.exact
    have hEM := (hE.map (forget₂ (Rep k Γ) (ModuleCat k))).moduleCat_range_eq_ker
    exact hEM
  have hex : ∀ x : X₂, g.hom x = 0 → ∃ a : X₁, f.hom a = x := by
    intro x hx
    have hmem : x ∈ LinearMap.ker g.hom.toLinearMap := hx
    rw [← hrk, LinearMap.mem_range] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex _ hgN
  -- `a ∈ X₁^Γ`, since `f a = N b₀ ∈ X₂^Γ` and `f` is mono + equivariant
  have hfmono : Function.Injective f.hom := (Rep.mono_iff_injective f).1 hSE.mono_f
  have hainv : a ∈ X₁.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro σ
    apply hfmono
    rw [Rep.hom_comm_apply f σ a, ha]
    exact X₂.ρ.self_norm_apply σ b₀
  -- `Ĥ⁰(Γ, X₁) = 0 ⇒ a = N a'`
  obtain ⟨a', ha'⟩ := invariants_le_range_norm_of_isZero_tateCohomology_zero hTate0 a hainv
  refine ⟨b₀ - f.hom a', ?_, ?_⟩
  · -- `g (b₀ − f a') = g b₀ − g (f a') = w₃ − 0 = w₃`
    rw [map_sub, hb₀]
    have hgf : g.hom (f.hom a') = 0 := by
      have := congrArg (fun t => t.hom a') hfg
      simpa using this
    rw [hgf, sub_zero]
  · -- `N (b₀ − f a') = N b₀ − f (N a') = f a − f a = 0`
    rw [map_sub]
    have hfN : X₂.ρ.norm (f.hom a') = f.hom (X₁.ρ.norm a') :=
      Rep.norm_comm_apply f a'
    rw [hfN, ha', ha, sub_self]

end Generic

/-! ### The `V`-layer norm-cycle lift — RETIRED source-layer-triviality route

The `V`-layer instance previously lived here as `restrictedNormCycle_lift`,
consuming a source-layer *cohomological-triviality* datum
`hTate : groupCohomology.TateTrivial (subrep A₁ V)` over `Γ = G/V`.  That hypothesis was
verified UN-**unsuppliable** (task
`dual-abstract-htate-un-layer-cohtrivial-suppliability`, Outcome 2:
divisibility of the universal norms gives level-compact *surjectivity* but not
`Hⁿ(H, ·) = 0`; concretely `H¹(ℤ/2, ℚ/ℤ) = ℤ/2 ≠ 0` for a divisible module).

Per the `hTate` flexibility re-route (`dual-abstract-htate-flexibility-reroute`),
the `V`-layer lift is now supplied through the honest degree-`0` (`Θ⁰`) endpoint
datum `NormSurjOnInvariants` — the strictly weaker piece that the level-compact
*surjectivity* hypothesis (`cf:tate-les-lc-surj`) actually delivers via the
terminal norm-map snake of `cf:tate-les-lc(i)`.  The drop-in replacement is
`ClassFieldTheory.restrictedNormCycle_lift_of_normSurj`
(`RestrictedNormCycleLiftSurj.lean`), which reuses the sorry-free abstract chase
`normCycle_lift_of_normSurjOnInvariants` below.  A non-regression bridge
`normSurjOnInvariants_subrep_of_tateTrivial` there shows any caller still holding
`hTate` can produce the endpoint, so the re-route strictly generalises the
retired lemma.  The generic degree-`0`-Tate-vanishing chase
`normCycle_lift_of_isZero_tateCohomology_zero` and the invariants/norm-range fact
`invariants_le_range_norm_of_isZero_tateCohomology_zero` are retained above (both
consume only the honest `Ĥ⁰(Γ, ·) = 0`, never `TateTrivial`). -/

end ClassFieldTheory
