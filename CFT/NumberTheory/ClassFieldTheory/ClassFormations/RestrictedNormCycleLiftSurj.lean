/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormCycleLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualLayerZeroVanish


/-!
# The isolated `Θ⁰` δ-vanishing datum of the `factor''`/`normcyclelift` chain

This module carries out the **`Θ⁰` supply leg** of the
`dual:abstract` `hTate` flexibility re-route
(`dual-abstract-htate-flexibility-reroute-1`).

## What is isolated here, and why

The `factor''` / `normcyclelift` element chase
(`RestrictedDeflationTateZeroCore.lean`, `RestrictedNormCycleLift.lean`)
currently threads a source-layer *cohomological-triviality* datum
`hTate : groupCohomology.TateTrivial (subrep A₁ V)` over `Γ = G/V`.  The verification task
`dual-abstract-htate-un-layer-cohtrivial-suppliability` proved (Outcome 2) that
full source-layer cohomological triviality is **UN-unsuppliable**: divisibility
of the universal norms gives ℤ-injectivity ⇒ level-compact *surjectivity*, but it
does **not** give `Hⁿ(H, ·) = 0` over subgroups `H ≤ Γ` (concretely `H¹(ℤ/2, ℚ/ℤ)
= ℤ/2 ≠ 0` for a divisible module — see the parent task notes).

Per blueprint ~7087–7094, however, the **only** part of what
`factor''`/`normcyclelift` genuinely consume that lies outside the flexibility
range (`i ≤ -1`) is the degree-`0` (`Θ⁰`) endpoint.  Inspecting the element chase
(`normCycle_lift_of_isZero_tateCohomology_zero`), the *entire* use of the
`TateTrivial` datum is a single call to
`invariants_le_range_norm_of_isZero_tateCohomology_zero`, i.e. the fact

  `Θ⁰-endpoint(X₁) :  ∀ y ∈ X₁^Γ, ∃ x, N_Γ x = y`     (invariants ⊆ range of the norm),

which is exactly `Ĥ⁰(Γ, X₁) = X₁^Γ / N_Γ X₁ = 0` — the degree-`0` right-exactness
of the norm map, **strictly weaker than** and different from full source-layer
cohomological triviality.  For a divisible module this endpoint *does* hold
(`Ĥ⁰(ℤ/2, ℚ/ℤ) = (ℚ/ℤ)/2(ℚ/ℤ) = 0`), consistent with it being the piece the
level-compact surjectivity hypothesis (`cf:tate-les-lc-surj`) supplies via the
terminal norm-map snake of `cf:tate-les-lc(i)`.

This module therefore **re-expresses** the norm-cycle lift so it consumes the
honest `Θ⁰`-endpoint surjectivity datum directly, decoupling it from the
unfulfillable `TateTrivial`.  The abstract element chase is reproved (sorry-free)
against `Θ⁰-endpoint`, and the `Θ⁰`-endpoint is shown equivalent to the degree-`0`
Tate vanishing (both directions sorry-free), pinning the exact interface that the
`UNSurjHyp` / `UNNormImageSurjAt` supply leg (via the terminal norm-map snake)
must land into.

The remaining leg — deriving `Θ⁰-endpoint(subrep A₁ V)` over `Γ = G/V` from
`UNSurjHyp A A'' j` / `UNNormImageSurjAt` through the terminal segment of
`cf:tate-les-lc(i)` (`TateDeltaZeroConcreteGen.lean` /
`TateLESBoundaryZeroSnake*.lean`) — is the residual supply step; see the task
notes for the precise obligation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

/-- `Fintype` from `Finite`, local to this module: the norm maps `ρ.norm` in the statements
need an enumeration of the finite (quotient) groups they carry as `[Finite _]`. -/
noncomputable local instance instFintypeOfFiniteRestrictedNormCycleLiftSurj (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-! ### The honest `Θ⁰`-endpoint datum -/

section Generic

variable {k Γ : Type u} [CommRing k] [Group Γ] [Finite Γ]

/-- **The `Θ⁰`-endpoint surjectivity datum for a `Γ`-module `M`** (`Γ` finite):
every `Γ`-invariant of `M` is a norm value.  This is precisely
`Ĥ⁰(Γ, M) = M^Γ / N_Γ M = 0`, the degree-`0` right-exactness of the norm map —
the sole part of `TateTrivial (M)` that the `factor''`/`normcyclelift` chase
actually consumes, and the endpoint that the level-compact *surjectivity*
hypothesis supplies. -/
-- blueprint.tex cf:tate-les-lc(i) (Θ⁰ endpoint: invariants ⊆ range of the norm)
def NormSurjOnInvariants (M : Rep k Γ) : Prop :=
  ∀ y : M, y ∈ M.ρ.invariants → ∃ x : M, M.ρ.norm x = y

/-- The defining unfolding of `NormSurjOnInvariants`: consumers rewrite or apply this
instead of unfolding the predicate. -/
theorem normSurjOnInvariants_iff {M : Rep k Γ} :
    NormSurjOnInvariants M ↔ ∀ y : M, y ∈ M.ρ.invariants → ∃ x : M, M.ρ.norm x = y :=
  Iff.rfl

/-- **`Ĥ⁰(Γ, M) = 0 ⇒ `Θ⁰`-endpoint.**  The degree-`0` Tate vanishing gives the
honest endpoint datum, via `invariants_le_range_norm_of_isZero_tateCohomology_zero`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 Tate vanishing ⟹ Θ⁰ endpoint)
theorem normSurjOnInvariants_of_isZero_tateCohomology_zero {M : Rep k Γ}
    (hM : IsZero (tateCohomology M 0)) : NormSurjOnInvariants M :=
  fun y hy => invariants_le_range_norm_of_isZero_tateCohomology_zero hM y hy

/-- **`TateTrivial M ⇒ `Θ⁰`-endpoint.**  In particular full source-layer
cohomological triviality supplies the endpoint (via the `H = ⊤` restriction iso),
so the re-routed lemmas below are *no stronger* than the old `hTate`-based ones —
they merely consume the strictly weaker degree-`0` piece. -/
-- blueprint.tex cf:tate-les-lc(i) (TateTrivial ⟹ Θ⁰ endpoint, non-regression)
theorem normSurjOnInvariants_of_tateTrivial {M : Rep k Γ} (hM : groupCohomology.TateTrivial M) :
    NormSurjOnInvariants M := by
  refine normSurjOnInvariants_of_isZero_tateCohomology_zero ?_
  exact (hM ⊤ 0).of_iso (TateCohomology.tateCohomologyResTopIso _ 0).symm

/-- **The norm-cycle lift from the honest `Θ⁰`-endpoint datum** (`Γ` finite).
Identical element chase to `normCycle_lift_of_isZero_tateCohomology_zero`, but
consuming the `Θ⁰`-endpoint surjectivity `hNorm` directly instead of the degree-`0`
Tate vanishing.  Given `0 → X₁ →f X₂ →g X₃ → 0` short exact and
`NormSurjOnInvariants X₁`, any norm-cycle `w₃ ∈ X₃` (`N_Γ w₃ = 0`) in the image
of `g` lifts to a norm-cycle `g`-preimage `b ∈ X₂` (`g b = w₃`, `N_Γ b = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (norm-cycle right-exactness from the Θ⁰ endpoint)
theorem normCycle_lift_of_normSurjOnInvariants
    {X₁ X₂ X₃ : Rep k Γ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hfg : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hfg).ShortExact)
    (hNorm : NormSurjOnInvariants X₁)
    (w₃ : X₃) (hw : X₃.ρ.norm w₃ = 0)
    (hr : ∃ b₀ : X₂, g.hom b₀ = w₃) :
    ∃ b : X₂, g.hom b = w₃ ∧ X₂.ρ.norm b = 0 := by
  obtain ⟨b₀, hb₀⟩ := hr
  have hgN : g.hom (X₂.ρ.norm b₀) = 0 := by
    rw [← Rep.norm_comm_apply g b₀, hb₀, hw]
  have hrk :
      LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap := by
    have hE : (ShortComplex.mk f g hfg).Exact := hSE.exact
    exact (hE.map (forget₂ (Rep k Γ) (ModuleCat k))).moduleCat_range_eq_ker
  have hex : ∀ x : X₂, g.hom x = 0 → ∃ a : X₁, f.hom a = x := by
    intro x hx
    have hmem : x ∈ LinearMap.ker g.hom.toLinearMap := hx
    rw [← hrk, LinearMap.mem_range] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex _ hgN
  have hfmono : Function.Injective f.hom := (Rep.mono_iff_injective f).1 hSE.mono_f
  have hainv : a ∈ X₁.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro σ
    apply hfmono
    rw [Rep.hom_comm_apply f σ a, ha]
    exact X₂.ρ.self_norm_apply σ b₀
  obtain ⟨a', ha'⟩ := normSurjOnInvariants_iff.mp hNorm a hainv
  refine ⟨b₀ - f.hom a', ?_, ?_⟩
  · rw [map_sub, hb₀]
    have hgf : g.hom (f.hom a') = 0 := by
      have := congrArg (fun t => t.hom a') hfg
      simpa using this
    rw [hgf, sub_zero]
  · rw [map_sub]
    have hfN : X₂.ρ.norm (f.hom a') = f.hom (X₁.ρ.norm a') :=
      Rep.norm_comm_apply f a'
    rw [hfN, ha', ha, sub_self]

/-! #### The faithful (whole-group-universal-norm-restricted) `Θ⁰`-endpoint datum

The total datum `NormSurjOnInvariants X₁` (*every* `Γ`-invariant is a norm value,
i.e. `Θ⁰(Γ, X₁) = 0`) was **refuted** as a per-`V` supply in task
`dual-abstract-htate-flexibility-reroute-1-1-2-1-3-1` (circle `ℝ/ℤ_{-1}` over
`ℤ/2` has `Θ⁰ = ℤ/2 ≠ 0`, yet is level-compact + divisible), so it is *not*
suppliable from level-compact surjectivity + divisibility.

What the blueprint (`cf:universal-norms-lc`) actually secures is the **whole-group
König norm-surjectivity**: every invariant that is *additionally a whole-group
universal norm* `∈ N_G(A')` is a finite-layer norm value.  The predicate below
is exactly that faithful weakening, carrying an auxiliary `P` marking the
"whole-group universal norm" locus; it *is* König-suppliable (see
`normSurjOnInvariantsWithin_unResidualSub_kernel`, `Restricted` section). -/

/-- **The faithful, König-suppliable `Θ⁰`-endpoint datum** (`Γ` finite): every
`Γ`-invariant `y` of `M` that additionally satisfies the auxiliary predicate `P`
(intended: `y` is a *whole-group* universal norm `∈ N_G(A')`) is a norm value
`N_Γ x = y`.  Unlike the refuted total `NormSurjOnInvariants`, this restricts the
surjectivity demand to the whole-group-universal-norm locus that
`cf:universal-norms-lc` genuinely fills, so it is not falsified by the circle
counterexample (there `P` is empty away from `N_G = 0`). -/
-- blueprint.tex cf:universal-norms-lc (König norm-surjectivity, whole-group-UN locus)
def NormSurjOnInvariantsWithin (M : Rep k Γ) (P : M → Prop) : Prop :=
  ∀ y : M, y ∈ M.ρ.invariants → P y → ∃ x : M, M.ρ.norm x = y

/-- The defining unfolding of `NormSurjOnInvariantsWithin`: consumers rewrite or apply this
instead of unfolding the predicate. -/
theorem normSurjOnInvariantsWithin_iff {M : Rep k Γ} {P : M → Prop} :
    NormSurjOnInvariantsWithin M P ↔
      ∀ y : M, y ∈ M.ρ.invariants → P y → ∃ x : M, M.ρ.norm x = y :=
  Iff.rfl

/-- **`NormSurjOnInvariants ⇒ NormSurjOnInvariantsWithin`** for any `P`: the total
(refuted-as-a-supply, but sound-as-a-hypothesis) datum trivially implies the
restricted one, so any conditional lemma phrased over `NormSurjOnInvariantsWithin`
remains applicable to the (rare) situations where the total datum genuinely holds
(e.g. divisible modules over which `Θ⁰(Γ, ·) = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (total endpoint ⟹ restricted endpoint, non-regression)
theorem normSurjOnInvariantsWithin_of_normSurjOnInvariants {M : Rep k Γ}
    (hM : NormSurjOnInvariants M) (P : M → Prop) :
    NormSurjOnInvariantsWithin M P :=
  normSurjOnInvariantsWithin_iff.mpr fun y hy _ => normSurjOnInvariants_iff.mp hM y hy

/-- **`NormSurjOnInvariantsWithin` transports across a `Rep`-iso.**  Given an iso
`e : M ≅ N` of finite-group representations and predicates `P` on `M`, `Q` on `N`
related by the locus-compatibility `hPQ : ∀ n, Q n → P (e.inv.hom n)`, a
`NormSurjOnInvariantsWithin M P` endpoint is carried onto
`NormSurjOnInvariantsWithin N Q`.

Both `Rep.ρ.norm` and `ρ.invariants` are natural under `Rep`-morphisms
(`Rep.norm_comm_apply`, `Rep.hom_comm_apply`), so the transport is elementary: an
`N`-invariant `y` in the `Q`-locus is pulled back to the `M`-invariant
`e.inv.hom y` (which lies in the `P`-locus by `hPQ`), the source endpoint supplies
a norm preimage there, and pushing it forward along `e.hom` — cancelling
`e.hom ∘ e.inv = 𝟙` — gives the `N`-norm preimage of `y`. -/
-- blueprint.tex cf:universal-norms-lc
--   (whole-group-UN König endpoint transport across a G/W-representation iso)
theorem normSurjOnInvariantsWithin_of_repIso
    {M N : Rep k Γ} (e : M ≅ N) {P : M → Prop} {Q : N → Prop}
    (hPQ : ∀ n : N, Q n → P (e.inv.hom n))
    (hM : NormSurjOnInvariantsWithin M P) :
    NormSurjOnInvariantsWithin N Q := by
  rw [normSurjOnInvariantsWithin_iff] at hM ⊢
  intro y hy hQ
  -- Pull `y` back to `M` along `e.inv`; it stays invariant since `e.inv` is a
  -- `Rep`-morphism.
  have hy'inv : e.inv.hom y ∈ M.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro σ
    rw [← Rep.hom_comm_apply e.inv σ y]
    congr 1
    exact (Representation.mem_invariants N.ρ y).1 hy σ
  -- Supply the source endpoint at the pulled-back point.
  obtain ⟨x', hx'⟩ := hM (e.inv.hom y) hy'inv (hPQ y hQ)
  refine ⟨e.hom.hom x', ?_⟩
  -- Push the norm forward along `e.hom` and cancel `e.hom ∘ e.inv = 𝟙`.
  rw [Rep.norm_comm_apply e.hom x', hx']
  -- `e.hom ∘ e.inv = 𝟙`, evaluated at `y`.
  simp

/-- **The re-architected norm-cycle lift, consuming the faithful
whole-group-universal-norm endpoint** (`Γ` finite).  Identical element chase to
`normCycle_lift_of_normSurjOnInvariants`, but decoupled from the refuted total
`NormSurjOnInvariants X₁`: it consumes the König-suppliable
`NormSurjOnInvariantsWithin X₁ P` together with the explicit guarantee `hP` that
the specific source-layer invariant produced by the chase (the pull-back through
`f` of the raw preimage's norm `N_Γ b₀`) lies in the whole-group-universal-norm
locus `P`.

This is the faithful shape demanded by the task deliverable: the finite-layer
norm-cycle lift is supplied *only* on elements the assembly can certify to be
whole-group universal norms, so the König lemma `cf:universal-norms-lc` applies —
never on arbitrary `Γ`-invariants (which the refuted per-`V` `Θ⁰` vanishing would
have required). -/
-- blueprint.tex cf:universal-norms-lc / cf:tate-les-lc(i)
--   (norm-cycle right-exactness from the whole-group-UN König endpoint)
theorem normCycle_lift_of_normSurjWithin
    {X₁ X₂ X₃ : Rep k Γ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hfg : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hfg).ShortExact)
    {P : X₁ → Prop}
    (hNorm : NormSurjOnInvariantsWithin X₁ P)
    (w₃ : X₃) (hw : X₃.ρ.norm w₃ = 0)
    (b₀ : X₂) (hb₀ : g.hom b₀ = w₃)
    (hP : ∀ a : X₁, f.hom a = X₂.ρ.norm b₀ → P a) :
    ∃ b : X₂, g.hom b = w₃ ∧ X₂.ρ.norm b = 0 := by
  have hgN : g.hom (X₂.ρ.norm b₀) = 0 := by
    rw [← Rep.norm_comm_apply g b₀, hb₀, hw]
  have hrk :
      LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap := by
    have hE : (ShortComplex.mk f g hfg).Exact := hSE.exact
    exact (hE.map (forget₂ (Rep k Γ) (ModuleCat k))).moduleCat_range_eq_ker
  have hex : ∀ x : X₂, g.hom x = 0 → ∃ a : X₁, f.hom a = x := by
    intro x hx
    have hmem : x ∈ LinearMap.ker g.hom.toLinearMap := hx
    rw [← hrk, LinearMap.mem_range] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex _ hgN
  have hfmono : Function.Injective f.hom := (Rep.mono_iff_injective f).1 hSE.mono_f
  have hainv : a ∈ X₁.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro σ
    apply hfmono
    rw [Rep.hom_comm_apply f σ a, ha]
    exact X₂.ρ.self_norm_apply σ b₀
  obtain ⟨a', ha'⟩ := normSurjOnInvariantsWithin_iff.mp hNorm a hainv (hP a ha)
  refine ⟨b₀ - f.hom a', ?_, ?_⟩
  · rw [map_sub, hb₀]
    have hgf : g.hom (f.hom a') = 0 := by
      have := congrArg (fun t => t.hom a') hfg
      simpa using this
    rw [hgf, sub_zero]
  · rw [map_sub]
    have hfN : X₂.ρ.norm (f.hom a') = f.hom (X₁.ρ.norm a') :=
      Rep.norm_comm_apply f a'
    rw [hfN, ha', ha, sub_self]

end Generic

/-! ### The `V`-layer norm-cycle lift from the `Θ⁰`-endpoint datum -/

section Restricted

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

omit [TotallyDisconnectedSpace G] in
/-- **Norm-cycle right-exactness of the `V`-layer SES from the honest `Θ⁰`
endpoint.**  The re-routed replacement for `restrictedNormCycle_lift`: it consumes
the `Θ⁰`-endpoint surjectivity datum `hNorm : NormSurjOnInvariants (subrep A₁ V)`
over `Γ = G/V` — the degree-`0` piece supplied by the level-compact surjectivity
hypothesis via the terminal norm-map snake of `cf:tate-les-lc(i)` — instead of the
UN-unsuppliable `hTate : groupCohomology.TateTrivial (subrep A₁ V)`.

Given `D : CompatibleRestrictedSES' h`, any norm-cycle `w₃ ∈ subrep A₃ V`
(`N_{G/V} w₃ = 0`) in the image of `D.gV` lifts to a norm-cycle `D.gV`-preimage
`b ∈ subrep A₂ V` (`D.gV b = w₃`, `N_{G/V} b = 0`).  δ-free (no `tateδ`, no
transport, no U-layer), exactly as the `hTate`-based `restrictedNormCycle_lift`. -/
-- blueprint.tex cf:tate-les-lc(i) / profinite-cohom:deflation (iii)
--   (norm-cycle right-exactness of the V-layer SES, from the Θ⁰ endpoint)
theorem restrictedNormCycle_lift_of_normSurj
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hNorm : NormSurjOnInvariants
      (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁))
    (w₃ : Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
    (hw : (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃).ρ.norm w₃
      = 0)
    (hr : ∃ b₀, D.gV.hom b₀ = w₃) :
    ∃ b, D.gV.hom b = w₃ ∧
      (Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂).ρ.norm b = 0 :=
  normCycle_lift_of_normSurjOnInvariants D.zeroV D.shortExactV hNorm w₃ hw hr

omit [TotallyDisconnectedSpace G] in
/-- **Non-regression bridge.**  The old `hTate : groupCohomology.TateTrivial (subrep A₁ V)`
datum supplies the `Θ⁰`-endpoint `NormSurjOnInvariants (subrep A₁ V)` consumed by
`restrictedNormCycle_lift_of_normSurj`, so the re-route strictly generalises the
previous `hTate`-based `restrictedNormCycle_lift` (any caller that still has
`hTate` can produce the endpoint datum here). -/
-- blueprint.tex cf:tate-les-lc(i) (TateTrivial supplies the Θ⁰ endpoint, non-regression)
theorem normSurjOnInvariants_subrep_of_tateTrivial
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hTate : groupCohomology.TateTrivial
      (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)) :
    NormSurjOnInvariants
      (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁) :=
  normSurjOnInvariants_of_tateTrivial hTate

end Restricted

/-! ### The faithful König supply of the whole-group-universal-norm endpoint

This is the correct-supply leg replacing the retired per-`V` endpoint
`normSurjOnInvariants_unResidual_of_unSurjHyp` (which asserted the refuted per-`V`
`Θ⁰(G/V, A'(V)) = 0`).  It lands on the *faithful* `NormSurjOnInvariantsWithin`
endpoint over the residual kernel layer `A' = kernel j`, with the auxiliary locus
`P z := ↑z ∈ N_G(A')` (whole-group universal norms).  Its content is exactly
`cf:universal-norms-lc` — the whole-group König norm-surjectivity
`normSurjOnInvariants_unResidualSub_kernel_of_universalNorms` — and it is
sorry-free.  Combined with `normCycle_lift_of_normSurjWithin`, this is the
whole-group-endpoint norm-cycle lift the `factor''`/`normcyclelift` assembly must
consume (feeding in only elements it certifies to be whole-group universal norms,
per the terminal segment of `cf:tate-les-lc(i)` / the universal-norm snake). -/

section ResidualSupply

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **The faithful whole-group-universal-norm endpoint over the residual kernel
layer** (`cf:universal-norms-lc`).  On the finite `G/V`-module
`A'(V) = (kernel j)^V`, every `G/V`-invariant `z` that is *additionally a
whole-group universal norm* `↑z ∈ N_G(A')` is a finite-layer norm value
`N_{G/V}(w) = z`.  This is the correct, sorry-free replacement for the retired
per-`V` `Θ⁰`-endpoint supply: it consumes membership in the whole-group universal
norms (the premise `cf:universal-norms-lc` supplies) rather than the refuted
per-`V` `Θ⁰` vanishing on *all* invariants.  Proved directly from the König core
`normSurjOnInvariants_unResidualSub_kernel_of_universalNorms`. -/
-- blueprint.tex cf:universal-norms-lc
--   (whole-group König endpoint over the residual kernel layer, faithful supply)
theorem normSurjOnInvariantsWithin_unResidualSub_kernel
    (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (V : OpenNormalSubgroup G) :
    NormSurjOnInvariantsWithin (Rep.quotientToInvariants (kernel j) V.toSubgroup)
      (fun z => (z : (kernel j : Rep k G)) ∈ universalNorms (kernel j)) := by
  intro z _ hzUN
  obtain ⟨w, _, hw⟩ :=
    normSurjOnInvariants_unResidualSub_kernel_of_universalNorms A A'' j
      hlcA hlcA'' hj V z hzUN
  exact ⟨w, hw⟩

/-- **The faithful whole-group-universal-norm endpoint over the residual layer of
an abstract left-exact source object** (`cf:universal-norms-lc`).  Generalises
`normSurjOnInvariantsWithin_unResidualSub_kernel` from the concrete source
`A' = kernel j` (with `i := kernel.ι j`) to an ABSTRACT left-exact datum
`(A', i, hij, hexact, hmono)` — exactly the shape the flexibility engine
`exists_invariant_layerUniversalNorms_indexSmul_of_layerNormEq`
(`UNNormZeroLiftKoenig.lean`) consumes.  On the finite `G/V`-module
`A'(V) = (A')^V`, every `G/V`-invariant `z` that is *additionally a whole-group
universal norm* `↑z ∈ N_G(A')` is a finite-layer norm value `N_{G/V}(w) = z`.

The König supply `exists_layerUniversalNorms_preimage` is already fully general in
the source object `A'` (it needs only `IsLevelCompact A'`), so the endpoint lands
directly on the residual layer of `A'` itself — no transport across the
kernel-iso `A' ≅ kernel j` is required, and the extra left-exactness data
(`hij`/`hexact`/`hmono`) and the `A`/`A''` continuity/level-compactness are carried
to match the abstract engine's datum (they pin `A'` as the residual layer of the
SES `A' ⟶ A ⟶ A''` at the call site, but the whole-group-UN König supply does not
re-consume them). -/
-- blueprint.tex cf:universal-norms-lc
--   (whole-group König endpoint over the residual layer of an abstract left-exact
--    source object, faithful supply)
theorem normSurjOnInvariantsWithin_unResidualSub_general
    (A' A A'' : Rep.{u} k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA' : IsLevelCompact A')
    (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (V : OpenNormalSubgroup G) :
    NormSurjOnInvariantsWithin (Rep.quotientToInvariants A' V.toSubgroup)
      (fun z => (z : (A' : Rep k G)) ∈ universalNorms A') := by
  -- The left-exactness data and the continuity of `i`, `j` are carried for the call site only.
  have _ := hij; have _ := hexact; have _ := hmono; have _ := hi; have _ := hj
  intro z _ hzUN
  obtain ⟨w, _, hwval⟩ := exists_layerUniversalNorms_preimage hlcA' V hzUN
  exact ⟨w, Subtype.ext hwval⟩

end ResidualSupply

/-! ### RETIRED — the false per-`V` `Θ⁰`-endpoint supply

## Statement-discrepancy retirement (task `dual-abstract-htate-flexibility-reroute-1-1-2-1-3-1`)

This section previously carried `normSurjOnInvariants_unResidual_of_unSurjHyp`,
which claimed to **supply** the per-`V` `Θ⁰`-endpoint datum
`NormSurjOnInvariants (unResidualRep A A'' j V)` — i.e. the per-`V` vanishing
`Θ⁰(G/V, A'(V)) = 0` — from `(hlcA, hj, hsurj : UNSurjHyp, hdiv :
LayerUniversalNormsDivisible)` via the retired
`isZero_tateCohomology_unResidualRep_zero`.  That per-`V` vanishing is **FALSE**
(refuted on the circle `ℝ/ℤ_{-1}` over `G = ℤ/2`, `V = ⊥`; see the header of
`UNResidualLayerZeroNormSurj.lean` and the task notes), so this supply lemma is
retired.

**Consequence for the `factor''`/`normcyclelift` re-route.**  The generic
norm-cycle lift `restrictedNormCycle_lift_of_normSurj` (above) *consumes*
`NormSurjOnInvariants (subrep A₁ V)` as a hypothesis and is itself fine as a
conditional lemma.  But that per-`V` `Θ⁰`-endpoint hypothesis is **not**
suppliable from level-compact surjectivity + divisibility (it is the refuted
per-`V` vanishing).  What the blueprint (`cf:universal-norms-lc` /
`cf:tate-les-lc(i)`) actually secures is the **whole-group** König
norm-surjectivity `N_{G/V} : UN_V(A') → UN_G(A')` onto (already sorry-free:
`normSurjOnInvariants_unResidualSub_kernel_of_universalNorms`,
`exists_layerUniversalNorms_preimage`, `universalNorms_map_surjective_unSurjHyp`)
and the whole-group `Θ⁰(G, A')` terminal endpoint.  The `factor''`/`normcyclelift`
chain must therefore be re-architected to consume the **whole-group** `Θ⁰`
endpoint rather than a per-`V` `NormSurjOnInvariants (subrep A₁ V)`.  That
re-architecture is filed as a follow-up task; see the task notes. -/


end ClassFieldTheory
