/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Continuity of the snake connecting map of a `ModuleCat` snake input

Reusable engine for the terminal-snake continuity obligations of Leg A
(`class-formations-6-5-5-5-3-4-3-2-3-2-1-2` and siblings, blueprint
`\label{cf:tate-les-lc}`(i), blueprint.tex ~7455–7470; the "snake lemma in the
abelian category of compact abelian groups" step, blueprint.tex ~7436–7438).

For a `ShortComplex.SnakeInput (ModuleCat k)` `D`, given compact-Hausdorff term
topologies on the six objects that appear in the representative snake formula
`ShortComplex.SnakeInput.δ_apply` and continuity/surjectivity/injectivity of the
relevant vertical/horizontal maps, we prove that the underlying function of the
connecting map `D.δ` is `Continuous`.

## The section-free snake descent

A continuous *set* section of the compact surjection `D.L₁.g` is faithfully
impossible in general (a compact Hausdorff abelian group need not be totally
disconnected).  Instead we follow the blueprint's "snake lemma in the abelian
category of compact abelian groups" (blueprint.tex ~7436–7438) using the fact
that a continuous surjection from a **compact** space onto a **Hausdorff** space
is a quotient map (`IsQuotientMap.of_surjective_continuous`):

1. Build the compact **lift space**
   `P = {(x₃, x₂) | D.L₁.g x₂ = D.v₀₁.τ₃ x₃}`, a closed subset of the compact
   `D.L₀.X₃ × D.L₁.X₂` (closed because `D.L₁.X₃` is Hausdorff and both legs are
   continuous).  The projection `q : P → D.L₀.X₃`, `(x₃, x₂) ↦ x₃`, is a
   continuous surjection (`D.L₁.g` is surjective) from the compact `P` onto the
   Hausdorff source, hence a **quotient map**.
2. Define a **continuous** map `Φ : P → D.L₃.X₁` by `(x₃, x₂) ↦ D.v₂₃.τ₁ x₁`
   where `x₁ = (D.L₂.f)⁻¹ (D.v₁₂.τ₂ x₂)` — well defined because
   `D.v₁₂.τ₂ x₂ ∈ range (D.L₂.f)` (degreewise exactness of the middle column +
   the cocycle condition on `x₃`), unique by injectivity of `D.L₂.f`, continuous
   because `D.L₂.f` is a continuous injection out of a compact space into a
   Hausdorff one, hence a closed embedding (`Continuous.isClosedEmbedding`), so
   continuity of `x₁` is continuity of `D.L₂.f ∘ x₁ = D.v₁₂.τ₂ ∘ snd`
   (`Topology.IsEmbedding.continuous_iff`).
3. By the representative snake formula `ShortComplex.SnakeInput.δ_apply`,
   `Φ = D.δ ∘ q`, so `Continuous Φ` descends to `Continuous D.δ` across the
   quotient map `q`.

## Main statement

`moduleCat_snakeInput_δ_continuous` — `Continuous ⇑D.δ.hom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

namespace ClassFieldTheory

universe u

variable {k : Type u} [CommRing k]

/-- **Continuity of the snake connecting map `δ` of a `ModuleCat` snake input.**

For `D : ShortComplex.SnakeInput (ModuleCat k)`, given:

* compact-Hausdorff term topologies on the source `D.L₀.X₃` and the middle-column
  object `D.L₁.X₂`;
* a Hausdorff topology on `D.L₁.X₃` (so the lift space is closed) and on
  `D.L₂.X₂` (for the pull-back closed-embedding);
* a compact topology on `D.L₂.X₁`, and any topology on the target `D.L₃.X₁`
  (the descent only needs the compact source + Hausdorff source of the quotient
  map `q`, so no separation on the target is required);
* continuity of the maps `D.v₀₁.τ₃`, `D.L₁.g`, `D.v₁₂.τ₂`, `D.L₂.f`, `D.v₂₃.τ₁`,
  surjectivity of `D.L₁.g`, and injectivity of `D.L₂.f`,

the underlying function of `D.δ` is `Continuous`. -/
-- blueprint.tex cf:tate-les-lc (i) — snake-lemma δ continuity via the section-free
-- lift-space descent (blueprint.tex ~7436–7438).
--
-- Long proof (~80 tactic lines; PORT_STANDARD rule 7).
-- * Is the length necessary?  Mostly.  About 20 lines only install the twelve `@`-explicit
--   topology/separation hypotheses as local instances (the statement cannot carry them as
--   instance binders: the six carriers are `ModuleCat` objects with no ambient topology), and
--   the rest is three independent constructions — the closed lift space `P`, the lift `x₁`
--   along `D.L₂.f`, and the descent along the quotient map `q`.
-- * A general lemma to extract, or a construction to fix?  The three genuinely general steps
--   are Mathlib's already: `IsQuotientMap.of_surjective_continuous`,
--   `Continuous.isClosedEmbedding` + `Topology.IsEmbedding.continuous_iff`, `Continuous.congr`.
--   Using the second of these *is* the extraction performed on the port: the `cft` text built
--   `Equiv.ofInjective` and `Continuous.homeoOfEquivCompactToT2` by hand over ~35 lines to get
--   `hx₁_spec`/`hx₁_cont`; that block is now six lines (`choose` + one `rw`), which also
--   removed the seams on `Equiv.ofInjective` / `homeoOfEquivCompactToT2`.  What is left is
--   snake-input-specific glue (the `hmem` exactness computation and the `δ_apply`
--   representative) with exactly one consumer, so extracting it would only rename it.
-- * Strategy suboptimal or circular?  Not circular (nothing here is proved from `δ`'s
--   continuity), and the section-free route is forced: a continuous set section of the compact
--   surjection `D.L₁.g` need not exist (module docstring).
theorem moduleCat_snakeInput_δ_continuous
    (D : ShortComplex.SnakeInput (ModuleCat.{u} k))
    (t₀₃ : TopologicalSpace D.L₀.X₃)
    (t₁₂ : TopologicalSpace D.L₁.X₂)
    (t₁₃ : TopologicalSpace D.L₁.X₃)
    (t₂₁ : TopologicalSpace D.L₂.X₁)
    (t₂₂ : TopologicalSpace D.L₂.X₂)
    (t₃₁ : TopologicalSpace D.L₃.X₁)
    (hsrc_compact : @CompactSpace _ t₀₃)
    (hsrc_t2 : @T2Space _ t₀₃)
    (h13_t2 : @T2Space _ t₁₃)
    (h12_compact : @CompactSpace _ t₁₂)
    (h22_t2 : @T2Space _ t₂₂)
    (h21_compact : @CompactSpace _ t₂₁)
    (hv₀₁τ₃_cont : @Continuous _ _ t₀₃ t₁₃ ⇑D.v₀₁.τ₃.hom)
    (hL₁g_cont : @Continuous _ _ t₁₂ t₁₃ ⇑D.L₁.g.hom)
    (hL₁g_surj : Function.Surjective ⇑D.L₁.g.hom)
    (hv₁₂τ₂_cont : @Continuous _ _ t₁₂ t₂₂ ⇑D.v₁₂.τ₂.hom)
    (hL₂f_cont : @Continuous _ _ t₂₁ t₂₂ ⇑D.L₂.f.hom)
    (hL₂f_inj : Function.Injective ⇑D.L₂.f.hom)
    (hv₂₃τ₁_cont : @Continuous _ _ t₂₁ t₃₁ ⇑D.v₂₃.τ₁.hom) :
    @Continuous _ _ t₀₃ t₃₁ ⇑D.δ.hom := by
  classical
  -- Install the term topologies as instances so subtype/product topologies fire.
  let i03 : TopologicalSpace D.L₀.X₃ := t₀₃
  let i12 : TopologicalSpace D.L₁.X₂ := t₁₂
  let i13 : TopologicalSpace D.L₁.X₃ := t₁₃
  let i21 : TopologicalSpace D.L₂.X₁ := t₂₁
  let i22 : TopologicalSpace D.L₂.X₂ := t₂₂
  let i31 : TopologicalSpace D.L₃.X₁ := t₃₁
  have : @CompactSpace _ i03 := hsrc_compact
  have : @T2Space _ i03 := hsrc_t2
  have : @T2Space _ i13 := h13_t2
  have : @CompactSpace _ i12 := h12_compact
  have : @T2Space _ i22 := h22_t2
  have : @CompactSpace _ i21 := h21_compact
  -- Degreewise exactness of the middle column: `ker (L₂.g) = range (L₂.f)`.
  have hexact2 : Function.Exact ⇑D.L₂.f.hom ⇑D.L₂.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp D.L₂_exact
  -- === The lift space `P` ==================================================
  set P : Set (D.L₀.X₃ × D.L₁.X₂) :=
    {p | D.L₁.g.hom p.2 = D.v₀₁.τ₃.hom p.1} with hP
  have hPclosed : IsClosed P := by
    have hc1 : Continuous (fun p : D.L₀.X₃ × D.L₁.X₂ => D.L₁.g.hom p.2) :=
      hL₁g_cont.comp continuous_snd
    have hc2 : Continuous (fun p : D.L₀.X₃ × D.L₁.X₂ => D.v₀₁.τ₃.hom p.1) :=
      hv₀₁τ₃_cont.comp continuous_fst
    exact isClosed_eq hc1 hc2
  have hPcompact : CompactSpace ↥P :=
    isCompact_iff_compactSpace.mp hPclosed.isCompact
  -- === `q : P → source`, continuous surjection ===============================
  set q : ↥P → D.L₀.X₃ := fun p => p.val.1 with hq_def
  have hq_cont : Continuous q :=
    (continuous_fst.comp continuous_induced_dom)
  have hq_surj : Function.Surjective q := by
    intro x₃
    obtain ⟨x₂, hx₂⟩ := hL₁g_surj (D.v₀₁.τ₃.hom x₃)
    exact ⟨⟨(x₃, x₂), by rw [hP, Set.mem_ofPred_eq]; exact hx₂⟩, rfl⟩
  have hq_quot : IsQuotientMap q :=
    IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  -- === The continuous representative map `Φ : P → target` ====================
  -- `D.v₁₂.τ₂ x₂ ∈ range (D.L₂.f)` for `(x₃, x₂) ∈ P`.
  have hmem : ∀ p : ↥P, D.v₁₂.τ₂.hom p.val.2 ∈ Set.range ⇑D.L₂.f.hom := by
    intro p
    -- `D.L₂.g (D.v₁₂.τ₂ x₂) = D.v₁₂.τ₃ (D.L₁.g x₂) = D.v₁₂.τ₃ (D.v₀₁.τ₃ x₃) = 0`.
    have hg0 : D.L₂.g.hom (D.v₁₂.τ₂.hom p.val.2) = 0 := by
      have hcomm := congrArg (fun φ : D.L₁.X₂ ⟶ D.L₂.X₃ => φ.hom p.val.2) D.v₁₂.comm₂₃
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      -- hcomm : D.L₂.g (D.v₁₂.τ₂ x₂) = D.v₁₂.τ₃ (D.L₁.g x₂)
      rw [hcomm]
      have hgx₂ := p.property
      rw [Set.mem_ofPred_eq] at hgx₂
      rw [hgx₂]
      have hww := congrArg (fun φ : D.L₀.X₃ ⟶ D.L₂.X₃ => φ.hom p.val.1) D.w₀₂_τ₃
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using hww
    exact (hexact2 (D.v₁₂.τ₂.hom p.val.2)).mp hg0
  -- `D.L₂.f` is a continuous injection from a compact space into a Hausdorff one, hence a closed
  -- embedding; continuity of a map into `D.L₂.X₁` is therefore continuity of its composite
  -- with `D.L₂.f` (`Topology.IsEmbedding.continuous_iff`).
  have hf_emb : Topology.IsEmbedding ⇑D.L₂.f.hom :=
    (hL₂f_cont.isClosedEmbedding hL₂f_inj).isEmbedding
  -- The lift `x₁ p` of `D.v₁₂.τ₂ x₂` along `D.L₂.f`, from `hmem`.
  choose x₁ hx₁_spec using fun p : ↥P => Set.mem_range.mp (hmem p)
  have hx₁_cont : Continuous x₁ := by
    rw [hf_emb.continuous_iff]
    exact (hv₁₂τ₂_cont.comp (continuous_snd.comp continuous_induced_dom)).congr
      fun p => (hx₁_spec p).symm
  set Φ : ↥P → D.L₃.X₁ := fun p => D.v₂₃.τ₁.hom (x₁ p) with hΦ_def
  have hΦ_cont : Continuous Φ := hv₂₃τ₁_cont.comp hx₁_cont
  -- === `Φ = δ ∘ q` by the representative snake formula ========================
  have hΦq : ∀ p : ↥P, Φ p = D.δ.hom (q p) := by
    intro p
    have hx₂ := p.property
    rw [Set.mem_ofPred_eq] at hx₂
    have hrepr := D.δ_apply p.val.1 p.val.2 (x₁ p) hx₂ (hx₁_spec p)
    rw [hΦ_def, hq_def]
    exact hrepr.symm
  -- === Descend through the quotient map ======================================
  refine (hq_quot.continuous_iff (g := ⇑D.δ.hom)).mpr ?_
  exact hΦ_cont.congr (fun p => hΦq p)

end ClassFieldTheory
