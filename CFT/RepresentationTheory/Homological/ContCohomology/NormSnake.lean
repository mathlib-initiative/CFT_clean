/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate


/-!
# The norm two-term complex and its snake connecting map

For a finite group `G` and a short exact sequence `T : 0 → X₁ → X₂ → X₃ → 0` of
`Rep k G`, the tying norm `N_A : A_G ⟶ A^G`
(`TateCohomology.normCoinvariantsToInvariants`) organises into a *vertical*
morphism of short complexes

    coinvariants row   X₁_G  ⟶ X₂_G  ⟶ X₃_G
          │ N₁            │ N₂         │ N₃
          ▼               ▼            ▼
    invariants  row    X₁^G  ⟶ X₂^G  ⟶ X₃^G

whose top row (the image of `T` under `Rep.coinvariantsFunctor`) is right exact
(coinvariants is a left adjoint) and whose bottom row (the image under
`Rep.invariantsFunctor`) is left exact (invariants is a right adjoint).  This is
precisely the datum of a `CategoryTheory.ShortComplex.SnakeInput`, whose kernel
row consists of the `kernel N_i` and whose cokernel row consists of the
`cokernel N_i`.

The snake connecting map of this input is

    `ContinuousCohomology.normSESδ hT :`
      `kernel (normCoinvariantsToInvariants T.X₃)`
        `⟶ cokernel (normCoinvariantsToInvariants T.X₁)`,

the degree `-1 → 0` seam of the Tate connecting map at the norm.  This is the
definitions layer for `profinite-cohom-5-2-1-1-1-1-3-1-1`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

section NormSnake

variable {T : ShortComplex (Rep k G)}

/-- **The vertical norm morphism of short complexes.**  The tying norm
`N : A_G ⟶ A^G` (`normCoinvariantsToInvariants`) applied objectwise to a short
complex `T` of `Rep k G`, viewed as a morphism from the coinvariants short
complex `T.map (Rep.coinvariantsFunctor k G)` to the invariants short complex
`T.map (Rep.invariantsFunctor k G)`.  The two commuting squares are naturality of
the norm (`normCoinvariantsToInvariants_naturality`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) / profinite-cohom:deflation (norm as vertical map)
noncomputable def normVert (T : ShortComplex (Rep k G)) :
    T.map (Rep.coinvariantsFunctor k G) ⟶ T.map (Rep.invariantsFunctor k G) :=
  ShortComplex.homMk
    (normCoinvariantsToInvariants T.X₁)
    (normCoinvariantsToInvariants T.X₂)
    (normCoinvariantsToInvariants T.X₃)
    (normCoinvariantsToInvariants_naturality T.f).symm
    (normCoinvariantsToInvariants_naturality T.g).symm

-- `@[implicit_reducible]` is applied as a separate `attribute` command rather than as an
-- attribute on the declaration, so that the declaration's signature text stays byte-identical
-- to `port-source` (the port gate diffs signature lines; PORT_STANDARD.md §3 rules 3 and 5).
attribute [implicit_reducible] normVert

@[simp] lemma normVert_τ₁ :
    (normVert T).τ₁ = normCoinvariantsToInvariants T.X₁ := rfl

@[simp] lemma normVert_τ₂ :
    (normVert T).τ₂ = normCoinvariantsToInvariants T.X₂ := rfl

@[simp] lemma normVert_τ₃ :
    (normVert T).τ₃ = normCoinvariantsToInvariants T.X₃ := rfl

omit [Fintype G] in
/-- The coinvariants row `X₁_G ⟶ X₂_G ⟶ X₃_G` of a short exact sequence `T` is
exact (coinvariants is a left adjoint, hence right exact) and its right-hand map
is epi. -/
lemma coinvariantsRow_exact_and_epi (hT : T.ShortExact) :
    (T.map (Rep.coinvariantsFunctor k G)).Exact
      ∧ Epi ((Rep.coinvariantsFunctor k G).map T.g) := by
  have : PreservesFiniteColimits (Rep.coinvariantsFunctor k G) := inferInstance
  exact (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (Rep.coinvariantsFunctor k G)).1 inferInstance T hT

omit [Fintype G] in
/-- The invariants row `X₁^G ⟶ X₂^G ⟶ X₃^G` of a short exact sequence `T` is
exact (invariants is a right adjoint, hence left exact) and its left-hand map is
mono. -/
lemma invariantsRow_exact_and_mono (hT : T.ShortExact) :
    (T.map (Rep.invariantsFunctor k G)).Exact
      ∧ Mono ((Rep.invariantsFunctor k G).map T.f) := by
  have : PreservesFiniteLimits (Rep.invariantsFunctor k G) := inferInstance
  exact (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (Rep.invariantsFunctor k G)).1 inferInstance T hT

/-- **The norm snake input.**  For a short exact sequence `T` of `Rep k G`, the
`ShortComplex.SnakeInput` whose middle rows are the coinvariants and invariants
rows of `T`, whose vertical maps are the tying norm `normVert`, whose kernel row
`L₀` is the categorical kernel of `normVert` (objectwise `kernel N_i`) and whose
cokernel row `L₃` is the categorical cokernel of `normVert` (objectwise
`cokernel N_i`). -/
-- blueprint.tex profinite-cohom:tate-les (norm SES snake input, -1 → 0)
noncomputable def normSnakeInput (hT : T.ShortExact) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) where
  L₀ := kernel (normVert T)
  L₁ := T.map (Rep.coinvariantsFunctor k G)
  L₂ := T.map (Rep.invariantsFunctor k G)
  L₃ := cokernel (normVert T)
  v₀₁ := kernel.ι (normVert T)
  v₁₂ := normVert T
  v₂₃ := cokernel.π (normVert T)
  w₀₂ := kernel.condition (normVert T)
  w₁₃ := cokernel.condition (normVert T)
  h₀ := kernelIsKernel (normVert T)
  h₃ := cokernelIsCokernel (normVert T)
  L₁_exact := (coinvariantsRow_exact_and_epi hT).1
  epi_L₁_g := (coinvariantsRow_exact_and_epi hT).2
  L₂_exact := (invariantsRow_exact_and_mono hT).1
  mono_L₂_f := (invariantsRow_exact_and_mono hT).2

attribute [implicit_reducible] normSnakeInput

/-- The iso `(normSnakeInput hT).L₀.X₃ ≅ kernel N_{X₃}` obtained from the fact that
the projection `ShortComplex.π₃` preserves kernels.  The source is stated through
the snake-input projection `.L₀.X₃` so that it matches `normSnakeδ` syntactically. -/
@[implicit_reducible]
noncomputable def normSnakeL₀X₃Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₀.X₃ ≅ kernel (normCoinvariantsToInvariants.{u, u} T.X₃) :=
  PreservesKernel.iso ShortComplex.π₃ (normVert T)

/-- The iso `(normSnakeInput hT).L₃.X₁ ≅ cokernel N_{X₁}` obtained from the fact
that the projection `ShortComplex.π₁` preserves cokernels.  The source is stated
through the snake-input projection `.L₃.X₁` so that it matches `normSnakeδ`. -/
@[implicit_reducible]
noncomputable def normSnakeL₃X₁Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₃.X₁ ≅ cokernel (normCoinvariantsToInvariants.{u, u} T.X₁) :=
  PreservesCokernel.iso ShortComplex.π₁ (normVert T)

-- blueprint.tex profinite-cohom:tate-les (norm SES connecting map, raw form)
/-- The raw snake connecting map of `normSnakeInput`, with source/target the
short-complex-level kernel/cokernel objects `(kernel (normVert T)).X₃` and
`(cokernel (normVert T)).X₁`. -/
@[implicit_reducible]
noncomputable def normSnakeδ (hT : T.ShortExact) :
    (normSnakeInput hT).L₀.X₃ ⟶ (normSnakeInput hT).L₃.X₁ :=
  (normSnakeInput hT).δ

-- blueprint.tex profinite-cohom:tate-les (norm SES connecting map, kernel N → cokernel N)
/-- **The norm SES snake connecting map** `kernel N_{X₃} ⟶ cokernel N_{X₁}`.
This is the `ShortComplex.SnakeInput.δ` of `normSnakeInput hT`, conjugated by the
objectwise kernel/cokernel presentations `normSnakeL₀X₃Iso` / `normSnakeL₃X₁Iso`
so that its source and target are the honest categorical kernel and cokernel of
the tying norm at `X₃` and `X₁`. -/
@[implicit_reducible]
noncomputable def normSESδ (hT : T.ShortExact) :
    kernel (normCoinvariantsToInvariants.{u, u} T.X₃)
      ⟶ cokernel (normCoinvariantsToInvariants.{u, u} T.X₁) :=
  (normSnakeL₀X₃Iso hT).inv ≫ normSnakeδ hT ≫ (normSnakeL₃X₁Iso hT).hom

/-- **The norm SES connecting map annihilates the middle kernel-row image.**  The
snake connecting map `normSESδ` kills the image of the kernel-row map
`(normSnakeInput hT).L₀.g` (transported to the honest kernel presentation by
`normSnakeL₀X₃Iso.hom`): this is Mathlib's `ShortComplex.SnakeInput.L₀_g_δ`
(`S.L₀.g ≫ S.δ = 0`) conjugated through the `normSESδ` presentation isos.

This is the abstract vanishing mechanism behind the `|Q|` double-count residuals:
any map into `kernel N_{X₃}` that factors (after `normSnakeL₀X₃Iso.hom`) through
`L₀.g` — i.e. lifts to the middle norm-kernel `L₀.X₂` — is annihilated by
`normSESδ`.  Reusable, `hT`-only (no invariants short-exactness needed). -/
-- blueprint.tex profinite-cohom:tate-les (δ kills the middle norm-kernel image)
lemma normSnakeL₀g_normSESδ (hT : T.ShortExact) :
    (normSnakeInput hT).L₀.g ≫ (normSnakeL₀X₃Iso hT).hom ≫ normSESδ hT = 0 := by
  rw [normSESδ, normSnakeδ]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc, (normSnakeInput hT).L₀_g_δ, zero_comp]

/-- **The cokernel presentation iso is compatible with the cokernel projection.**
The raw snake-input cokernel-row map `v₂₃.τ₁` (`= (cokernel.π (normVert T)).τ₁`)
followed by `normSnakeL₃X₁Iso.hom : L₃.X₁ ≅ cokernel N_{X₁}` is the honest cokernel
projection `cokernel.π N_{X₁}`.  This is the objectwise instance of
`PreservesCokernel.π_iso_hom` for the projection `ShortComplex.π₁`, and is the
clean element handle for reading the output of `normSESδ_apply` as a
`cokernel.π`-class. -/
-- blueprint.tex profinite-cohom:tate-les (cokernel presentation iso ↔ cokernel.π)
theorem normSnakeL₃X₁Iso_τ_π (hT : T.ShortExact) :
    (normSnakeInput hT).v₂₃.τ₁ ≫ (normSnakeL₃X₁Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants.{u, u} T.X₁) := by
  rw [normSnakeL₃X₁Iso]
  exact PreservesCokernel.π_iso_hom ShortComplex.π₁ (normVert T)

/-- **Element formula for the norm SES connecting map** (F3 step 1c, task
`…-Qfactor-refute-1`).  The reusable, `hT`-only representative-cycle formula for
`normSESδ`: given `z ∈ kernel N_{X₃}` and a coinvariants lift `x₂` of `z`
(`g x₂ = kernel.ι N_{X₃} z`, epi since coinvariants is right exact) together with
an invariants element `x₁` witnessing that the norm `N_{X₂} x₂` is in the image of
the invariants map `f` (`f x₁ = N_{X₂} x₂`), the connecting map sends `z` to the
`cokernel.π N_{X₁}`-class of `x₁`.  This is `ShortComplex.SnakeInput.δ_apply` for
`normSnakeInput hT`, transported through the kernel/cokernel presentation isos
(`normSnakeL₀X₃Iso_hom_ι` / `normSnakeL₃X₁Iso_τ_π`) so that its source, hypotheses,
and target are stated in the honest categorical `kernel.ι`/`cokernel.π` form.
This is the element-level tool for the per-position transport of
`normSESδ_deflation_naturality`. -/
-- blueprint.tex profinite-cohom:tate-les (representative-cycle formula for δ)
theorem normSESδ_apply (hT : T.ShortExact)
    (z : (kernel (normCoinvariantsToInvariants.{u, u} T.X₃) : ModuleCat.{u} k))
    (x₂ : (T.map (Rep.coinvariantsFunctor k G)).X₂)
    (x₁ : (T.map (Rep.invariantsFunctor k G)).X₁)
    (h₂ : (T.map (Rep.coinvariantsFunctor k G)).g x₂
            = kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃) z)
    (h₁ : (T.map (Rep.invariantsFunctor k G)).f x₁
            = normCoinvariantsToInvariants.{u, u} T.X₂ x₂) :
    (normSESδ hT) z
      = cokernel.π (normCoinvariantsToInvariants.{u, u} T.X₁) x₁ := by
  -- translate `h₂` into the raw snake-input form expected by `δ_apply`.  The
  -- kernel-ι compatibility of the presentation iso is `normSnakeL₀X₃Iso_hom_ι`
  -- (declared downstream in `NormSnakeInputHomNegOne`); reproven inline here to
  -- keep this fundamental element formula in the definitions layer.
  have hι : (normSnakeInput hT).v₀₁.τ₃ ((normSnakeL₀X₃Iso hT).inv z)
      = kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃) z := by
    have hhom : (normSnakeL₀X₃Iso hT).hom
          ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃)
        = (normSnakeInput hT).v₀₁.τ₃ := by
      rw [normSnakeL₀X₃Iso]
      exact ((Iso.inv_comp_eq (PreservesKernel.iso ShortComplex.π₃ (normVert T))).mp
        (PreservesKernel.iso_inv_ι ShortComplex.π₃ (normVert T))).symm
    have hmor : (normSnakeL₀X₃Iso hT).inv ≫ (normSnakeInput hT).v₀₁.τ₃
        = kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃) := by
      rw [← hhom, Iso.inv_hom_id_assoc]
    have hz := ConcreteCategory.congr_hom hmor z
    rwa [ConcreteCategory.comp_apply] at hz
  have h₂' : (T.map (Rep.coinvariantsFunctor k G)).g x₂
      = (normSnakeInput hT).v₀₁.τ₃ ((normSnakeL₀X₃Iso hT).inv z) := h₂.trans hι.symm
  -- raw `δ_apply` for `normSnakeInput hT`
  rw [normSESδ, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, normSnakeδ,
    (normSnakeInput hT).δ_apply _ x₂ x₁ h₂' h₁]
  -- translate the target back to `cokernel.π`
  have hπ := ConcreteCategory.congr_hom (normSnakeL₃X₁Iso_τ_π hT) x₁
  rwa [ConcreteCategory.comp_apply] at hπ

/-- The iso `(normSnakeInput hT).L₀.X₂ ≅ kernel N_{X₂}` (middle-position analogue of
`normSnakeL₀X₃Iso`), obtained from the fact that `ShortComplex.π₂` preserves
kernels.  The source is stated through the snake-input projection `.L₀.X₂`. -/
@[implicit_reducible]
noncomputable def normSnakeL₀X₂Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₀.X₂ ≅ kernel (normCoinvariantsToInvariants.{u, u} T.X₂) :=
  PreservesKernel.iso ShortComplex.π₂ (normVert T)

set_option backward.isDefEq.respectTransparency false in
/-- **The honest coinvariants-`g`-induced norm-kernel map is annihilated by
`normSESδ`.**  The map `kernel N_{X₂} ⟶ kernel N_{X₃}` built as the `kernel.map`
induced by the coinvariants/invariants images of `T.g` (tied by naturality of the
norm), post-composed with the norm-SES connecting map `normSESδ`, is zero.

This is the concrete (`kernel.map`-shaped) form of `normSnakeL₀g_normSESδ`: the
honest kernel map coincides, through the `normSnakeL₀X₂Iso`/`normSnakeL₀X₃Iso`
presentation isos, with the snake kernel-row map `(normSnakeInput hT).L₀.g`, which
Mathlib's `ShortComplex.SnakeInput.L₀_g_δ` (`S.L₀.g ≫ S.δ = 0`) annihilates.
Reusable, `hT`-only (no invariants short-exactness needed): any map into
`kernel N_{X₃}` that factors through this honest coinvariants-`g` kernel map is
killed by `normSESδ` — the abstract vanishing mechanism behind the `|Q|`
double-count residuals, now in the `kernel.map` shape the restricted transport
legs are actually built from. -/
-- blueprint.tex profinite-cohom:tate-les (δ kills the coinvariants-g norm-kernel image)
lemma normKerMap_normSESδ (hT : T.ShortExact) :
    kernel.map (normCoinvariantsToInvariants.{u, u} T.X₂)
        (normCoinvariantsToInvariants.{u, u} T.X₃)
        ((Rep.coinvariantsFunctor k G).map T.g)
        ((Rep.invariantsFunctor k G).map T.g)
        (normCoinvariantsToInvariants_naturality T.g).symm
      ≫ normSESδ hT = 0 := by
  have key : kernel.map (normCoinvariantsToInvariants.{u, u} T.X₂)
        (normCoinvariantsToInvariants.{u, u} T.X₃)
        ((Rep.coinvariantsFunctor k G).map T.g)
        ((Rep.invariantsFunctor k G).map T.g)
        (normCoinvariantsToInvariants_naturality T.g).symm
      = (normSnakeL₀X₂Iso hT).inv ≫ (normSnakeInput hT).L₀.g
          ≫ (normSnakeL₀X₃Iso hT).hom := by
    rw [← cancel_mono (kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃))]
    rw [kernel.lift_ι]
    -- `L₀X₃Iso.hom ≫ kernel.ι N_{X₃} = π₃.map (kernel.ι (normVert T))`
    have h3 : (normSnakeL₀X₃Iso hT).hom
          ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃)
        = ShortComplex.π₃.map (kernel.ι (normVert T)) := by
      rw [normSnakeL₀X₃Iso]
      exact ((Iso.inv_comp_eq (PreservesKernel.iso ShortComplex.π₃ (normVert T))).mp
        (PreservesKernel.iso_inv_ι ShortComplex.π₃ (normVert T))).symm
    -- `L₀X₂Iso.inv ≫ π₂.map (kernel.ι (normVert T)) = kernel.ι N_{X₂}`
    have h2 : (normSnakeL₀X₂Iso hT).inv
          ≫ ShortComplex.π₂.map (kernel.ι (normVert T))
        = kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₂) := by
      rw [normSnakeL₀X₂Iso]
      exact PreservesKernel.iso_inv_ι ShortComplex.π₂ (normVert T)
    -- `L₀.g ≫ (L₀X₃Iso.hom ≫ kernel.ι N_{X₃}) = π₂.map (kernel.ι α) ≫ (coinv).map g`
    -- via `h3` then the snake hom `(kernel.ι (normVert T)).comm₂₃`.
    have hg : (normSnakeInput hT).L₀.g
          ≫ (normSnakeL₀X₃Iso hT).hom
          ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} T.X₃)
        = ShortComplex.π₂.map (kernel.ι (normVert T))
          ≫ (Rep.coinvariantsFunctor k G).map T.g := by
      rw [h3]
      exact ((kernel.ι (normVert T)).comm₂₃).symm
    rw [Category.assoc, Category.assoc, hg, ← Category.assoc, h2]
  rw [key]
  simp only [Category.assoc, normSnakeL₀g_normSESδ, comp_zero]

end NormSnake

end ContinuousCohomology
