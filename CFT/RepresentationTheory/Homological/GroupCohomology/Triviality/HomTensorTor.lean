/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.TorTorsion


/-!
# Triviality: the four-term tensor sequence of a free presentation

Infrastructure for clause (3) of blueprint `\label{triviality:hom-tensor}` and
the helper facts (2)–(4) of `\label{triviality:hom-tensor-helpers}`
(`blueprint.tex` lines ~3300–3345).

Given a finite group `G` and `G`-modules `A B : Rep.{0} ℤ G`, the blueprint applies
`- ⊗ B` to a **free presentation**

    0 → R → F → A → 0

of `A` (with `F` an induced free `ℤ[G]`-module and `R := ker(F ⟶ A)` `ℤ`-free)
and, because `- ⊗ B` need not be left exact, carries the full four-term exact
sequence of `G`-modules

    0 → T(A,B) → R ⊗ B → F ⊗ B → A ⊗ B → 0

where `T(A,B) := ker(R ⊗ B → F ⊗ B) = Tor₁^ℤ(A, B)` is the error term. The
blueprint explicitly permits a `Tor`-free, elementary kernel presentation of the
error term, which is what we use here: `T(A,B)` is *defined* as the categorical
kernel `ker(R ⊗ B → F ⊗ B)` in the abelian category `Rep.{0} ℤ G`, avoiding Mathlib
derived functors.

Splitting the four-term sequence at

    K := im(R ⊗ B → F ⊗ B) = ker(F ⊗ B → A ⊗ B)

produces the two short exact sequences of `G`-modules

    0 → T(A,B) → R ⊗ B → K → 0        and        0 → K → F ⊗ B → A ⊗ B → 0

that `triviality-6-4-3` feeds into the two Tate long exact sequences.

## Faithfulness (load-bearing, per `SOURCE.md`)

* `F` is **induced** (`isInduced_presF`): a free `ℤ[G]`-module `Ind_G(ℤ^{(A.V)})`,
  hence `F ⊗ B` is induced (`foundations:ind-acyclic`(iii),
  `TateCohomology.isInduced_ind_tensor`) — used in the assembly.
* `R` is **`ℤ`-free** (`free_presR`): a `ℤ[G]`-submodule of the `ℤ`-free `F`
  (`triviality:submodule-free`, `groupCohomology.free_submodule_of_free`) — this
  is what makes `R` a direct summand of a free `ℤ[G]`-module in `-6-4-3`.

Neither hypothesis is weakened here.

## Reuse

* the induced/free identification `Rep.free ℤ G α ≅ Ind_G(ℤ^{(α)})` and
  `TateCohomology.isInduced_ind_tensor` (`foundations:ind-acyclic`);
* `groupCohomology.free_submodule_of_free` (`triviality:submodule-free`);
* the abelian-category kernel/cokernel machinery of `Rep.{0} ℤ G` and
  `CategoryTheory.ShortComplex.ShortExact`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

open scoped TensorProduct

namespace groupCohomology

open TateCohomology

universe u

variable {G : Type} [Group G] [Finite G]

/-! ## The free presentation `0 → R → F → A → 0` -/

/-- **The induced free cover `F = ℤ[G]^{(A.V)}` of `A`** (`triviality:hom-tensor`,
free presentation). This is `Rep.free ℤ G A.V`, a free `ℤ[G]`-module on the
underlying set of `A`; it is induced (`isInduced_presF`). -/
-- blueprint.tex triviality:hom-tensor (free presentation, F induced)
@[implicit_reducible]
noncomputable def presF (A : Rep.{0} ℤ G) : Rep.{0} ℤ G := Rep.free ℤ G A.V

/-- **The counit `F ⟶ A`** of the free presentation (`triviality:hom-tensor`).
Sends a generator to the corresponding element of `A`; it is an epimorphism. -/
-- blueprint.tex triviality:hom-tensor (free presentation, counit)
@[implicit_reducible]
noncomputable def presCounit (A : Rep.{0} ℤ G) : presF A ⟶ A :=
  Rep.freeLift ℤ G A (fun a => a)

/-- **The kernel `R := ker(F ⟶ A)`** of the free presentation
(`triviality:hom-tensor`). It is `ℤ`-free (`free_presR`). -/
-- blueprint.tex triviality:hom-tensor (free presentation, R := ker)
@[implicit_reducible]
noncomputable def presR (A : Rep.{0} ℤ G) : Rep.{0} ℤ G := kernel (presCounit A)

/-- **The inclusion `R ⟶ F`** of the free-presentation kernel. -/
-- blueprint.tex triviality:hom-tensor (free presentation, inclusion)
@[implicit_reducible]
noncomputable def presIota (A : Rep.{0} ℤ G) : presR A ⟶ presF A := kernel.ι (presCounit A)

/-- **`F` is induced** (`foundations:ind-acyclic`): `Rep.free ℤ G A.V` is
`Ind_G(ℤ^{(A.V)})`, an induced free `ℤ[G]`-module. Load-bearing: do not weaken. -/
-- blueprint.tex foundations:ind-acyclic (F = ℤ[G]^{(A.V)} induced)
theorem isInduced_presF (A : Rep.{0} ℤ G) : IsInduced (presF A) := by
  -- BUMP (B.1): `leftRegularTensorTrivialIsoFree` now lands in `Rep.trivial ℤ G ℤ[A.V]`.
  have e : Rep.free ℤ G A.V ≅ ind (Rep.trivial ℤ G (MonoidAlgebra ℤ A.V)) :=
    (Rep.leftRegularTensorTrivialIsoFree ℤ G A.V).symm ≪≫ (β_ _ _) ≪≫
      (indTensorIso (Rep.trivial ℤ G (MonoidAlgebra ℤ A.V))).symm
  exact (isInduced_ind _).of_iso e

omit [Finite G] in
/-- **The counit `F ⟶ A` is an epimorphism** (`triviality:hom-tensor`): every
element of `A` is the image of its corresponding generator. -/
-- blueprint.tex triviality:hom-tensor (free presentation, counit surjective)
theorem epi_presCounit (A : Rep.{0} ℤ G) : Epi (presCounit A) := by
  rw [Rep.epi_iff_surjective]
  intro a
  -- BUMP (B.1): inner layer of `Rep.free` is `ℤ[G]`.
  refine ⟨Finsupp.single a (MonoidAlgebra.single 1 1), ?_⟩
  -- `freeLift A.ρ id` sends the generator `single a (single 1 1)` to `a`.
  -- Pinning `σ := A.ρ` fixes the `Module ℤ A.V` instance to `A.hV2` (baked into `A.ρ`'s type),
  -- avoiding the `toIntModule` diamond without the brittle fully-explicit `@`-application.
  refine (Representation.freeLift_single_single (σ := A.ρ) a 1 1 (fun a => a)).trans ?_
  rw [map_one]
  exact @one_smul ℤ A.V _ (@Module.toDistribMulAction ℤ A.V _ _ A.hV2).toMulAction _

/-- `F.V = (A.V →₀ G →₀ ℤ)` is `ℤ`-free (a finsupp of finsupps of `ℤ`). -/
-- blueprint.tex triviality:hom-tensor (F = ℤ[G]^{(A.V)} ℤ-free)
instance freeResF_presF (A : Rep.{0} ℤ G) : Module.Free ℤ (presF A).V :=
  inferInstanceAs (Module.Free ℤ (Rep.free ℤ G A.V).V)

omit [Finite G] in
/-- **`R` is `ℤ`-free** (`triviality:submodule-free`): `R = ker(F ⟶ A)` is a
`ℤ[G]`-submodule of the `ℤ`-free `F`, hence `ℤ`-free. Load-bearing: do not
weaken. -/
-- blueprint.tex triviality:submodule-free (R ⊆ F ℤ-free ⇒ R ℤ-free)
theorem free_presR (A : Rep.{0} ℤ G) : Module.Free ℤ (presR A).V := by
  -- `toIntSubmodule` below lives over `AddCommGroup.toIntModule`; `freeResF_presF` is over
  -- `(presF A).hV2` (the default since Mathlib #44219). The two structures agree.
  have hF : @Module.Free ℤ (presF A).V _ _ (AddCommGroup.toIntModule _) :=
    by
      convert freeResF_presF A using 2
      exact Subsingleton.elim _ _
  -- Work at the level of additive groups to sidestep the `Module ℤ`-diamond
  -- between the representation instance `Rep.hV2` and `AddCommGroup.toIntModule`,
  -- exactly as in `groupCohomology.freeResKernel_free`.
  have hinj : Function.Injective (presIota A).hom := by
    rw [presIota]
    exact (Rep.mono_iff_injective (kernel.ι (presCounit A))).1 inferInstance
  let g : (presR A).V →+ (presF A).V :=
    AddMonoidHom.ofClass (presIota A).hom
  have hgi : Function.Injective g := hinj
  -- `g.range` is a `ℤ`-submodule of the `ℤ`-free `F.V`, hence free
  -- (`triviality:submodule-free`, `free_submodule_of_free`, PID).
  have hfree : Module.Free ℤ (↑↑g.range : Type _) :=
    free_submodule_of_free g.range.toIntSubmodule
  let e : (presR A).V ≃+ g.range := AddMonoidHom.ofInjective hgi
  convert Module.Free.of_equiv e.toIntLinearEquiv.symm using 2

omit [Finite G] in
/-- `R → F → A` composes to zero (`R = ker(F → A)`). -/
theorem presIota_comp_presCounit (A : Rep.{0} ℤ G) : presIota A ≫ presCounit A = 0 :=
  kernel.condition _

/-- **The free presentation as a short complex** `0 → R → F → A → 0`. -/
-- blueprint.tex triviality:hom-tensor (free presentation)
@[implicit_reducible]
noncomputable def presShortComplex (A : Rep.{0} ℤ G) : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.kernelSequence (presCounit A)

omit [Finite G] in
/-- **The free presentation `0 → R → F → A → 0` is short exact**: `R = ker` gives
exactness and `mono_f`, and `epi_presCounit` gives `epi_g`. -/
-- blueprint.tex triviality:hom-tensor (free presentation short exact)
theorem presShortComplex_shortExact (A : Rep.{0} ℤ G) : (presShortComplex A).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by dsimp only [presShortComplex]; infer_instance
  epi_g := by dsimp only [presShortComplex, ShortComplex.kernelSequence]; exact epi_presCounit A

/-! The objects of the free presentation, by `rfl` (the intended unfolding points of the
kernel sequence, so consumers rewrite instead of unfolding `ShortComplex.kernelSequence`). -/

omit [Finite G] in
theorem presShortComplex_X₁ (A : Rep.{0} ℤ G) : (presShortComplex A).X₁ = presR A := rfl

omit [Finite G] in
theorem presShortComplex_X₂ (A : Rep.{0} ℤ G) : (presShortComplex A).X₂ = presF A := rfl

omit [Finite G] in
theorem presShortComplex_X₃ (A : Rep.{0} ℤ G) : (presShortComplex A).X₃ = A := rfl

/-! ## The tensored four-term sequence -/

variable (B : Rep.{0} ℤ G)

/-- **The tensored inclusion `R ⊗ B → F ⊗ B`** (`- ⊗ B` applied to `R → F`). -/
-- blueprint.tex triviality:hom-tensor (R ⊗ B → F ⊗ B)
@[implicit_reducible]
noncomputable def presIotaTensor (A : Rep.{0} ℤ G) : presR A ⊗ B ⟶ presF A ⊗ B :=
  presIota A ▷ B

/-- **The tensored counit `F ⊗ B → A ⊗ B`** (`- ⊗ B` applied to `F → A`). -/
-- blueprint.tex triviality:hom-tensor (F ⊗ B → A ⊗ B)
@[implicit_reducible]
noncomputable def presCounitTensor (A : Rep.{0} ℤ G) : presF A ⊗ B ⟶ A ⊗ B :=
  presCounit A ▷ B

/-- **The error term `T(A,B) := ker(R ⊗ B → F ⊗ B) = Tor₁^ℤ(A, B)`**
(`triviality:hom-tensor`, `Tor`-free elementary kernel presentation). -/
-- blueprint.tex triviality:hom-tensor (error term T(A,B) = Tor₁(A,B))
@[implicit_reducible]
noncomputable def presTor (A : Rep.{0} ℤ G) : Rep.{0} ℤ G := kernel (presIotaTensor B A)

/-- **`F ⊗ B` is induced** (`foundations:ind-acyclic`(iii)): the tensor of the
induced `F` with `B` is induced. -/
-- blueprint.tex foundations:ind-acyclic (iii) (F ⊗ B induced)
theorem isInduced_presF_tensor (A : Rep.{0} ℤ G) : IsInduced (presF A ⊗ B) := by
  obtain ⟨C, ⟨e⟩⟩ := isInduced_presF A
  exact (isInduced_ind_tensor C B).of_iso (whiskerRightIso e B)

/-- **`K := ker(F ⊗ B → A ⊗ B)`**, the splitting object of the four-term
sequence; equal to `im(R ⊗ B → F ⊗ B)` by four-term exactness at `F ⊗ B`. -/
-- blueprint.tex triviality:hom-tensor (K = ker(F⊗B→A⊗B) = im(R⊗B→F⊗B))
-- Transparent wrapper (a kernel object, like `presR`/`presTor`): tagged so consumers identify
-- `(presRightShortComplex B A).X₁` with `presK B A` at `.implicit` transparency.
@[implicit_reducible]
noncomputable def presK (A : Rep.{0} ℤ G) : Rep.{0} ℤ G := kernel (presCounitTensor B A)

omit [Finite G] in
/-- The tensored inclusion `R ⊗ B → F ⊗ B` composes to zero with the tensored
counit `F ⊗ B → A ⊗ B`, so it factors through `K = ker(F ⊗ B → A ⊗ B)`. -/
-- blueprint.tex triviality:hom-tensor (R⊗B → F⊗B → A⊗B is zero)
theorem presIotaTensor_comp_presCounitTensor (A : Rep.{0} ℤ G) :
    presIotaTensor B A ≫ presCounitTensor B A = 0 := by
  dsimp only [presIotaTensor, presCounitTensor]
  rw [← comp_whiskerRight, presIota_comp_presCounit]
  simp

/-- **The factorisation `R ⊗ B → K`** through `K = ker(F ⊗ B → A ⊗ B)`; its image
is all of `K` (four-term exactness at `F ⊗ B`), i.e. it is an epimorphism. -/
-- blueprint.tex triviality:hom-tensor (R⊗B ↠ K)
@[implicit_reducible]
noncomputable def presRBtoK (A : Rep.{0} ℤ G) : presR A ⊗ B ⟶ kernel (presCounitTensor B A) :=
  kernel.lift (presCounitTensor B A) (presIotaTensor B A)
    (presIotaTensor_comp_presCounitTensor B A)

omit [Finite G] in
@[simp]
theorem presRBtoK_comp_ι (A : Rep.{0} ℤ G) :
    presRBtoK B A ≫ kernel.ι (presCounitTensor B A) = presIotaTensor B A :=
  kernel.lift_ι _ _ _

/-! ### The two split short exact sequences at `K` -/

/-- **Right short exact sequence** `0 → K → F ⊗ B → A ⊗ B → 0`
(`triviality:hom-tensor`, assembly). Exactness and `mono_f` are the kernel
sequence; `epi_g` is right-exactness of `- ⊗ B`. -/
-- blueprint.tex triviality:hom-tensor (0 → K → F⊗B → A⊗B → 0)
@[implicit_reducible]
noncomputable def presRightShortComplex (A : Rep.{0} ℤ G) : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.kernelSequence (presCounitTensor B A)

omit [Finite G] in
/-- The right short exact sequence `0 → K → F ⊗ B → A ⊗ B → 0` is short exact
(right-exactness of `- ⊗ B`). -/
-- blueprint.tex triviality:hom-tensor (0 → K → F⊗B → A⊗B → 0 short exact)
theorem presRightShortComplex_shortExact (A : Rep.{0} ℤ G) :
    (presRightShortComplex B A).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by dsimp only [presRightShortComplex]; infer_instance
  epi_g := by
    -- `g = presCounitTensor B A = presCounit A ▷ B = (tensorRight B).map (presCounit A)`.
    -- `- ⊗ B` is a left adjoint (`Rep ℤ G` is monoidal closed), so it preserves
    -- epimorphisms; `presCounit A` is epi (`epi_presCounit`, right-exactness).
    have := epi_presCounit A
    have : Limits.PreservesColimits (MonoidalCategory.tensorRight B) :=
      Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
    have h : Epi ((MonoidalCategory.tensorRight B).map (presCounit A)) :=
      (MonoidalCategory.tensorRight B).map_epi (presCounit A)
    exact h

/-- **Left short exact sequence** `0 → T(A,B) → R ⊗ B → K → 0`
(`triviality:hom-tensor`, assembly). `T(A,B) = ker(R ⊗ B → F ⊗ B) = ker(R ⊗ B → K)`
gives exactness and `mono_f`; `epi_g` is four-term exactness at `F ⊗ B`
(`Tor₁(F,B) = 0` truncation). -/
-- blueprint.tex triviality:hom-tensor (0 → T(A,B) → R⊗B → K → 0)
@[implicit_reducible]
noncomputable def presLeftShortComplex (A : Rep.{0} ℤ G) : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (kernel.ι (presIotaTensor B A)) (presRBtoK B A)
    (by
      apply (cancel_mono (kernel.ι (presCounitTensor B A))).1
      rw [Category.assoc, presRBtoK_comp_ι, kernel.condition, zero_comp])

omit [Finite G] in
/-- The left short exact sequence `0 → T(A,B) → R ⊗ B → K → 0` is short exact.
Exactness and `mono_f` come from the kernel presentation of `T(A,B)`; `epi_g`
(surjectivity of `R ⊗ B → K`) is four-term exactness at `F ⊗ B`, i.e.
`Tor₁^ℤ(F, B) = 0` since `F` is `ℤ`-free hence flat. -/
-- blueprint.tex triviality:hom-tensor (0 → T(A,B) → R⊗B → K → 0 short exact)
theorem presLeftShortComplex_shortExact (A : Rep.{0} ℤ G) :
    (presLeftShortComplex B A).ShortExact where
  mono_f := by dsimp only [presLeftShortComplex]; infer_instance
  exact := by
    -- `T(A,B) = ker(R⊗B → F⊗B)` is the kernel of `presRBtoK` because
    -- `presRBtoK ≫ (mono) kernel.ι = presIotaTensor` (`presRBtoK_comp_ι`):
    -- `ker(f ≫ mono) = ker f` (`isKernelOfComp`).
    apply ShortComplex.exact_of_f_is_kernel
    exact isKernelOfComp (kernel.ι (presCounitTensor B A)) (presIotaTensor B A)
      (kernelIsKernel (presIotaTensor B A))
      (presLeftShortComplex B A).zero (presRBtoK_comp_ι B A)
  epi_g := by
    -- `epi_g` is surjectivity of `R⊗B → K`, i.e. four-term exactness at `F⊗B`:
    -- `im(R⊗B→F⊗B) = ker(F⊗B→A⊗B)`. This is right-exactness of `- ⊗ B` applied
    -- to the short exact `0 → R → F → A → 0`: the mapped short complex
    -- `R⊗B → F⊗B → A⊗B` is exact, hence `kernel.lift = presRBtoK` is epi.
    have : Limits.PreservesColimits (MonoidalCategory.tensorRight B) :=
      Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
    have hmap : ((presShortComplex A).map (MonoidalCategory.tensorRight B)).Exact :=
      (presShortComplex_shortExact A).exact.map_of_epi_of_preservesCokernel
        (MonoidalCategory.tensorRight B) (epi_presCounit A) inferInstance
    exact hmap.epi_kernelLift

/-! The objects of the two split short exact sequences at `K`, by `rfl`. -/

omit [Finite G] in
theorem presLeftShortComplex_X₁ (A : Rep.{0} ℤ G) :
    (presLeftShortComplex B A).X₁ = presTor B A := rfl

omit [Finite G] in
theorem presLeftShortComplex_X₂ (A : Rep.{0} ℤ G) :
    (presLeftShortComplex B A).X₂ = presR A ⊗ B := rfl

omit [Finite G] in
theorem presLeftShortComplex_X₃ (A : Rep.{0} ℤ G) :
    (presLeftShortComplex B A).X₃ = presK B A := rfl

omit [Finite G] in
theorem presRightShortComplex_X₁ (A : Rep.{0} ℤ G) :
    (presRightShortComplex B A).X₁ = presK B A := rfl

omit [Finite G] in
theorem presRightShortComplex_X₂ (A : Rep.{0} ℤ G) :
    (presRightShortComplex B A).X₂ = presF A ⊗ B := rfl

omit [Finite G] in
theorem presRightShortComplex_X₃ (A : Rep.{0} ℤ G) :
    (presRightShortComplex B A).X₃ = A ⊗ B := rfl

omit [Finite G] in
/-- **The four-term exact sequence** `0 → T(A,B) → R ⊗ B → F ⊗ B → A ⊗ B → 0`,
recorded as its two constituent short exact sequences at
`K = im(R ⊗ B → F ⊗ B) = ker(F ⊗ B → A ⊗ B)`. Consumed by `triviality-6-4-3`. -/
-- blueprint.tex triviality:hom-tensor (four-term exact sequence)
theorem tensorFourTerm_shortExact (A : Rep.{0} ℤ G) :
    (presLeftShortComplex B A).ShortExact ∧ (presRightShortComplex B A).ShortExact :=
  ⟨presLeftShortComplex_shortExact B A, presRightShortComplex_shortExact B A⟩

/-- **`B` is `p`-torsion-free for every prime `p ∣ #G`** (hypothesis of
`triviality:hom-tensor`(3)).

For every prime `p` dividing `Nat.card G`, multiplication by `p` is injective on
`B.V`. This is the exact load-bearing hypothesis of clause (3): it is what makes
the `Tor₁^ℤ(A, B)` error term `p`-torsion-free over each Sylow `G_p`. -/
-- blueprint.tex triviality:hom-tensor (hypothesis of clause 3)
def PrimeTorsionFreeDvdOrder (B : Rep ℤ G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
    Function.Injective (fun b : B.V => (p : ℤ) • b)

/-! ## The error term `T(A,B)` is trivial over each Sylow `G_p`

Infrastructure for clause (3) of `triviality:hom-tensor` (`blueprint.tex`
lines ~3311–3333, helper facts (3)–(5) of `triviality:hom-tensor-helpers`).
With `B` `p`-torsion-free for every prime `p ∣ #G`
(`PrimeTorsionFreeDvdOrder B`), the error term `T(A,B) = ker(R ⊗ B → F ⊗ B)`
is:

* `p`-torsion-free for each such `p` (`injective_smul_presTor`): `T(A,B)` is a
  submodule of `R ⊗ B` and `R` is `ℤ`-free, so `R ⊗ B` is a direct sum of copies
  of `B`, on which `· p` is injective; equivalently, from `0 → B →(·p) B →
  B/pB → 0` and `Tor₂^ℤ = 0` the `Tor`-LES in the second variable gives `· p`
  injective on `Tor₁^ℤ(A,B)`;
* a **torsion** group (`isTorsion_presTor`): `Tor₁^ℤ(-,B)` is always a torsion
  abelian group (a `Tor`-free elementary kernel argument via `T(A,B) ⊆ R ⊗ B`
  is permitted);

hence for a prime `p ∣ #G` and a `p`-subgroup `P ≤ G`, multiplication by `p`
acts *bijectively* on `T(A,B)` (torsion + `p`-torsion-free), and
`foundations:prime-to-order-vanish`
(`TateCohomology.isZero_tateCohomology_of_primeToOrder_bijective`,
`foundations-12`) yields `Ĥⁿ(P, T(A,B)) = 0` for all `n`
(`isZero_tateCohomology_presTor_of_isPGroup`): the lemma's hypothesis "`q`
invertible for every prime `q ∣ #P`" holds vacuously except at `q = p` since
`#P` is a `p`-power. -/

omit [Finite G] in
/-- **`T(A,B)` is `p`-torsion-free** (`triviality:hom-tensor-helpers`(3)): when
`B` is `p`-torsion-free for every prime `p ∣ #G` (`PrimeTorsionFreeDvdOrder B`),
multiplication by such a `p` is injective on the error term
`T(A,B) = ker(R ⊗ B → F ⊗ B)`. Faithfulness: the `PrimeTorsionFreeDvdOrder B`
hypothesis is carried exactly; it is not strengthened to full `ℤ`-freeness. -/
-- blueprint.tex triviality:hom-tensor-helpers (3) (T(A,B) p-torsion-free)
theorem injective_smul_presTor (A : Rep.{0} ℤ G) (hB : PrimeTorsionFreeDvdOrder B)
    (p : ℕ) (hp : p.Prime) (hpG : p ∣ Nat.card G) :
    Function.Injective (fun t : (presTor B A).V => (p : ℤ) • t) := by
  -- Step 1: `·p` on `R ⊗ B = (presR A).V ⊗[ℤ] B.V` is `(·p)_B.lTensor R`, injective because `R` is
  -- `ℤ`-free (`free_presR`), hence flat (`Module.Flat.lTensor_preserves_injective_linearMap`).
  have : Module.Free ℤ (presR A).V := free_presR A
  rw [PrimeTorsionFreeDvdOrder] at hB
  have hf : Function.Injective ⇑((p : ℤ) • LinearMap.id : B.V →ₗ[ℤ] B.V) :=
    fun a b h => hB p hp hpG (by simpa using h)
  have hg : ∀ z, LinearMap.lTensor (presR A).V
      ((p : ℤ) • LinearMap.id : B.V →ₗ[ℤ] B.V) z = (p : ℤ) • z := by
    intro z
    induction z with
    | tmul m n =>
      rw [LinearMap.lTensor_tmul]
      exact map_zsmul (TensorProduct.mk ℤ (presR A).V B.V m) (p : ℤ) n
    | add x y hx hy =>
      rw [map_add, hx, hy]
      exact (zsmul_add x y (p : ℤ)).symm
  have hstep : Function.Injective (fun z : (presR A ⊗ B).V => (p : ℤ) • z) := fun a b hab =>
    Module.Flat.lTensor_preserves_injective_linearMap _ hf (by rw [hg, hg]; exact hab)
  -- Step 2: `T(A,B) = ker(R ⊗ B → F ⊗ B)` embeds in `R ⊗ B` by the injective, `ℤ`-linear kernel
  -- inclusion, which commutes with `·p`.
  have hι : Function.Injective (kernel.ι (presIotaTensor B A)).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  intro s t hst
  apply hι
  apply hstep
  dsimp only
  rw [← map_zsmul, ← map_zsmul]
  exact congrArg _ hst

omit [Finite G] in
/-- **`T(A,B)` is a torsion group** (`triviality:hom-tensor-helpers`(4)): every
element of the error term `T(A,B) = ker(R ⊗ B → F ⊗ B) = Tor₁^ℤ(A,B)` has finite
order. `Tor₁^ℤ(-,B)` is always a torsion abelian group; the blueprint permits a
`Tor`-free elementary argument via the kernel presentation `T(A,B) ⊆ R ⊗ B`. -/
-- blueprint.tex triviality:hom-tensor-helpers (4) (T(A,B) torsion)
theorem isTorsion_presTor (A : Rep.{0} ℤ G) (t : (presTor B A).V) :
    ∃ n : ℕ, 0 < n ∧ (n : ℤ) • t = 0 := by
  -- Apply the elementary `isTorsion_ker_rTensor'` to the injective, free-to-free map
  -- `ι = (presIota A).hom.toLinearMap` and pull the torsion of `x := (kernel.ι …).hom t`
  -- back through the injective kernel inclusion. The `ℤ`-module instances are pinned to the
  -- representations' own `hV2`, so that they match `(presR A ⊗ B).V = (presR A).V ⊗[ℤ] B.V`.
  let iB : Module ℤ B.V := B.hV2
  let iR : Module ℤ (presR A).V := (presR A).hV2
  let iF : Module ℤ (presF A).V := (presF A).hV2
  let itV : Module ℤ (presR A ⊗ B).V := (presR A ⊗ B).hV2
  let itT : Module ℤ (presTor B A).V := (presTor B A).hV2
  have : Module.Free ℤ (presR A).V := free_presR A
  let iota : (presR A).V →ₗ[ℤ] (presF A).V := (presIota A).hom.toLinearMap
  have hiota : Function.Injective iota :=
    (Rep.mono_iff_injective (kernel.ι (presCounit A))).1 inferInstance
  let x : (presR A).V ⊗[ℤ] B.V := (kernel.ι (presIotaTensor B A)).hom t
  -- The underlying map of `ι ▷ B` is `TensorProduct.map ι (LinearMap.id)`.
  have hmap : (presIotaTensor B A).hom.toLinearMap = TensorProduct.map iota LinearMap.id := by
    apply TensorProduct.ext'
    intro r b
    simp only [presIotaTensor, Rep.hom_whiskerRight,
      Representation.IntertwiningMap.toLinearMap_rTensor]
    rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  -- `(ι ⊗ 1) x = 0` from `kernel.condition`.
  have hx : TensorProduct.map iota LinearMap.id x = 0 := by
    have h := congr(($(kernel.condition (presIotaTensor B A))).hom t)
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at h
    rw [← hmap, Representation.IntertwiningMap.coe_toLinearMap]
    exact h
  obtain ⟨n, hn, hnx⟩ := isTorsion_ker_rTensor' iota hiota B.V x hx
  refine ⟨n, hn, (Rep.mono_iff_injective (kernel.ι (presIotaTensor B A))).1 inferInstance ?_⟩
  rw [map_zsmul, map_zero]
  exact hnx

/-- **Torsion + `p`-torsion-free ⇒ `· p` bijective** (elementary helper for
clause (3) assembly).

If `p` is prime, multiplication by `p` is injective on the abelian group `M`, and
every element of `M` has finite additive order, then multiplication by `p` is
bijective on `M`. This is exactly the input to
`foundations:prime-to-order-vanish` supplied by the error term `T(A,B)`
(`p`-torsion-free via `injective_smul_presTor`, torsion via `isTorsion_presTor`).

Surjectivity: given `m` of order `n`, strip factors of `p` from `n` using
injectivity of `· p` to reach `n'` with `p ∤ n'` and `n' • m = 0`; then `p` and
`n'` are coprime, so Bézout `1 = a·p + b·n'` gives `m = p • (a • m)`. -/
-- blueprint.tex triviality:hom-tensor-helpers (torsion + p-torsion-free ⇒ p invertible)
theorem bijective_nsmul_of_injective_zsmul_of_isTorsion {M : Type} [AddCommGroup M]
    {q : ℕ} (hq : q.Prime)
    (hinj : Function.Injective (fun m : M => (q : ℤ) • m))
    (htor : ∀ m : M, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • m = 0) :
    Function.Bijective (fun m : M => q • m) := by
  -- Injectivity is immediate from `(q : ℤ) • · = q • ·`; surjectivity is the coprime/Bézout
  -- argument above, by strong induction on the order `n` of `m`.
  refine ⟨fun a b hab => hinj (by simpa only [natCast_zsmul] using hab), fun m => ?_⟩
  dsimp only
  obtain ⟨n, hn0, hn⟩ := htor m
  revert hn0 hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn0 hn
    by_cases hqn : q ∣ n
    · -- `q ∣ n`: reduce `n` to `n / q` using injectivity of `· q`.
      obtain ⟨n1, rfl⟩ := hqn
      have hn1pos : 0 < n1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      have hqcast : ((q * n1 : ℕ) : ℤ) • m = 0 := hn
      have hzero : (q : ℤ) • ((n1 : ℤ) • m) = 0 := by
        rw [← mul_smul]; push_cast at hqcast ⊢; exact hqcast
      have hn1 : (n1 : ℤ) • m = 0 := hinj (by simpa using hzero)
      have hlt : n1 < q * n1 := by nlinarith [hq.two_le, hn1pos]
      exact ih n1 hlt hn1pos hn1
    · -- `q ∤ n`: `q` and `n` are coprime, use Bézout.
      have hco : Nat.Coprime q n := (Nat.Prime.coprime_iff_not_dvd hq).2 hqn
      have hg : Int.gcd (q : ℤ) (n : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hco
      have hbez : (1 : ℤ) =
          (q : ℤ) * Int.gcdA (q : ℤ) (n : ℤ) + (n : ℤ) * Int.gcdB (q : ℤ) (n : ℤ) := by
        have := Int.gcd_eq_gcd_ab (q : ℤ) (n : ℤ)
        rw [hg] at this; exact_mod_cast this
      refine ⟨Int.gcdA (q : ℤ) (n : ℤ) • m, ?_⟩
      rw [← natCast_zsmul, smul_smul]
      have hnm : ((n : ℤ) * Int.gcdB (q : ℤ) (n : ℤ)) • m = 0 := by
        rw [mul_comm, mul_smul, hn, smul_zero]
      have h1 : (q : ℤ) * Int.gcdA (q : ℤ) (n : ℤ)
          = 1 - (n : ℤ) * Int.gcdB (q : ℤ) (n : ℤ) := by linarith [hbez]
      rw [h1, sub_smul, one_smul, hnm, sub_zero]

/-- **`T(A,B)` is cohomologically trivial over each `p`-subgroup**
(`triviality:hom-tensor-helpers`(5)): for a prime `p ∣ #G`, a `p`-subgroup
`P ≤ G` (in particular a Sylow `p`-subgroup `G_p`), and `B` `p`-torsion-free
for every prime dividing `#G`, the Tate cohomology `Ĥⁿ(P, T(A,B))` vanishes in
every degree `n ∈ ℤ`.

Proof (`triviality:hom-tensor`(3)): `T(A,B)` is torsion (`isTorsion_presTor`)
and `p`-torsion-free (`injective_smul_presTor`), so `· p` is bijective on it;
since `#P` is a `p`-power, the hypothesis of
`foundations:prime-to-order-vanish`
(`isZero_tateCohomology_of_primeToOrder_bijective`) — `q` invertible for every
prime `q ∣ #P` — holds (only `q = p` occurs). -/
-- blueprint.tex triviality:hom-tensor-helpers (5) (T(A,B) trivial over G_p)
theorem isZero_tateCohomology_presTor_of_isPGroup (A : Rep.{0} ℤ G)
    (hB : PrimeTorsionFreeDvdOrder B) {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Subgroup G) (hP : IsPGroup p P) (n : ℤ) :
    haveI : Fintype P := Fintype.ofFinite P
    IsZero (tateCohomology (Rep.res P.subtype (presTor B A)) n) := by
  let : Fintype P := Fintype.ofFinite P
  -- Apply `foundations:prime-to-order-vanish` to the `P`-representation
  -- `Rep.res P.subtype (presTor B A)`, whose underlying module is `(presTor B A).V`.
  refine TateCohomology.isZero_tateCohomology_of_primeToOrder_bijective
    (Rep.res P.subtype (presTor B A)) ?_ n
  intro q hq hqP
  -- `#P` is a `p`-power, so the only prime `q ∣ #P` is `p` itself, and `p ∣ #G`: `hB` /
  -- `injective_smul_presTor` applies at `q`.
  have hqG : q ∣ Nat.card G := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
    have hqP' : q ∣ p ^ k := by rwa [← hk, Nat.card_eq_fintype_card]
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqP')]
  -- `· q` is bijective on `T(A,B)` (torsion + `q`-torsion-free); the underlying
  -- module of `Rep.res P.subtype (presTor B A)` is `(presTor B A).V`.
  exact bijective_nsmul_of_injective_zsmul_of_isTorsion hq
    (injective_smul_presTor B A hB q hq hqG)
    (isTorsion_presTor B A)

end groupCohomology
