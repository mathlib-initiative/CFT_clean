/-
Copyright (c) 2026 CFT contributors. All rights reserved.
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg



/-!
# The `(-1,0)` snake-input morphism, first column `f₀` (Tate → norm-complex)

For a finite group `G` and a short exact sequence `T : 0 → X₁ → X₂ → X₃ → 0` of
`Rep k G`, we build the first column `f₀` of the `(-1,0)` snake-input morphism
`φ` from the Tate homology snake input
`HomologicalComplex.HomologySequence.snakeInput (map_tateComplexFunctor_shortExact hT) (-1) 0 rfl`
to the norm-complex snake input `ContinuousCohomology.normSnakeInput hT`.

The `L₀` row of the Tate snake input is the degree-`(-1)` homology short complex
(objectwise `Ĥ⁻¹(G, X_i)`), and the `L₀` row of `normSnakeInput` is the kernel
row `kernel (normVert T)` (objectwise `kernel N_{X_i}`).  The column `f₀`
identifies `Ĥ⁻¹(G, X_i)` with `kernel N_{X_i}` objectwise via the degree-`(-1)`
kernel bridge `kernelBridgeNegOne` (`CFT/ProfiniteCohomology/Deflation.lean`),
composed with the objectwise kernel presentation `PreservesKernel.iso π_i`.

The two naturality squares require a **general-`φ` naturality of
`kernelBridgeNegOne`** (`kernelBridgeNegOne_naturality`), proved here from the
naturality of the tying map `tateNegOneToH0` and of `groupHomology.H0Iso`.

This is `profinite-cohom-5-2-1-1-1-1-3-1-1-2-2-1`, the `(-1,0)`-window analogue of
`TateCohomology.tateSnakeInputHomL₀` (`CFT/Foundations/Tate.lean`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteNormSnakeInputNegOne (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section KernelBridgeNaturality

/-- **Kernel-inclusion form of `kernelBridgeNegOne`** (public re-derivation).
Postcomposing the degree-`(-1)` kernel bridge `Ĥ⁻¹(G,A) ≅ kernel N_A` with the
categorical kernel inclusion `kernel N_A ↪ A_G` recovers the tying map
`tateNegOneToH0 A` followed by the `H₀ ≅ A_G` identification.  Re-derived from the
public `tateCohomologyNegOneIsoKerNorm_hom_subtype` and
`ModuleCat.kernelIsoKer_inv_kernel_ι`. -/
-- blueprint.tex profinite-cohom:deflation (deg -1 kernel presentation, inclusion form)
@[reassoc]
lemma kernelBridgeNegOne_hom_ι (A : Rep k G) :
    (kernelBridgeNegOne A).hom ≫ kernel.ι (normCoinvariantsToInvariants A)
      = tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom := by
  rw [kernelBridgeNegOne, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ModuleCat.kernelIsoKer_inv_kernel_ι]
  exact tateCohomologyNegOneIsoKerNorm_hom_subtype A

/-- **Naturality of the degree-`(-1)` kernel bridge along a general `φ : A ⟶ B`.**
The homology map `Ĥ⁻¹(φ)` intertwines the kernel bridges `kernelBridgeNegOne`
with the `kernel.map` of the norm-naturality square
`normCoinvariantsToInvariants_naturality φ`.  Proved by cancelling the kernel
mono and chaining `kernelBridgeNegOne_hom_ι`, `tateNegOneToH0_naturality`, and
`groupHomology.map_id_comp_H0Iso_hom`. -/
-- blueprint.tex profinite-cohom:deflation (deg -1 kernel bridge, general naturality)
lemma kernelBridgeNegOne_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (tateCohomologyFunctor (-1)).map φ ≫ (kernelBridgeNegOne B).hom
      = (kernelBridgeNegOne A).hom
        ≫ kernel.map (normCoinvariantsToInvariants A) (normCoinvariantsToInvariants B)
            ((Rep.coinvariantsFunctor k G).map φ) ((Rep.invariantsFunctor k G).map φ)
            (normCoinvariantsToInvariants_naturality φ).symm := by
  refine (cancel_mono (kernel.ι (normCoinvariantsToInvariants B))).1 ?_
  simp only [Category.assoc]
  rw [kernel.lift_ι, kernelBridgeNegOne_hom_ι B, kernelBridgeNegOne_hom_ι_assoc A,
    reassoc_of% (TateCohomology.tateNegOneToH0_naturality φ),
    groupHomology.map_id_comp_H0Iso_hom]

end KernelBridgeNaturality

section Column

variable {T : ShortComplex (Rep k G)}

/-- The objectwise kernel presentation `(normSnakeInput hT).L₀.X₁ ≅ kernel N_{X₁}`
via `π₁` preserving kernels (the `X₁` analogue of `normSnakeL₀X₃Iso`). -/
@[implicit_reducible]
noncomputable def normSnakeL₀X₁Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₀.X₁ ≅ kernel (normCoinvariantsToInvariants.{u, u} T.X₁) :=
  PreservesKernel.iso ShortComplex.π₁ (normVert T)

-- `normSnakeL₀X₂Iso` (the `X₂` analogue of `normSnakeL₀X₃Iso`) is defined upstream
-- in `ContinuousCohomology.NormSnake` and imported here.

/-- The `L₀`-row `X_i` component of the column `f₀` at object `T.X_i`: the kernel
bridge `Ĥ⁻¹(G, X_i) ≅ kernel N_{X_i}` composed with the inverse kernel
presentation `(kernel N_{X_i} ≅ (kernel normVert).X_i)`. -/
noncomputable def normSnakeInputHomL₀τ₁ (hT : T.ShortExact) :
    (tateCohomologyFunctor (-1)).obj T.X₁ ⟶ (normSnakeInput hT).L₀.X₁ :=
  (kernelBridgeNegOne T.X₁).hom ≫ (normSnakeL₀X₁Iso hT).inv

noncomputable def normSnakeInputHomL₀τ₂ (hT : T.ShortExact) :
    (tateCohomologyFunctor (-1)).obj T.X₂ ⟶ (normSnakeInput hT).L₀.X₂ :=
  (kernelBridgeNegOne T.X₂).hom ≫ (normSnakeL₀X₂Iso hT).inv

noncomputable def normSnakeInputHomL₀τ₃ (hT : T.ShortExact) :
    (tateCohomologyFunctor (-1)).obj T.X₃ ⟶ (normSnakeInput hT).L₀.X₃ :=
  (kernelBridgeNegOne T.X₃).hom ≫ (normSnakeL₀X₃Iso hT).inv

/-- The `X₁` presentation iso composed with the kernel inclusion is the
`τ₁`-component of the snake `v₀₁ = kernel.ι (normVert T)`, i.e.
`kernelComparison_comp_ι`. -/
lemma normSnakeL₀X₁Iso_hom_ι (hT : T.ShortExact) :
    (normSnakeL₀X₁Iso hT).hom ≫ kernel.ι (normCoinvariantsToInvariants T.X₁)
      = ((normSnakeInput hT).v₀₁).τ₁ := by
  rw [normSnakeL₀X₁Iso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (normVert T) ShortComplex.π₁

lemma normSnakeL₀X₂Iso_hom_ι (hT : T.ShortExact) :
    (normSnakeL₀X₂Iso hT).hom ≫ kernel.ι (normCoinvariantsToInvariants T.X₂)
      = ((normSnakeInput hT).v₀₁).τ₂ := by
  rw [normSnakeL₀X₂Iso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (normVert T) ShortComplex.π₂

lemma normSnakeL₀X₃Iso_hom_ι (hT : T.ShortExact) :
    (normSnakeL₀X₃Iso hT).hom ≫ kernel.ι (normCoinvariantsToInvariants T.X₃)
      = ((normSnakeInput hT).v₀₁).τ₃ := by
  rw [normSnakeL₀X₃Iso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (normVert T) ShortComplex.π₃

/-- **Kernel-row internal `f` vs. objectwise `kernel.map` (X₁ → X₂).** The `L₀.f`
map of `normSnakeInput`, conjugated by the objectwise kernel presentations, is the
`kernel.map` of the norm-naturality square at `T.f`. -/
lemma normSnakeInput_L₀_f_conj (hT : T.ShortExact) :
    (normSnakeL₀X₁Iso hT).inv ≫ (normSnakeInput hT).L₀.f ≫ (normSnakeL₀X₂Iso hT).hom
      = kernel.map (normCoinvariantsToInvariants T.X₁) (normCoinvariantsToInvariants T.X₂)
          ((Rep.coinvariantsFunctor k G).map T.f) ((Rep.invariantsFunctor k G).map T.f)
          (normCoinvariantsToInvariants_naturality T.f).symm := by
  refine (cancel_mono (kernel.ι (normCoinvariantsToInvariants T.X₂))).1 ?_
  simp only [Category.assoc, normSnakeL₀X₂Iso_hom_ι, kernel.lift_ι]
  rw [show (normSnakeInput hT).L₀.f ≫ ((normSnakeInput hT).v₀₁).τ₂
      = ((normSnakeInput hT).v₀₁).τ₁ ≫ (normSnakeInput hT).L₁.f from
        ((normSnakeInput hT).v₀₁).comm₁₂.symm]
  simp only [← normSnakeL₀X₁Iso_hom_ι, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- **Kernel-row internal `f` vs. objectwise `kernel.map` (X₂ → X₃).** -/
lemma normSnakeInput_L₀_g_conj (hT : T.ShortExact) :
    (normSnakeL₀X₂Iso hT).inv ≫ (normSnakeInput hT).L₀.g ≫ (normSnakeL₀X₃Iso hT).hom
      = kernel.map (normCoinvariantsToInvariants T.X₂) (normCoinvariantsToInvariants T.X₃)
          ((Rep.coinvariantsFunctor k G).map T.g) ((Rep.invariantsFunctor k G).map T.g)
          (normCoinvariantsToInvariants_naturality T.g).symm := by
  refine (cancel_mono (kernel.ι (normCoinvariantsToInvariants T.X₃))).1 ?_
  simp only [Category.assoc, normSnakeL₀X₃Iso_hom_ι, kernel.lift_ι]
  rw [show (normSnakeInput hT).L₀.g ≫ ((normSnakeInput hT).v₀₁).τ₃
      = ((normSnakeInput hT).v₀₁).τ₂ ≫ (normSnakeInput hT).L₁.g from
        ((normSnakeInput hT).v₀₁).comm₂₃.symm]
  simp only [← normSnakeL₀X₂Iso_hom_ι, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

-- The two naturality squares unfold the norm snake-input projections and chain
-- `kernelBridgeNegOne_naturality` with the objectwise `kernel.map` identities,
-- which is heartbeat-intensive.
-- Marker kept: without it the `simp only [Category.assoc, Iso.inv_hom_id, ...]` step of
-- `comm₁₂`/`comm₂₃` fails with "`simp` made no progress".
set_option backward.isDefEq.respectTransparency false in
/-- **Snake-input column `f₀` (homology at `-1` → kernel `N` row).** The first
column of the `(-1,0)` Tate → norm-complex snake-input morphism `φ`.  Each `τ`
component is the kernel bridge `Ĥ⁻¹ ≅ kernel N` composed with the objectwise
kernel presentation; the two naturality squares combine
`kernelBridgeNegOne_naturality` with `normSnakeInput_L₀_f_conj` /
`normSnakeInput_L₀_g_conj`. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake column f₀ : Ĥ⁻¹ → kernel N)
noncomputable def normSnakeInputHomL₀ (hT : T.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)).L₀ ⟶
      (normSnakeInput hT).L₀ where
  τ₁ := normSnakeInputHomL₀τ₁ hT
  τ₂ := normSnakeInputHomL₀τ₂ hT
  τ₃ := normSnakeInputHomL₀τ₃ hT
  comm₁₂ := by
    dsimp only [normSnakeInputHomL₀τ₁, normSnakeInputHomL₀τ₂]
    rw [← cancel_mono (normSnakeL₀X₂Iso hT).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [normSnakeInput_L₀_f_conj hT]
    exact (kernelBridgeNegOne_naturality T.f).symm
  comm₂₃ := by
    dsimp only [normSnakeInputHomL₀τ₂, normSnakeInputHomL₀τ₃]
    rw [← cancel_mono (normSnakeL₀X₃Iso hT).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [normSnakeInput_L₀_g_conj hT]
    exact (kernelBridgeNegOne_naturality T.g).symm

/-- **Component identity for `f₀.τ₃`** (consumed by the `(-1,0)` assembly): the
third component of the column `f₀` is the kernel bridge composed with the
inverse objectwise kernel presentation `normSnakeL₀X₃Iso`. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake column f₀, τ₃ identity)
theorem normSnakeInputHomL₀_τ₃ (hT : T.ShortExact) :
    (normSnakeInputHomL₀ hT).τ₃
      = (kernelBridgeNegOne T.X₃).hom ≫ (normSnakeL₀X₃Iso hT).inv := by
  dsimp only [normSnakeInputHomL₀, normSnakeInputHomL₀τ₃]

end Column

end ContinuousCohomology
