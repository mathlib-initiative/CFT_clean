/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex


/-!
# Foundations: seam exactness at `k` for the complete standard resolution

blueprint.tex `foundations:tate-def` (Def. 1.11).

The `CompleteResolution` predicate requires the seam of the complete standard
resolution to be exact at the trivial module `k`: the augmentation
`ε : X₀ ⟶ k` is an epimorphism and the coaugmentation `μ : k ⟶ X₋₁` (the
`H`-norm transpose `ε^*`) is a monomorphism.  In `Rep k H`, epimorphisms and
monomorphisms are detected on the underlying `k`-modules by the forgetful
functor (`Rep.epi_iff_surjective`, `Rep.mono_iff_injective`):

* `ε : k[H¹] → k`, `∑ nᵢgᵢ ↦ ∑ nᵢ`, is surjective (send `single g r ↦ r`);
* `μ = ε^*`, `r ↦ (x ↦ ε(x)·r)`, is injective because `ε` is nonzero.

These two theorems discharge the `augmentation_epi` / `coaugmentation_mono`
fields of `completeStandardResolution` (CompleteResolutionInstances.lean).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped TensorProduct

universe u

namespace TateCohomology

open Rep

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

omit [Finite H] in
/-- **Seam exactness at `k`, part 1**: the augmentation `ε : X₀ ⟶ k` of the
complete standard resolution is an epimorphism (surjective onto `k`).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
theorem completeStandardComplex.augmentation_epi :
    Epi (completeStandardComplex.augmentation k H) := by
  rw [Rep.epi_iff_surjective]
  intro r
  refine ⟨MonoidAlgebra.single (fun _ : Fin 1 => (1 : H)) r, ?_⟩
  change (Finsupp.linearCombination k (fun _ => (1 : k)))
      ((MonoidAlgebra.coeffLinearEquiv k)
        (MonoidAlgebra.single (fun _ : Fin 1 => (1 : H)) r)) = r
  simp

omit [Finite H] in
/-- **Seam exactness at `k`, part 2**: the coaugmentation `μ : k ⟶ X₋₁` (the
`H`-norm transpose `ε^*`) of the complete standard resolution is a monomorphism
(injective).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
theorem completeStandardComplex.coaugmentation_mono :
    Mono (completeStandardComplex.coaugmentation k H) := by
  dsimp only [completeStandardComplex.coaugmentation, completeStandardComplex.X_negOne,
    dualStandardComplex_X]
  rw [Rep.mono_iff_injective]
  set x₀ : ((Rep.standardComplex k H).X 0 : Rep k H).V :=
    MonoidAlgebra.single (fun _ : Fin 1 => (1 : H)) (1 : k) with hx₀
  -- `μ.hom r` is the `k`-linear functional `x ↦ ε(x) • r`; evaluating at `x₀`
  -- (with `ε x₀ = 1`) recovers `r`, hence `μ.hom` is injective.
  let ev : ((ihom ((Rep.standardComplex k H).X 0)).obj (Rep.trivial k H k) : Rep k H).V →
      (Rep.trivial k H k).V :=
    fun φ =>
      (show ↑((Rep.standardComplex k H).X 0) →ₗ[k] ↑(Rep.trivial k H k) from φ) x₀
  have hx : ∀ r : (Rep.trivial k H k).V,
      ev ((completeCoseam k H).hom r) = r := by
    intro r
    -- `μ.hom.toLinearMap = (curry φ).flip` (definitional, via `linearHomEquiv_hom`);
    -- evaluating the flipped-curried tensor seam at `x₀ ⊗ r` gives `ε(x₀) • r = r`.
    change ((TensorProduct.curry (completeSeamTensor k H).hom.toLinearMap).flip r) x₀ = r
    rw [LinearMap.flip_apply, TensorProduct.curry_apply]
    change (completeSeamTensor k H) (TensorProduct.tmul k x₀ r) = r
    rw [completeSeamTensor, Rep.comp_apply]
    change (completeAugmentation k H) x₀ • r = r
    have h1 : (completeAugmentation k H) x₀ = (1 : k) := by
      change (Finsupp.linearCombination k (fun _ => (1 : k)))
        ((MonoidAlgebra.coeffLinearEquiv k) x₀) = 1
      rw [hx₀]
      change (Finsupp.linearCombination k fun _ => (1:k))
        (Finsupp.single (fun _ : Fin 1 => (1:H)) (1:k)) = 1
      simp
    rw [h1, one_smul]
  exact Function.LeftInverse.injective (g := ev) hx

end TateCohomology
