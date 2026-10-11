/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Coefficient naturality of the layer tensor-coefficient map

This tiny module isolates `tensorCoeff_naturality` — the coefficient naturality
of the finite-layer tensor-coefficient map `A^U ⊗ B^U ⟶ (A ⊗ B)^U` — from
`CFT/ProfiniteCup/Compat.lean` so that it is available *before* `Compat.lean` in
the import graph.

## Why this file exists (import-cycle break)

The level-`W` chain-Leibniz core `ContinuousCohomology.deflLayer_chainLeibniz_left`
(`CompatLeibnizCore.lean`) is the mathematical heart consumed by the descent
proof of `ContinuousCohomology.profiniteCup_compat_delta_fst_fg`
(`profinite-cup-8-5-2`), whose *sorry lives inside* `Compat.lean`.  To discharge
that sorry in place, `Compat.lean` must be able to `import CompatLeibnizCore`.
But `CompatLeibnizCore` previously `import`ed `Compat` for the *single* lemma
`tensorCoeff_naturality` (used by `fixedTensorPairing_sq_left`/`_right`), which
would create a cycle.  Relocating `tensorCoeff_naturality` here — it needs only
`tensorCoeff` (`CupColimit.lean`) and `fixedRepMap` (`TateFunctor.lean`), neither
of which depends on `Compat` — lets `CompatLeibnizCore` drop its `Compat` import
and lets `Compat` import `CompatLeibnizCore` instead.

The declaration keeps its original namespace (`ContinuousCohomology`) so every
existing reference resolves unchanged.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Coefficient naturality of `tensorCoeff`.** The canonical coefficient maps
`A^U ⊗ B^U ⟶ (A ⊗ B)^U` are natural in `A, B`: for `fA : A ⟶ A'`, `fB : B ⟶ B'`,
tensoring the layer coefficient maps and postcomposing `tensorCoeff A' B' U`
equals `tensorCoeff A B U` followed by the layer coefficient map of `fA ⊗ fB`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (naturality of the coeff map `A^U⊗B^U→(A⊗B)^U`)
theorem tensorCoeff_naturality (A B A' B' : Rep k G)
    (fA : A ⟶ A') (fB : B ⟶ B') (U : Subgroup G) [U.Normal] :
    MonoidalCategory.tensorHom (fixedRepMap A A' fA U) (fixedRepMap B B' fB U)
        ≫ tensorCoeff A' B' U
      = tensorCoeff A B U
        ≫ fixedRepMap (A ⊗ B) (A' ⊗ B') (MonoidalCategory.tensorHom fA fB) U := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    -- Mathlib's `IntertwiningMap.tensor_apply` does not fire on the `Rep` tensor object;
    -- state the applied form so `tensorCoeff_hom_apply_tmul` can rewrite.
    change ((tensorCoeff A' B' U).hom
        ((fixedRepMap A A' fA U).hom a ⊗ₜ[k] (fixedRepMap B B' fB U).hom b) :
          (A' ⊗ B' : Rep k G).V) =
      (fA ⊗ₘ fB).hom ((tensorCoeff A B U).hom (a ⊗ₜ[k] b) : (A ⊗ B : Rep k G).V)
    rw [tensorCoeff_hom_apply_tmul, tensorCoeff_hom_apply_tmul]
    -- `quotientToInvariantsFunctor.map f` acts as `f` on underlying vectors (Mathlib, by `rfl`).
    simp only [fixedRepMap, Rep.hom_tensorHom]
    rfl
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

end ContinuousCohomology
