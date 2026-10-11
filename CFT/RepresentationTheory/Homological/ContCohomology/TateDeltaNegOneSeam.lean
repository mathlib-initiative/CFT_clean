/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNormSnakeInputHom


/-!
# The final `-1 → 0` Tate-δ norm seam lemma

For a finite group `G` and a short exact sequence `T` of `Rep k G`, this module
identifies the degree-`(-1) → 0` Tate connecting map `TateCohomology.δ hT (-1)`, conjugated
through the kernel/cokernel presentations `kernelBridgeNegOne` (source, degree
`-1`) and `tateZeroCokernelIso` (target, degree `0`), with the norm-SES snake
connecting map `normSESδ hT : kernel N_{X₃} ⟶ cokernel N_{X₁}`.

The proof mirrors the degree-`0` seam culmination `tateH0ToTateZero_comp_tateδ`
(`CFT/Foundations/Tate.lean`): it applies `ShortComplex.SnakeInput.naturality_δ`
to the `(-1,0)` Tate → norm snake-input morphism `φ = tateNormSnakeInputHom hT`
and rewrites the two seam columns via the component identities
`tateNormSnakeInputHom_f₀_τ₃` and `tateNormSnakeInputHom_f₃_τ₁`.

Note on orientation: `tateZeroCokernelIso T.X₁ : cokernel N_{X₁} ≅ Ĥ⁰(G,X₁)`, so
the conjugation of `TateCohomology.δ` into `cokernel N_{X₁}` (matching the target of
`normSESδ`) uses `(tateZeroCokernelIso T.X₁).inv`, not `.hom` as the seed task
signature tentatively wrote it. The seed task permits this faithful adjustment.

This is `profinite-cohom-5-2-1-1-1-1-3-1-1-3`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
variable {T : ShortComplex (Rep k G)}

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeInputHom.lean`).
noncomputable local instance instFintypeOfFiniteTateDeltaNegOneSeam (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- The snake connecting map of the `(-1,0)` Tate snake input is the Tate connecting map
`TateCohomology.δ hT (-1)` (definitional API lemma: Mathlib's `ShortExact.δ` is the plain `def`
`(snakeInput hS i j hij).δ`, stated at `j = -1 + 1`, which has no unfolding lemma upstream). -/
theorem tateSnakeNegOneZero_δ (hT : T.ShortExact) :
    (tateSnakeNegOneZero hT).δ = TateCohomology.δ hT (-1) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex profinite-cohom:tate-les (final (-1,0) Tate-δ norm seam)
/-- **The final `-1 → 0` Tate-δ norm seam lemma.** The degree-`(-1)` Tate
connecting map `TateCohomology.δ hT (-1) : Ĥ⁻¹(G,X₃) → Ĥ⁰(G,X₁)`, conjugated through the
kernel presentation `kernelBridgeNegOne` (source) and the cokernel presentation
`tateZeroCokernelIso` (target), equals the norm-SES snake connecting map
`normSESδ hT : kernel N_{X₃} ⟶ cokernel N_{X₁}`. Proved by naturality of the
snake connecting map `δ` along the `(-1,0)` snake-input morphism
`φ = tateNormSnakeInputHom hT`. -/
theorem tateδNegOne_seam (hT : T.ShortExact) :
    (kernelBridgeNegOne T.X₃).inv ≫ TateCohomology.δ hT (-1)
        ≫ (tateZeroCokernelIso T.X₁).inv
      = normSESδ hT := by
  -- Naturality of `δ` along `φ`: `S1.δ ≫ φ.f₃.τ₁ = φ.f₀.τ₃ ≫ S2.δ`.
  have h := ShortComplex.SnakeInput.naturality_δ (tateNormSnakeInputHom hT)
  rw [tateNormSnakeInputHom_f₀_τ₃ hT, tateNormSnakeInputHom_f₃_τ₁ hT] at h
  -- The snake δ's are `TateCohomology.δ hT (-1)` and `normSnakeδ hT`.
  rw [tateSnakeNegOneZero_δ] at h
  -- Move the source kernel iso to the RHS and unfold `normSESδ`.
  rw [Iso.inv_comp_eq, normSESδ, normSnakeδ, ← cancel_mono (normSnakeL₃X₁Iso hT).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc] at h ⊢
  exact h

end ContinuousCohomology
