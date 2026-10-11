/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardComplexGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplexRelabelIso


/-!
# Foundations: assembled complete-resolution relabel iso

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:tate-cor-res`
(Prop. 1.20).

Final assembly of the ambient relabel machinery: for a group isomorphism
`e : G₁ ≃* G₂` (finite groups) this glues the positive-half relabel iso
`standardComplexRelabelIso e` (`StandardComplexGroupIso.lean`) and the
negative-half relabel iso `dualStandardComplexRelabelIso e`
(`DualStandardComplexRelabelIso.lean`) across the norm seam into the two-sided
chain isomorphism over `Rep k G₁`

  `completeStandardComplexRelabelIso e :`
  `  completeStandardComplex k G₁`
  `    ≅ (resFunctor e.toMonoidHom).mapHomologicalComplex (down ℤ) |>.obj`
  `        (completeStandardComplex k G₂)`.

It is defined as the inverse of the already-assembled
`relabelCompleteStandardComplex e` (which glues the two half relabel isos across
the norm seam, in the transport direction `res(G₂) ≅ G₁`, via
`relabelCompleteSeamSquare`).

## Main definitions

* `TateCohomology.completeStandardComplexRelabelIso e` — the assembled chain iso
  in the requested direction `G₁ ≅ res(G₂)`.

## Main results

* `completeStandardComplexRelabelIso_hom_f_ofNat` / `_negSucc`,
  `completeStandardComplexRelabelIso_inv_f_ofNat` / `_negSucc` — degreewise
  `@[simp]` characterizations of the components as the positive
  (`resDiagCongr`) resp. negative (`resDualDiagCongr`) reindexing isos.
* `completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation` — the
  augmentation covering square at degree `0`.
* `completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne` — the
  coaugmentation covering square at degree `-1`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TateCohomology

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
variable [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂]

/-- **The assembled group-relabel chain isomorphism of the complete standard
resolution**, in the direction requested by the ambient relabel machinery: an
isomorphism of `ChainComplex (Rep k G₁) ℤ`

  `completeStandardComplex k G₁
      ≅ (resFunctor e.toMonoidHom).mapHomologicalComplex (down ℤ) |>.obj
          (completeStandardComplex k G₂)`.

This is simply the inverse of `relabelCompleteStandardComplex e`, the seam-glued
assembly of the two half relabel isos. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
noncomputable def completeStandardComplexRelabelIso (e : G₁ ≃* G₂) :
    completeStandardComplex k G₁ ≅
      ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (completeStandardComplex k G₂) :=
  (relabelCompleteStandardComplex e).symm

@[simp] lemma completeStandardComplexRelabelIso_hom_f_ofNat (e : G₁ ≃* G₂) (n : ℕ) :
    (completeStandardComplexRelabelIso (k := k) e).hom.f (n : ℤ)
      = (resDiagCongr e (n + 1)).inv := by
  simp only [completeStandardComplexRelabelIso, Iso.symm_hom, relabelCompleteStandardComplex,
    asIso_inv, HomologicalComplex.Hom.inv_f_apply]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [relabelCompleteStandardComplexHom_f_ofNat]
  exact (resDiagCongr e (n + 1)).hom_inv_id

@[simp] lemma completeStandardComplexRelabelIso_hom_f_negSucc (e : G₁ ≃* G₂) (n : ℕ) :
    (completeStandardComplexRelabelIso (k := k) e).hom.f (Int.negSucc n)
      = (resDualDiagCongr e n).inv := by
  simp only [completeStandardComplexRelabelIso, Iso.symm_hom, relabelCompleteStandardComplex,
    asIso_inv, HomologicalComplex.Hom.inv_f_apply]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [relabelCompleteStandardComplexHom_f_negSucc]
  exact (resDualDiagCongr e n).hom_inv_id

@[simp] lemma completeStandardComplexRelabelIso_inv_f_ofNat (e : G₁ ≃* G₂) (n : ℕ) :
    (completeStandardComplexRelabelIso (k := k) e).inv.f (n : ℤ)
      = (resDiagCongr e (n + 1)).hom := by
  simp only [completeStandardComplexRelabelIso, Iso.symm_inv, relabelCompleteStandardComplex,
    asIso_hom]
  exact relabelCompleteStandardComplexHom_f_ofNat e n

@[simp] lemma completeStandardComplexRelabelIso_inv_f_negSucc (e : G₁ ≃* G₂) (n : ℕ) :
    (completeStandardComplexRelabelIso (k := k) e).inv.f (Int.negSucc n)
      = (resDualDiagCongr e n).hom := by
  simp only [completeStandardComplexRelabelIso, Iso.symm_inv, relabelCompleteStandardComplex,
    asIso_hom]
  exact relabelCompleteStandardComplexHom_f_negSucc e n

/-- The degree-`(-1)` component of the assembled hom, as `(resDualDiagCongr e 0).inv`. -/
@[simp] lemma completeStandardComplexRelabelIso_hom_f_negOne (e : G₁ ≃* G₂) :
    (completeStandardComplexRelabelIso (k := k) e).hom.f (-1)
      = (resDualDiagCongr e 0).inv :=
  completeStandardComplexRelabelIso_hom_f_negSucc e 0

/-- **Augmentation covering square** at degree `0`.  The degree-`0` component of
the assembled relabel iso carries the `e`-transport of the `G₂`-augmentation onto
the `G₁`-augmentation (using that restriction fixes the trivial module,
`(resFunctor e).obj (trivial k G₂ k) = trivial k G₁ k`):

  `(completeStandardComplexRelabelIso e).hom.f 0 ≫ (res e).map ε_{G₂} = ε_{G₁}`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation (e : G₁ ≃* G₂) :
    (completeStandardComplexRelabelIso (k := k) e).hom.f 0 ≫
        (Rep.resFunctor e.toMonoidHom).map (completeStandardComplex.augmentation k G₂)
      = completeStandardComplex.augmentation k G₁ := by
  change (completeStandardComplexRelabelIso (k := k) e).hom.f ((0 : ℕ) : ℤ) ≫
      (Rep.resFunctor e.toMonoidHom).map (completeAugmentation k G₂)
    = completeAugmentation k G₁
  rw [completeStandardComplexRelabelIso_hom_f_ofNat]
  -- `completeAugmentation = Rep.standardComplex.ε`, so this is the positive-half
  -- augmentation compatibility `standardComplexRelabelIso_hom_f_zero_comp_ε`.
  have h := standardComplexRelabelIso_hom_f_zero_comp_ε (k := k) e
  rw [standardComplexRelabelIso_hom_f] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- **Coaugmentation covering square** at degree `-1`.  The degree-`(-1)`
component of the assembled relabel iso carries the `G₁`-coaugmentation onto the
`e`-transport of the `G₂`-coaugmentation (using that restriction fixes the
trivial module):

  `μ_{G₁} ≫ (completeStandardComplexRelabelIso e).hom.f (-1) = (res e).map μ_{G₂}`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne (e : G₁ ≃* G₂) :
    completeStandardComplex.coaugmentation k G₁ ≫
        (completeStandardComplexRelabelIso (k := k) e).hom.f (-1)
      = (Rep.resFunctor e.toMonoidHom).map (completeStandardComplex.coaugmentation k G₂) := by
  change completeCoseam k G₁ ≫ (completeStandardComplexRelabelIso (k := k) e).hom.f (-1)
    = (Rep.resFunctor e.toMonoidHom).map (completeCoseam k G₂)
  rw [completeStandardComplexRelabelIso_hom_f_negOne]
  -- `μ_{G₁} ≫ (resDualDiagCongr e 0).inv = (res e).map μ_{G₂}`, from
  -- `(res e).map μ_{G₂} ≫ (resDualDiagCongr e 0).hom = μ_{G₁}` (`completeCoseam_res`).
  have hres := completeCoseam_res (k := k) e
  rw [Iso.comp_inv_eq]
  exact hres.symm

end TateCohomology
