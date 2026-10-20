/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplexGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeam


/-!
# Foundations: the negative-half relabel iso in the transport direction, and norm-seam invariance

For a group isomorphism `e : G₁ ≃* G₂` (finite groups), the negative (dual) half
of the complete standard resolution — `TateCohomology.dualStandardComplex k G :
CochainComplex (Rep k G) ℕ` — carries a group-relabel chain isomorphism.  The
underlying construction (all the degreewise permutation-module machinery and the
differential square) is already built in
`CFT/Foundations/DualStandardComplexGroupIso.lean` as
`relabelDualStandardComplex e : (resFunctor e).obj (dualStandardComplex k G₂) ≅
dualStandardComplex k G₁` (transport of side `G₂` to side `G₁`).

This file provides the **opposite transport direction** requested by the ambient
relabel machinery of `profinite-cohom-18-5-2-1-2-2-1-2-1-1-2-1-1`,

  `dualStandardComplexRelabelIso e :`
  `  dualStandardComplex k G₁`
  `    ≅ ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex (ComplexShape.up ℕ)).obj`
  `        (dualStandardComplex k G₂)`,

as the inverse (`.symm`) of `relabelDualStandardComplex`, together with the
degreewise `@[simp]` characterizations of its components.

It also proves the **coaugmentation (norm-seam) relabel invariance** at degree `0`
of the dual half: the coaugmentation `μ = completeCoseam k G` (the `k`-linear
transpose of the augmentation, i.e. the `G`-norm) is invariant under relabeling
the group by the bijection `e`,

  `(resFunctor e).map (completeCoseam k G₂) ≫ (resDualDiagCongr e 0).hom`
    `= completeCoseam k G₁`.

This is the negative-half half of the complete norm-seam square
`relabelCompleteSeamSquare` (`CompleteStandardComplexGroupIso.lean`); it is the
resolution-level analogue of `norm_res` (`TateGroupIso.lean`).

-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
-- blueprint.tex foundations:tate-def (Def. 1.11)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory MonoidalClosed Rep

universe u

namespace TateCohomology

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
variable [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]

attribute [local instance] Fintype.ofFinite in
/-- **The group-relabeling chain isomorphism of the negative (dual) standard
complex, in the transport direction `G₁ ≅ res (G₂)`.**  For a group isomorphism
`e : G₁ ≃* G₂`, an isomorphism of `CochainComplex (Rep k G₁) ℕ`

  `dualStandardComplex k G₁`
    `≅ (Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (dualStandardComplex k G₂)`.

Defined as the inverse of `relabelDualStandardComplex e` (which is built in
`DualStandardComplexGroupIso.lean`); no new mathematical content is introduced,
only the opposite transport direction consumed by the complete-resolution relabel
iso. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
noncomputable def dualStandardComplexRelabelIso (e : G₁ ≃* G₂) :
    dualStandardComplex k G₁ ≅
      ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj
        (dualStandardComplex k G₂) :=
  (relabelDualStandardComplex e).symm

attribute [local instance] Fintype.ofFinite in
@[simp] lemma dualStandardComplexRelabelIso_hom_f (e : G₁ ≃* G₂) (n : ℕ) :
    (dualStandardComplexRelabelIso (k := k) e).hom.f n = (resDualDiagCongr e n).inv := by
  simp only [dualStandardComplexRelabelIso, Iso.symm_hom, relabelDualStandardComplex,
    asIso_inv, HomologicalComplex.Hom.inv_f_apply]
  dsimp only [relabelDualStandardComplexHom]
  exact IsIso.inv_eq_of_hom_inv_id (resDualDiagCongr e n).hom_inv_id

attribute [local instance] Fintype.ofFinite in
@[simp] lemma dualStandardComplexRelabelIso_inv_f (e : G₁ ≃* G₂) (n : ℕ) :
    (dualStandardComplexRelabelIso (k := k) e).inv.f n = (resDualDiagCongr e n).hom := rfl

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **The coaugmentation `μ`, on `1`, is the dual of the norm element.**  The
coaugmentation `completeCoseam k G : k ⟶ Hom_k(X₀, k)` sends `1 ∈ k` to the image
under the self-duality `Rep.ofMulActionDualIso` of the **norm element**
`∑_{d : Fin 1 → G} single d 1 ∈ k[G¹]`.  This is the underlying content of the
seam being the `G`-norm.

Extracted (unchanged) from the inline computation in
`CFT/Cup/DiagonalDifferentialSeam.lean`, re-derived here at the Foundations level
to avoid importing the `groupCohomology` layer.

blueprint.tex `foundations:tate-def` (Def. 1.11), the `G`-norm. -/
lemma completeCoseam_one_eq (k : Type u) [CommRing k] (G : Type u) [Group G]
    [Finite G] [DecidableEq G] :
    (completeCoseam k G).hom (1 : k)
      = (Rep.ofMulActionDualIso (k := k) (H := G) (Fin (0 + 1) → G)).hom.hom
          (∑ d : (Fin (0 + 1) → G), MonoidAlgebra.single d (1 : k)) := by
  classical
  apply (MonoidAlgebra.basis (Fin (0 + 1) → G) k).ext
  intro e
  rw [Rep.ofMulActionDualIso_hom_hom_apply]
  -- LHS: `μ(1)` evaluated at the basis vector `single e 1` is `ε(single e 1) = 1`.
  change ((TensorProduct.curry (completeSeamTensor k G).hom.toLinearMap).flip (1 : k))
      (MonoidAlgebra.single e (1 : k)) = _
  rw [LinearMap.flip_apply, TensorProduct.curry_apply]
  change (completeSeamTensor k G) (TensorProduct.tmul k (MonoidAlgebra.single e (1 : k)) (1 : k))
      = (MonoidAlgebra.basis (Fin (0 + 1) → G) k).toDual
          (∑ d : (Fin (0 + 1) → G), MonoidAlgebra.single d (1 : k))
          (MonoidAlgebra.single e (1 : k))
  rw [completeSeamTensor, Rep.comp_apply]
  change (completeAugmentation k G) (MonoidAlgebra.single e (1 : k)) • (1 : k) = _
  have h1 : (completeAugmentation k G) (MonoidAlgebra.single e (1 : k)) = (1 : k) := by
    simp only [completeAugmentation]
    change (Finsupp.linearCombination k (fun _ => (1 : k)))
      ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single e (1 : k))) = 1
    simp [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  rw [h1, smul_eq_mul, mul_one]
  -- RHS: `toDual(∑_d single d 1)` at `single e 1` is `∑_d [d = e] = 1`.
  have hcoord : ∀ d : Fin (0 + 1) → G,
      (MonoidAlgebra.basis (Fin (0 + 1) → G) k).toDual
          (MonoidAlgebra.single d (1 : k)) (MonoidAlgebra.single e (1 : k))
        = if d = e then (1 : k) else 0 := by
    intro d
    change (MonoidAlgebra.basis (Fin (0 + 1) → G) k).toDual
        (MonoidAlgebra.basis (Fin (0 + 1) → G) k d)
        (MonoidAlgebra.basis (Fin (0 + 1) → G) k e) = if d = e then (1 : k) else 0
    rw [Module.Basis.toDual_apply]
  simp only [map_sum, LinearMap.sum_apply, hcoord, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G₁] [DecidableEq G₂] in
attribute [local instance] Fintype.ofFinite in
/-- **`resDiagCongr` carries the degree-`0` norm element to the norm element.**
The positive-half degree-`0` reindexing `resDiagCongr e 1` sends the `G₂`-norm
element `∑_{d : Fin 1 → G₂} single d 1` to the `G₁`-norm element
`∑_{d : Fin 1 → G₁} single d 1`.  This is `norm_res` at the resolution level:
reindexing a full sum over the group along the bijection `e.symm` leaves it
unchanged. -/
lemma resDiagCongr_one_norm (e : G₁ ≃* G₂) :
    (resDiagCongr e (0 + 1)).hom.hom
        (∑ d : (Fin (0 + 1) → G₂), MonoidAlgebra.single d (1 : k))
      = ∑ d : (Fin (0 + 1) → G₁), MonoidAlgebra.single d (1 : k) := by
  rw [map_sum]
  refine Fintype.sum_equiv (relabelPi e (0 + 1))
    (fun d => (resDiagCongr e (0 + 1)).hom.hom (MonoidAlgebra.single d (1 : k)))
    (fun d => MonoidAlgebra.single d (1 : k)) ?_
  intro d
  rw [resDiagCongr_hom_single]

attribute [local instance] Fintype.ofFinite in
/-- **Coaugmentation (norm-seam) relabel invariance at degree `0` of the dual
half.**  For a group isomorphism `e : G₁ ≃* G₂`, the coaugmentation
`μ = completeCoseam k G` (the `G`-norm, `k`-linear transpose of the augmentation)
is invariant under relabeling the group by `e`:

  `(resFunctor e).map (completeCoseam k G₂) ≫ (resDualDiagCongr e 0).hom`
    `= completeCoseam k G₁`.

Here `(resFunctor e).obj (trivial k G₂ k) = trivial k G₁ k` (definitionally), and
`resDualDiagCongr e 0 : res((dualStandardComplex k G₂).X 0) ≅ (dualStandardComplex
k G₁).X 0` is the degree-`0` negative-half relabel.  This is the negative-half
piece of the complete norm-seam square; it is `norm_res` transported to the dual
resolution level.

Proof: reduce degreewise to value at `1 ∈ k`, then restate (defeq) with
`dualStandardComplex_xIso.hom = ofMulActionDualIso.inv` and
`.inv = ofMulActionDualIso.hom` so `completeCoseam 1 = ofMulActionDualIso.hom (norm)`
cancels the self-duality, leaving the bijective reindexing of the norm element
(`resDiagCongr_one_norm`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
theorem completeCoseam_res (e : G₁ ≃* G₂) :
    (Rep.resFunctor e.toMonoidHom).map (completeCoseam k G₂) ≫ (resDualDiagCongr e 0).hom
      = completeCoseam k G₁ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine LinearMap.ext_ring ?_
  -- Restate the applied goal (defeq): unfold `resDualDiagCongr.hom` as the composite
  -- `res.map (xIso₂.hom) ≫ resDiagCongr ≫ xIso₁.inv`, and use
  -- `xIso₂.hom = ofMulActionDualIso.inv`, `xIso₁.inv = ofMulActionDualIso.hom`, so both
  -- sides live in the `ihom`-form matching `completeCoseam`.
  change (Rep.ofMulActionDualIso (k := k) (H := G₁) (Fin (0 + 1) → G₁)).hom.hom
      ((resDiagCongr e (0 + 1)).hom.hom
        ((Rep.ofMulActionDualIso (k := k) (H := G₂) (Fin (0 + 1) → G₂)).inv.hom
          ((completeCoseam k G₂).hom (1 : k))))
    = (completeCoseam k G₁).hom (1 : k)
  rw [completeCoseam_one_eq, completeCoseam_one_eq, Rep.inv_hom_apply, resDiagCongr_one_norm]

end TateCohomology
