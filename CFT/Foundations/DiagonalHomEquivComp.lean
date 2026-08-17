/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Rep.Iso

set_option backward.isDefEq.respectTransparency false

/-!
# Foundations: explicit generator formulas for `Rep.diagonalHomEquiv`

Mathlib's `Rep.diagonalHomEquiv` (`Mathlib.RepresentationTheory.Rep.Iso`) is
defined as `Linear.homCongr … (Rep.diagonalSuccIsoFree …) ≪≫ₗ Rep.freeLift…`,
and ships **no** computation lemmas describing its action on concrete
`Finsupp.single` generators (an older Mathlib had
`Rep.diagonalHomEquiv_apply` / `Rep.diagonalHomEquiv_symm_apply`; both were
removed upstream). The negative-degree half of the Tate/complete-standard bridge
(`foundations-10-1-3-1-1-2-1-2-2-1`, in `CompleteResolutionTateBridge.lean`)
needs to evaluate the equivalence on single basis elements to prove that the
degreewise duality isomorphism commutes with the differentials.

This module re-establishes those characterizations in the Foundations layer,
where the Tate bridge lives (Foundations must not depend on the later
`ProfiniteCohomology` part, which carries an identical copy for the homology
duality iso). They are pure characterizations of the existing Mathlib
`Rep.diagonalHomEquiv` — no added hypotheses, no `sorry`.

## Main results

* `CFT.Foundations.diagonalHomEquiv_apply` —
  `diagonalHomEquiv n f x = f.hom (single (Fin.partialProd x) 1)`.
* `CFT.Foundations.diagonalHomEquiv_symm_apply` —
  `((diagonalHomEquiv n).symm f).hom (single x 1) =
    A.ρ (x 0) (f fun i => (x i.castSucc)⁻¹ * x i.succ)`.

## Reuse

`Rep.diagonalHomEquiv`, `Rep.diagonalSuccIsoFree`, `Rep.freeLift`
(`Mathlib.RepresentationTheory.Rep.Iso`).
-/

open CategoryTheory

namespace CFT.Foundations

universe u

open scoped MonoidalCategory

variable {k G : Type u} [CommRing k] [Group G]

-- blueprint.tex foundations:tate-def (Def. 1.11) — unfolding of `Rep.diagonalSuccIsoFree`
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `Rep.diagonalSuccIsoFree` on a `Finsupp.single` generator of the free
module: `single x (single 1 1) ↦ single (Fin.partialProd x) 1`.  Auxiliary computation for
`diagonalHomEquiv_apply`. -/
private lemma diagonalSuccIsoFree_inv_hom_single (n : ℕ) (x : Fin n → G) :
    (Rep.diagonalSuccIsoFree k G n).inv.hom (Finsupp.single x (MonoidAlgebra.single 1 1))
      = MonoidAlgebra.single (Fin.partialProd x) (1 : k) := by
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv]
  simp only [Rep.μ_hom, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, Representation.linearizeTrivialIso_symm_apply, Rep.mkIso_inv,
    MonoidalCategory.tensorIso_inv, Iso.symm_inv, Functor.Monoidal.μIso_hom, Functor.mapIso_inv,
    Category.assoc, Rep.hom_comp, Rep.tensor_V, Rep.tensor_ρ, ConcreteCategory.hom_ofHom,
    Rep.hom_tensorHom, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap,
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single,
    Representation.IntertwiningMap.tensor_apply]
  erw [Representation.LinearizeMonoidal.μ_apply_single_single,
    Representation.linearizeMap_single]
  rw [one_mul]
  erw [Action.diagonalSuccIsoTensorTrivial_inv_hom_apply]
  rw [one_smul]

-- blueprint.tex foundations:tate-def (Def. 1.11) — unfolding of `Rep.diagonalSuccIsoFree`
set_option backward.isDefEq.respectTransparency false in
/-- The forward map `Rep.diagonalSuccIsoFree` on a `Finsupp.single` generator of the diagonal
module: `single x 1 ↦ single (fun i => (x i.castSucc)⁻¹ * x i.succ) (single (x 0) 1)`.
Auxiliary computation for `diagonalHomEquiv_symm_apply`.  Also reused by the
negative-degree reduce/duality injectivity proof in `TateNegModel.lean`. -/
theorem diagonalSuccIsoFree_hom_hom_single (n : ℕ) (x : Fin (n + 1) → G) :
    (Rep.diagonalSuccIsoFree k G n).hom.hom (MonoidAlgebra.single x (1 : k))
      = Finsupp.single (fun i => (x i.castSucc)⁻¹ * x i.succ) (MonoidAlgebra.single (x 0) (1 : k))
        := by
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_hom]
  simp only [Rep.mkIso_hom, Functor.mapIso_hom, Category.assoc, Rep.hom_comp, Rep.tensor_V,
    Rep.tensor_ρ, ConcreteCategory.hom_ofHom,
    Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap]
  erw [Representation.linearizeMap_single]
  erw [Action.diagonalSuccIsoTensorTrivial_hom_hom_apply]
  simp only [Iso.symm_hom, Functor.Monoidal.μIso_inv, Rep.δ_hom]
  erw [Representation.LinearizeMonoidal.δ_apply_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply,
    Representation.leftRegularTensorTrivialIsoFree_apply_single_tmul_single]
  rw [one_mul]

/-- **Forward generator formula for `Rep.diagonalHomEquiv`.** For a representation morphism
`f : k[Gⁿ⁺¹] ⟶ A` and `x : Fin n → G`,
`diagonalHomEquiv n f x = f.hom (single (Fin.partialProd x) 1)`.

Replaces the upstream `Rep.diagonalHomEquiv_apply` removed from Mathlib. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — Rep.diagonalHomEquiv generator formula
theorem diagonalHomEquiv_apply {A : Rep k G} (n : ℕ) (f : Rep.diagonal k G (n + 1) ⟶ A)
    (x : Fin n → G) :
    Rep.diagonalHomEquiv k G n A f x = f.hom (MonoidAlgebra.single (Fin.partialProd x) 1) := by
  change ((Rep.diagonalSuccIsoFree k G n).inv ≫ f).hom (Finsupp.single x (MonoidAlgebra.single 1
    1)) = _
  rw [Rep.hom_comp]
  exact congrArg f.hom (diagonalSuccIsoFree_inv_hom_single n x)

/-- **Inverse generator formula for `Rep.diagonalHomEquiv`.** For a function
`f : (Fin n → G) → A` and a basis tuple `x : Fin (n+1) → G`,
`((diagonalHomEquiv n).symm f).hom (single x 1)
  = A.ρ (x 0) (f (fun i => (x i.castSucc)⁻¹ * x i.succ))`.

Replaces the upstream `Rep.diagonalHomEquiv_symm_apply` removed from Mathlib. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — Rep.diagonalHomEquiv generator formula
theorem diagonalHomEquiv_symm_apply {A : Rep k G} (n : ℕ) (f : (Fin n → G) → A)
    (x : Fin (n + 1) → G) :
    ((Rep.diagonalHomEquiv k G n A).symm f).hom (MonoidAlgebra.single x 1)
      = A.ρ (x 0) (f fun i => (x i.castSucc)⁻¹ * x i.succ) := by
  change ((Rep.diagonalSuccIsoFree k G n).hom ≫ Rep.freeLift k G A f).hom (MonoidAlgebra.single x
    1) = _
  rw [Rep.hom_comp]
  change (Rep.freeLift k G A f).hom
    ((Rep.diagonalSuccIsoFree k G n).hom.hom (MonoidAlgebra.single x 1)) = _
  rw [diagonalSuccIsoFree_hom_hom_single]
  change (Representation.freeLift A.ρ f) _ = _
  rw [Representation.freeLift_single_single, one_smul]

/-- **Coefficient naturality of `Rep.diagonalHomEquiv`.** For `fA : A ⟶ A'` and
`g : k[Gⁿ⁺¹] ⟶ A`, transporting `g ≫ fA` through the diagonal adjunction agrees
with postcomposing the transported value of `g` with `fA` pointwise.  This is the
coefficient-module naturality of Mathlib's `Rep.diagonalHomEquiv`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — naturality of `diagonalHomEquiv`
theorem diagonalHomEquiv_comp_apply {A A' : Rep k G} (fA : A ⟶ A') (n : ℕ)
    (g : Rep.diagonal k G (n + 1) ⟶ A) (i : Fin n → G) :
    Rep.diagonalHomEquiv k G n A' (g ≫ fA) i
      = fA.hom (Rep.diagonalHomEquiv k G n A g i) := by
  simp only [Rep.diagonalHomEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

end CFT.Foundations
