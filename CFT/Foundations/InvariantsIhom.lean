/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import CFT.ForMathlib.RepresentationTheory.Rep.Basic

/-!
# Invariants of the internal hom = `G`-homs

For representations `M V : Rep k G`, the internal hom
`(Rep.ihom M).obj V = Hom_k(M, V)` carries the conjugation action
`g ↦ V.ρ g ∘ₗ (-) ∘ₗ M.ρ g⁻¹` (`Representation.linHom M.ρ V.ρ`), and its
invariants — computed as `(Rep.invariantsFunctor k G).obj ((Rep.ihom M).obj V)` —
are exactly the `G`-equivariant maps `M → V`, i.e. the hom-set `M ⟶ V` in
`Rep k G`.

This packages the existing Mathlib equivalence
`Representation.linHom.invariantsEquivRepHom` as the bijection needed downstream
by the triviality lift (`triviality:p-elementary`, Step 2), where the
cohomological restriction surjection `Hom_G(A,V) ↠ Hom_G(A^G,V)` is read off from
an epimorphism `(Rep.invariantsFunctor k G).map φ` with
`φ : (Rep.ihom A).obj V ⟶ (Rep.ihom A^G).obj V`.

## Main declarations

* `CFT.Foundations.homEquivInvariantsIhom` — the bijection
  `(M ⟶ V) ≃ (Rep.invariantsFunctor k G).obj ((Rep.ihom M).obj V)`.
* `CFT.Foundations.homEquivInvariantsIhom_naturality` — precomposition
  (restriction) compatibility: the restriction map on `G`-homs corresponds to
  `(Rep.invariantsFunctor k G).map ((MonoidalClosed.pre i).app V)`.

-- blueprint.tex triviality:p-elementary (Step 2, Hom_G = invariants of internal hom)
-/

open CategoryTheory

namespace CFT.Foundations

universe u v w

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- **Invariants of the internal hom are the `G`-homs.**
For `M V : Rep k G`, the invariants of the internal hom
`(Rep.ihom M).obj V = Hom_k(M, V)` (with the conjugation action) are exactly the
`G`-equivariant maps `M → V`. This is `Representation.linHom.invariantsEquivRepHom`
repackaged as an `≃` targeting `(Rep.invariantsFunctor k G).obj ((Rep.ihom M).obj V)`.

Forward: a `G`-map `f : M ⟶ V` is `G`-invariant as an element of `Hom_k(M,V)`
(its underlying linear map). Inverse: an invariant `k`-linear map is automatically
`G`-equivariant, hence packages as a `Rep` morphism.
-- blueprint.tex triviality:p-elementary (Step 2, Hom_G = invariants of internal hom) -/
noncomputable def homEquivInvariantsIhom (M V : Rep k G) :
    (M ⟶ V) ≃ ((Rep.invariantsFunctor k G).obj ((Rep.ihom M).obj V)) :=
  (Representation.linHom.invariantsEquivRepHom M V).symm.toEquiv

@[simp]
theorem homEquivInvariantsIhom_apply_val (M V : Rep k G) (f : M ⟶ V) :
    (homEquivInvariantsIhom M V f).val = f.hom.toLinearMap :=
  rfl

@[simp]
theorem homEquivInvariantsIhom_symm_hom (M V : Rep k G)
    (x : (Rep.invariantsFunctor k G).obj ((Rep.ihom M).obj V)) :
    ((homEquivInvariantsIhom M V).symm x).hom.toLinearMap = x.val :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Underlying-map description of `MonoidalClosed.pre i` in `Rep k G`:
precomposition with `i`. For `i : N ⟶ M` and `φ : Hom_k(M, V)`,
`(pre i).app V` sends `φ` to `φ ∘ i`.

Local copy of `CFT.Cup.Tate.pre_app_hom_apply` (which is `private` and lives
downstream of this file, so cannot be imported here); proof route identical
(uncurry both sides against the evaluation pairing). -/
private theorem pre_app_hom_apply {N M : Rep k G} (i : N ⟶ M) (V : Rep k G)
    (φ : M.V →ₗ[k] V.V) :
    ((MonoidalClosed.pre i).app V).hom.toLinearMap φ = φ ∘ₗ i.hom.toLinearMap := by
  have h : (MonoidalClosed.pre i).app V
      = Rep.ofHom ⟨LinearMap.lcomp k _ i.hom.toLinearMap, fun g ↦ by
          ext ψ x
          simp [Representation.linHom_apply, ← Rep.hom_comm_apply]⟩ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap]
    apply TensorProduct.ext'
    intro x ψ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Rep.hom_whiskerRight,
      Rep.hom_whiskerLeft, Representation.IntertwiningMap.toLinearMap_rTensor,
      Representation.IntertwiningMap.toLinearMap_lTensor]
    -- `LinearMap.rTensor_tmul` / `LinearMap.lTensor_tmul` are `rfl`, so the closing `rfl`
    -- reduces both evaluations directly; rewriting with them first no longer fires because
    -- the target carries a `Rep.ofHom` proof field that blocks `rw`'s matching.
    rfl
  rw [h]
  rfl

/-- **Restriction / precomposition compatibility of `homEquivInvariantsIhom`.**
For `i : N ⟶ M` in `Rep k G`, precomposition by `i` on `G`-homs corresponds under
`homEquivInvariantsIhom` to `(Rep.invariantsFunctor k G).map` of the internal-hom
precomposition morphism `(MonoidalClosed.pre i).app V : (Rep.ihom M).obj V ⟶
(Rep.ihom N).obj V`. Concretely, for every `f : M ⟶ V`,
`homEquivInvariantsIhom N V (i ≫ f)
  = (Rep.invariantsFunctor k G).map ((MonoidalClosed.pre i).app V)
      (homEquivInvariantsIhom M V f)`.
This turns the restriction map `Hom_G(M,V) → Hom_G(N,V)` into
`(invariantsFunctor).map φ`.
-- blueprint.tex triviality:p-elementary (Step 2, Hom_G = invariants of internal hom) -/
theorem homEquivInvariantsIhom_naturality {N M : Rep k G} (i : N ⟶ M) (V : Rep k G)
    (f : M ⟶ V) :
    homEquivInvariantsIhom N V (i ≫ f)
      = (Rep.invariantsFunctor k G).map ((MonoidalClosed.pre i).app V)
          (homEquivInvariantsIhom M V f) := by
  apply Subtype.ext
  -- Compare underlying linear maps `N.V →ₗ[k] V.V`.
  -- RHS `.val`: `invariantsFunctor.map φ` acts by `φ.hom` on the underlying map,
  -- and `φ.hom = pre i` is precomposition by `i`.
  change (homEquivInvariantsIhom N V (i ≫ f)).val
      = (((Rep.invariantsFunctor k G).map ((MonoidalClosed.pre i).app V))
          (homEquivInvariantsIhom M V f)).val
  rw [homEquivInvariantsIhom_apply_val,
    show (((Rep.invariantsFunctor k G).map ((MonoidalClosed.pre i).app V))
          (homEquivInvariantsIhom M V f)).val
        = ((MonoidalClosed.pre i).app V).hom.toLinearMap
            (homEquivInvariantsIhom M V f).val from rfl,
    homEquivInvariantsIhom_apply_val, pre_app_hom_apply]
  rfl

end CFT.Foundations
