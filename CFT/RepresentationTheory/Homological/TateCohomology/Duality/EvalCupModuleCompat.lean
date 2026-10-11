/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPrimeToPTorsion


/-!
# Part 10: evaluation-cup module compatibility for the quotient map `q`

This module carries Step 1 of the `dual-5-1-2-4` capstone (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, `\label{prop:profinite-cup-compat}`
functoriality in the module variable): the purely algebraic (levelwise, in
`Rep ℤ G`) compatibility of the **evaluation pairing** `Hom(-,C) ⊗ (-) ⟶ C` with
the quotient map `q : A ⟶ A ⧸ T_{p'}`.

Because `Hom(-,C)` is contravariant, the square is *mixed*: the pushforward of
`q` on the `A`-factor (into `Hom(A/T',C) ⊗ (A/T') --eval'--> C`) equals the
pullback `q* = qStar` on the Hom-factor (into `Hom(A,C) ⊗ A --eval--> C`).  On a
pure tensor `φ ⊗ₜ a` both composites send it to `φ (q a)`.

## Main declarations (namespace `TateCohomology`)

* `TateCohomology.precompHomRep_eq_pre` — the contravariant pullback
  `precompHomRep φ C` coincides with the monoidal-closed precomposition
  `(MonoidalClosed.pre φ).app C`.  This is the bridge that lets the custom
  `Hom(-,C)`-in-the-first-variable map `qStar` be handled by Mathlib's
  `evalPairing_pre` naturality.
* `TateCohomology.evalPairing_qStar_compat` — the eval-cup compatibility square for
  `q`: `(𝟙 ⊗ q) ≫ eval_{A/T'} = (q* ⊗ 𝟙) ≫ eval_A`.  This is the algebraic
  `hcompat` consumed by `dual-5-1-2-4-2` when it instantiates
  `profiniteCup_compat_naturality`.

## Reuse

`evalPairing` and its `MonoidalClosed.pre`-naturality `evalPairing_pre` live in
`CFT/Cup/TateAssocShiftRight.lean` (`cup:delta-both-tate`(b)); `qStar`,
`quotientMap` and `precompHomRep` live in
`CFT/Duality/HomRepPrimeToPTorsion.lean` (`dual:abstract` Step 3).  The
compatibility square is a direct corollary of `evalPairing_pre` once `qStar` is
identified with `(pre q).app C` (that is `precompHomRep_eq_pre`), so no
element-level reasoning against the documented `Module ℤ` diamond on
`↑((Rep.ihom A).obj C)` is needed for the square itself.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TateCohomology

universe u

section Pre

variable {k : Type u} [CommRing k] {G : Type} [Group G]

/-- **The contravariant pullback `precompHomRep φ C` is the monoidal-closed
precomposition `(MonoidalClosed.pre φ).app C`.**  Both are the map
`Hom(B,C) ⟶ Hom(A,C)`, `f ↦ f ∘ φ`, induced by `φ : A ⟶ B`; `precompHomRep` builds
it by hand via `LinearMap.llcomp.flip`, while `pre` builds it through the
tensor–hom adjunction.  Proved by taking adjoint transposes
(`MonoidalClosed.uncurry_injective`): both uncurries are `φ ▷ _ ≫ ev`, checked
on pure tensors `a ⊗ₜ f ↦ f (φ a)` over a general base ring `k` (so the
`Module ℤ`-linear diamond on `↑((Rep.ihom A).obj C)` does not arise). -/
-- blueprint.tex dual:abstract (ii) Step 3 (`precompHomRep = MonoidalClosed.pre` on `Hom(-,C)`)
theorem precompHomRep_eq_pre {A B : Rep k G} (φ : A ⟶ B) (C : Rep k G) :
    precompHomRep φ C = (MonoidalClosed.pre φ).app C := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [precompHomRep_hom_toLinearMap]
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  -- The value of `(pre φ).app C` on `f` at `x`: the eval square
  -- `A ◁ (pre φ).app C ≫ ev = φ ▷ _ ≫ ev`, read off at `x ⊗ₜ f`.
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev φ C
  have hval := ConcreteCategory.congr_hom key
    (x ⊗ₜ[k] (show ((ihom B).obj C).V from f))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at hval
  -- LHS is `((llcomp).flip φ.hom) f x = f (φ x)`; both sides are `f (φ x)`.
  simp only [LinearMap.flip_apply, LinearMap.llcomp_apply]
  exact hval.symm

end Pre

section Compat

variable {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **Evaluation-cup compatibility for the quotient map `q`** (blueprint
`prop:profinite-cup-compat` functoriality in the module variable; `dual:abstract`
Step 3).  The two composites `Hom(A/T',C) ⊗ A ⟶ C` agree:

    (𝟙 ⊗ q) ≫ eval_{A/T'}  =  (q* ⊗ 𝟙) ≫ eval_A .

The left leg pushes `q` forward on the `A`-factor into
`Hom(A/T',C) ⊗ (A/T') --eval'--> C`; the right leg pulls `q* = qStar` back on the
Hom-factor into `Hom(A,C) ⊗ A --eval--> C`.  On a pure tensor `φ ⊗ₜ a` both send
it to `φ (q a)`.  This mixed-variance square is the algebraic hypothesis
`hcompat` that feeds `profiniteCup_compat_naturality` in `dual-5-1-2-4-2`.

Proved from Mathlib's `evalPairing_pre` (naturality of the evaluation pairing
along `MonoidalClosed.pre`) with `h := quotientMap p hp A`, after identifying
`qStar p hp A C = (MonoidalClosed.pre (quotientMap p hp A)).app C` via
`precompHomRep_eq_pre`. -/
-- blueprint.tex prop:profinite-cup-compat / dual:abstract (ii) Step 3
-- (eval-cup functoriality in the module variable, for q)
theorem evalPairing_qStar_compat :
    MonoidalCategory.tensorHom (𝟙 (homRep (quotientByPrimeToPTorsion p hp A) C))
          (quotientMap p hp A)
        ≫ groupCohomology.evalPairing (quotientByPrimeToPTorsion p hp A) C
      = MonoidalCategory.tensorHom (qStar p hp A C) (𝟙 A)
          ≫ groupCohomology.evalPairing A C := by
  have h := groupCohomology.evalPairing_pre (X := A) (Y := quotientByPrimeToPTorsion p hp A)
    C (quotientMap p hp A)
  rw [qStar, precompHomRep_eq_pre]
  exact h

end Compat

end TateCohomology
