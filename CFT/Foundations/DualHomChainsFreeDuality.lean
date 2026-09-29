/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteResolutionTateBridge
import CFT.Foundations.FreeTensorHomDualityNaturality

/-!
# Foundations: the degreewise Tate duality iso through the finite free tensor–Hom duality

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:shapiro` (Prop. 1.13).

The degreewise negative Tate bridge `dualHomChainsXIso B n : Hom_H((std_H n)^∨, B) ≅
(Fin n → H) →₀ B` (`CompleteResolutionTateBridge.lean`) and the finite free tensor–Hom
self-duality `freeTensorHomDualityIso B β : (B ⊗ free_H β)_H ≅ Hom_H((free_H β)^∨, B)`
(`FreeTensorHomDualityNaturality.lean`) are both "evaluate on the dual basis".  This module
records the precise compatibility: transporting `Hom_H(-, B)` along the dual of the bar/standard
component `(isoStandardComplex k H).inv.f n : std_H n ⟶ free_H (Fin n → H)`, then inverting the
tensor–Hom duality and reading off the coinvariants of the free module through Mathlib's
`Rep.coinvariantsTensorFreeLEquiv`, *is* `dualHomChainsXIso`:

* `diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual` — the self-duality of the free module
  `free_H (Fin n → H)` (`freeDualIso`, dual basis `e_{(x,h)} ↦ e_{(x,h)}^*`) transported along
  `diagonalSuccIsoFree` is the self-duality `dualStandardComplex_xIso` of the permutation module
  `k[H^{n+1}]` (dual basis `e_g ↦ e_g^*`);
* `dualHomChainsXIso_hom_eq_freeTensorHomDuality` — the compatibility above, as an equality of
  `ModuleCat k` morphisms.

This is step (3b)(ii) of the `p15-degree-one-anchor-1-4-1-4-1` route (the `K`-side generator
check); it is stated for a single finite group `H`, without any subgroup or
`Fintype.ofFinite` local instance.
-/

open CategoryTheory Opposite

universe u

namespace CFT.Foundations

open Rep

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
/-- Two elements of `H^{n+1}` agree iff they have the same first coordinate and the same
successive ratios `(g i)⁻¹ * g (i+1)` (`Fin.partialProd_left_inv`). -/
lemma eq_iff_ratios_eq (g g' : Fin (n + 1) → H) :
    g = g' ↔ (fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ)
        = (fun i : Fin n => (g' i.castSucc)⁻¹ * g' i.succ) ∧ g 0 = g' 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    rw [← Fin.partialProd_left_inv g, ← Fin.partialProd_left_inv g', h₁, h₂]

set_option maxRecDepth 4000 in
/-- **The free self-duality transported along `diagonalSuccIsoFree` is the permutation-module
self-duality.**  On the basis `e_g = single g 1` of `k[H^{n+1}]`: `diagonalSuccIsoFree` sends
`e_g ↦ e_{(ratios g, g 0)}`, `freeDualIso` sends that to the dual-basis functional
`e_{(ratios g, g 0)}^*`, and pulling back along `diagonalSuccIsoFree` gives `e_g^*`, which is
`(dualStandardComplex_xIso k H n).inv e_g`. -/
theorem diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual (n : ℕ) :
    (diagonalSuccIsoFree k H n).hom
        ≫ (freeDualIso (k := k) (G := H) (Fin n → H)).hom
        ≫ (kLinearDualFunctor k H).map (diagonalSuccIsoFree k H n).hom.op
      = (dualStandardComplex_xIso k H n).inv := by
  ext1
  refine Representation.IntertwiningMap.ext ?_
  refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
  change (ihomPrecomp (diagonalSuccIsoFree k H n).hom (Rep.trivial k H k)).hom.toLinearMap
      ((freeBasis (k := k) (G := H) (Fin n → H)).toDual
        ((diagonalSuccIsoFree k H n).hom.hom (MonoidAlgebra.single g 1)))
    = (MonoidAlgebra.basis (Fin (n + 1) → H) k).toDual (MonoidAlgebra.single g 1)
  rw [ihomPrecomp_hom, diagonalSuccIsoFree_hom_hom_single]
  refine (MonoidAlgebra.basis (Fin (n + 1) → H) k).ext fun g' => ?_
  simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [diagonalSuccIsoFree_hom_hom_single, toDual_freeBasis_single, toDual_single_single]
  simp only [eq_iff_ratios_eq g g']


omit [Fintype H] [DecidableEq H] in
/-- The inverse component of the bar/standard iso is `diagonalSuccIsoFree` itself. -/
lemma isoStandardComplex_inv_f (n : ℕ) :
    (barComplex.isoStandardComplex k H).inv.f n = (diagonalSuccIsoFree k H n).hom := rfl

/- **The transported free self-duality is the permutation-module self-duality** (the form
consumed by `dualHomChainsXIso_hom_eq_freeTensorHomDuality`):
`θ_free ≫ (isoStandardComplex.inv.f n)^∨ = diagonalSuccIsoFree⁻¹ ≫ θ_perm`. -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; `dashboard/annotations.json`, `cause:
construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must sit above
the docstring (TechDebt Part I §9 trap 1) and the seam scanner only looks three lines up, so the
long prose of the docstring is kept verbatim in the block comment above it. -/
set_option backward.isDefEq.respectTransparency false in
/-- **The transported free self-duality is the permutation-module self-duality**; the consumer and
the displayed identity are in the block comment above. -/
theorem freeDualIso_hom_comp_dual_isoStandardComplex_inv_f (n : ℕ) :
    (freeDualIso (k := k) (G := H) (Fin n → H)).hom
        ≫ (kLinearDualFunctor k H).map ((barComplex.isoStandardComplex k H).inv.f n).op
      = (diagonalSuccIsoFree k H n).inv ≫ (dualStandardComplex_xIso k H n).inv := by
  rw [isoStandardComplex_inv_f]
  exact (Iso.eq_inv_comp _).2 (diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual n)

-- Declared seam (PORT_STANDARD.md §3 rule 2; dashboard/annotations.json, `cause: construction`):
-- the proof needs our own wrapper definition(s) to unfold at default transparency; see the
-- per-definition verdicts under `dashboard/definitions/` (task port-foundations-p15-seamtags).
set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of the degreewise Tate duality equivalence: `φ ↦ x ↦ φ(θ_perm⁻¹(e_{partialProd x}))`
in Hom form, `dualHomChainsXEquiv B n φ = funOnFinite⁻¹ (freeLiftLEquiv (dSIF⁻¹ ≫ θ⁻¹ ≫ φ))`. -/
lemma dualHomChainsXEquiv_apply_eq (B : Rep k H) (n : ℕ) (φ : (dualStandardComplex k H).X n ⟶ B) :
    dualHomChainsXEquiv B n φ
      = (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm
          (Rep.freeLiftLEquiv k H (Fin n → H) B
            ((diagonalSuccIsoFree k H n).inv ≫ (dualStandardComplex_xIso k H n).inv ≫ φ)) := by
  simp only [dualHomChainsXEquiv, diagonalHomEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id]

-- The statement is the `port-source` one (PORT_STANDARD §3 rule 5: statements are fixed), and
-- the linter's suggested fix — replacing the section's `[Fintype H]` by `[Finite H]` — would
-- change it.  `Fintype H` occurs in this type only inside the `Finite H` instance argument of
-- `freeDualIso`; the repo precedent for that is a scoped suppression (Induced.lean:1283,
-- CompleteResolutionTateBridgeZero.lean:92).
set_option linter.unusedFintypeInType false in
/-- Unfolding of the inverse tensor–Hom duality followed by the coinvariants read-off:
`cTFLE (T⁻¹ ψ) = funOnFinite⁻¹ (freeLiftLEquiv (θ_free ≫ ψ))`. -/
lemma coinvariantsTensorFreeLEquiv_freeTensorHomDualityEquiv_symm (B : Rep k H) (β : Type u)
    [Finite β] [DecidableEq β]
    (ψ : (kLinearDualFunctor k H).obj (op (Rep.free k H β)) ⟶ B) :
    B.coinvariantsTensorFreeLEquiv β ((freeTensorHomDualityEquiv B β).symm ψ)
      = (Finsupp.linearEquivFunOnFinite k B β).symm
          (Rep.freeLiftLEquiv k H β B ((freeDualIso β).hom ≫ ψ)) := by
  change B.coinvariantsTensorFreeLEquiv β ((B.coinvariantsTensorFreeLEquiv β).symm
    ((Finsupp.linearEquivFunOnFinite k B β).symm
      (Rep.freeLiftLEquiv k H β B ((Linear.homCongr k (freeDualIso β) (Iso.refl B)).symm ψ)))) = _
  rw [LinearEquiv.apply_symm_apply]
  erw [Linear.homCongr_symm_apply]
  exact congrArg (fun m => (Finsupp.linearEquivFunOnFinite k B β).symm
    (Rep.freeLiftLEquiv k H β B ((freeDualIso β).hom ≫ m))) (Category.comp_id ψ)

set_option maxRecDepth 4000 in
/-- **The degreewise Tate duality iso through the finite free tensor–Hom duality.**
`dualHomChainsXIso B n : Hom_H((std_H n)^∨, B) ≅ (Fin n → H) →₀ B` equals: pull back along the
dual of the bar/standard component `(isoStandardComplex k H).inv.f n : std_H n ⟶
free_H (Fin n → H)`, invert the tensor–Hom self-duality `freeTensorHomDualityIso`, and read off
the coinvariants of the free module by `Rep.coinvariantsTensorFreeLEquiv`.  Both sides are
"evaluate on the dual basis `e_x^*`, `x : Fin n → H`". -/
theorem dualHomChainsXIso_hom_eq_freeTensorHomDuality (B : Rep k H) (n : ℕ) :
    (dualHomChainsXIso B n).hom
      = ((linearYoneda k (Rep k H)).obj B).map
            ((kLinearDualFunctor k H).map ((barComplex.isoStandardComplex k H).inv.f n).op).op
        ≫ (freeTensorHomDualityIso B (Fin n → H)).inv
        ≫ (B.coinvariantsTensorFreeLEquiv (Fin n → H)).toModuleIso.hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  change dualHomChainsXEquiv B n φ
    = B.coinvariantsTensorFreeLEquiv (Fin n → H)
        ((freeTensorHomDualityEquiv B (Fin n → H)).symm
          ((kLinearDualFunctor k H).map ((barComplex.isoStandardComplex k H).inv.f n).op ≫ φ))
  erw [dualHomChainsXEquiv_apply_eq, coinvariantsTensorFreeLEquiv_freeTensorHomDualityEquiv_symm]
  refine congrArg (fun m => (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm
    (Rep.freeLiftLEquiv k H (Fin n → H) B m)) ?_
  -- reassociate and insert the transported self-duality identity (term-mode `Category.assoc`:
  -- the `ihom`/`kLinearDualFunctor` carrier seam is definitional but blocks `rw`)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ) (freeDualIso_hom_comp_dual_isoStandardComplex_inv_f n).symm).trans
      (Category.assoc _ _ _))

end CFT.Foundations
