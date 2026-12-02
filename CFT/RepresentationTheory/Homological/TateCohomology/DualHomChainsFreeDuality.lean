/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.FreeTensorHomDualityNaturality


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

@[expose] public section

open CategoryTheory Opposite

universe u

namespace TateCohomology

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

-- measured (port-debt-foundations-dualhomchainsfreeduality-1): the load-bearing step is the
-- goal restatement after `lhom_ext'`, whose defeq check unfolds `kLinearDualFunctor.map` (Mathlib's
-- `MonoidalClosed.pre`) against `ihomPrecomp`; it overflows at the default depth and at 600,
-- compiles at 620 (bisected), kept at 700. Lemma-by-lemma restatement did not get below it.
set_option maxRecDepth 700 in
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

/-- **The transported free self-duality is the permutation-module self-duality** (the form
consumed by `dualHomChainsXIso_hom_eq_freeTensorHomDuality`):
`θ_free ≫ (isoStandardComplex.inv.f n)^∨ = diagonalSuccIsoFree⁻¹ ≫ θ_perm`. -/
theorem freeDualIso_hom_comp_dual_isoStandardComplex_inv_f (n : ℕ) :
    (freeDualIso (k := k) (G := H) (Fin n → H)).hom
        ≫ (kLinearDualFunctor k H).map ((barComplex.isoStandardComplex k H).inv.f n).op
      = (diagonalSuccIsoFree k H n).inv ≫ (dualStandardComplex_xIso k H n).inv := by
  rw [isoStandardComplex_inv_f]
  exact (Iso.eq_inv_comp _).2 (diagonalSuccIsoFree_hom_comp_freeDualIso_hom_comp_dual n)

/-- The defining composite of the degreewise Tate duality equivalence, as the `rfl`-API
unfolding point of `dualHomChainsXEquiv` (so that the consumers below never unfold the `def`;
PORT_STANDARD.md rule 2/3). -/
lemma dualHomChainsXEquiv_eq (B : Rep k H) (n : ℕ) :
    dualHomChainsXEquiv B n
      = (Linear.homCongr k (dualStandardComplex_xIso k H n) (Iso.refl B) ≪≫ₗ
          Rep.diagonalHomEquiv k H n B ≪≫ₗ
          (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm) := rfl

/-- Unfolding of the degreewise Tate duality equivalence: `φ ↦ x ↦ φ(θ_perm⁻¹(e_{partialProd x}))`
in Hom form, `dualHomChainsXEquiv B n φ = funOnFinite⁻¹ (freeLiftLEquiv (dSIF⁻¹ ≫ θ⁻¹ ≫ φ))`. -/
lemma dualHomChainsXEquiv_apply_eq (B : Rep k H) (n : ℕ) (φ : (dualStandardComplex k H).X n ⟶ B) :
    dualHomChainsXEquiv B n φ
      = (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm
          (Rep.freeLiftLEquiv k H (Fin n → H) B
            ((diagonalSuccIsoFree k H n).inv ≫ (dualStandardComplex_xIso k H n).inv ≫ φ)) := by
  rw [dualHomChainsXEquiv_eq]
  simp only [diagonalHomEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]

/-- The underlying linear map of `(dualHomChainsXIso B n).hom` is the degreewise Tate duality
equivalence `dualHomChainsXEquiv B n` (the forward twin of `dualHomChainsXIso_symm_hom_apply`). -/
lemma dualHomChainsXIso_hom_apply (B : Rep k H) (n : ℕ) (φ) :
    (ModuleCat.Hom.hom (dualHomChainsXIso B n).hom) φ = dualHomChainsXEquiv B n φ := rfl

section FiniteGroup

-- `Fintype H` enters this lemma's statement only through the `Finite H` instance argument of
-- `freeTensorHomDualityEquiv` (a proof), which `linter.unusedSectionVars` flags; the lemma is
-- stated over `Finite H` instead (TechDebt.md Part I §12, the `unusedFintypeInType` row).
variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

/-- Unfolding of the inverse tensor–Hom duality followed by the coinvariants read-off:
`cTFLE (T⁻¹ ψ) = funOnFinite⁻¹ (freeLiftLEquiv (θ_free ≫ ψ))`. -/
lemma coinvariantsTensorFreeLEquiv_freeTensorHomDualityEquiv_symm (B : Rep k H) (β : Type u)
    [Finite β] [DecidableEq β]
    (ψ : (kLinearDualFunctor k H).obj (op (Rep.free k H β)) ⟶ B) :
    B.coinvariantsTensorFreeLEquiv β ((freeTensorHomDualityEquiv B β).symm ψ)
      = (Finsupp.linearEquivFunOnFinite k B β).symm
          (Rep.freeLiftLEquiv k H β B ((freeDualIso β).hom ≫ ψ)) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ' : (ihom (Rep.free k H β)).obj (Rep.trivial k H k) ⟶ B, ψ' = ψ :=
    ⟨ψ, rfl⟩
  unfold freeTensorHomDualityEquiv
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Linear.homCongr_symm_apply, Iso.refl_inv,
    Category.comp_id]

end FiniteGroup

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
  rw [dualHomChainsXIso_hom_apply]
  obtain ⟨φ, rfl⟩ : ∃ φ' : (dualStandardComplex k H).X n ⟶ B, φ' = φ := ⟨φ, rfl⟩
  refine Eq.trans ?_ (LinearMap.congr_fun (ModuleCat.hom_comp
    (((linearYoneda k (Rep k H)).obj B).map
      ((kLinearDualFunctor k H).map ((barComplex.isoStandardComplex k H).inv.f n).op).op)
    ((freeTensorHomDualityIso B (Fin n → H)).inv
      ≫ (B.coinvariantsTensorFreeLEquiv (Fin n → H)).toModuleIso.hom)) φ).symm
  refine Eq.trans ?_ (LinearMap.congr_fun (ModuleCat.hom_comp
    (freeTensorHomDualityIso B (Fin n → H)).inv
    (B.coinvariantsTensorFreeLEquiv (Fin n → H)).toModuleIso.hom) _).symm
  simp only [LinearMap.comp_apply, linearYoneda_obj_map, freeTensorHomDualityIso,
    LinearEquiv.toModuleIso_inv, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, Quiver.Hom.unop_op]
  rw [dualHomChainsXEquiv_apply_eq]
  refine Eq.trans ?_ (coinvariantsTensorFreeLEquiv_freeTensorHomDualityEquiv_symm B _ _).symm
  rw [← Category.assoc, ← freeDualIso_hom_comp_dual_isoStandardComplex_inv_f]
  exact congrArg (fun m => (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm
    (Rep.freeLiftLEquiv k H (Fin n → H) B m)) (Category.assoc _ _ _)

end TateCohomology
