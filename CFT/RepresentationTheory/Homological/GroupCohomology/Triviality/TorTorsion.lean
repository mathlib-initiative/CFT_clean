/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree


/-!
# Triviality: `Tor₁^ℤ(-, B)` is a torsion abelian group (elementary kernel form)

This module isolates the pure linear-algebra heart of
`triviality:hom-tensor-helpers`(4) (`blueprint.tex`): the error term
`T(A,B) = ker(R ⊗ B → F ⊗ B) = Tor₁^ℤ(A, B)` is a **torsion** abelian group.

The blueprint permits a `Tor`-free elementary argument via the kernel
presentation `T(A,B) ⊆ R ⊗ B`. Abstracting away the `Rep` category, the content
is:

> **Lemma.** Let `ι : R →ₗ[ℤ] F` be an injective `ℤ`-linear map of *free*
> `ℤ`-modules and let `B` be any abelian group. Then every element of
> `ker(ι ⊗ 1_B : R ⊗ B → F ⊗ B)` has finite order.

Indeed `ker(ι ⊗ 1_B) = Tor₁^ℤ(coker ι, B)`, and `Tor₁^ℤ(-, B)` is always
torsion. The elementary proof: an element `x` of the kernel is a finite sum of
simple tensors, so it lives in `R₀ ⊗ B` for a finitely generated free submodule
`R₀ ⊆ R`; enlarging the target to a finitely generated free direct summand
`F₀ ⊆ F` containing `ι(R₀)`, Smith normal form
(`Submodule.smithNormalForm` / `Basis` over the PID `ℤ`) diagonalises
`ι₀ : R₀ → F₀` as `diag(d₁, …, d_m)` with all `dᵢ ≠ 0` (injectivity). Under the
induced coordinate isomorphisms `R₀ ⊗ B ≅ ⊕ᵢ B` and `F₀ ⊗ B ≅ ⊕ⱼ B`, the
condition `(ι₀ ⊗ 1) x = 0` reads `dᵢ • bᵢ = 0` for each coordinate `bᵢ` of `x`,
so `N := ∏ᵢ dᵢ` (nonzero) annihilates `x`.

The `Rep`-level statement `groupCohomology.isTorsion_presTor` is deduced from
this lemma in `CFT/Triviality/HomTensorTor.lean` (task `triviality-6-4-2-2-2`).

## Reuse

* `Submodule.smithNormalForm` / `Basis.smith*` and the free-module PID API
  (`Mathlib/LinearAlgebra/FreeModule/PID.lean`);
* `groupCohomology.free_submodule_of_free` (`triviality:submodule-free`) for the
  freeness of intermediate submodules;
* `TensorProduct.map`, `TensorProduct.directSum` and friends
  (`Mathlib/LinearAlgebra/TensorProduct`).
-/

@[expose] public section

namespace groupCohomology

open scoped TensorProduct

/-- **Module-`ℤ`-explicit variant of `isTorsion_ker_rTensor`**
(`triviality:hom-tensor-helpers`(4)).

Same statement as `isTorsion_ker_rTensor`, but with the `ℤ`-module structures on
`R`, `F`, `B` supplied as *explicit* `[Module ℤ _]` instances rather than forced
to be the canonical `AddCommGroup.toIntModule`. This is the form that applies
verbatim to the fork's `Rep` carriers, whose bundled `hV2 : Module ℤ V` field is
not definitionally `AddCommGroup.toIntModule`; see task
`triviality-6-4-2-2-2-1`.

All `•` in the statement are `zsmul` (`AddCommGroup`-derived), hence independent
of the ambient `Module ℤ` instance, which is what lets the localization step and
the conclusion agree even though `TensorProduct.instModule` on `R ⊗[ℤ] B` need
not be defeq to `AddCommGroup.toIntModule` here. -/
-- Long proof (≈60 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes, but *half* of what `port-source` carried was not: the file had
--   two near-identical copies of this localization argument, this one and `isTorsion_ker_rTensor`.
--   The port keeps both statements and derives the second from this one (it is the special case
--   where instance search supplies the `Module ℤ` structures), which removed ~70 duplicated lines.
-- * A general lemma to extract, or a construction to fix? The remaining body is a single chain
--   with no reusable middle: rationalize (`ℚ ⊗[ℤ] -`, `flat`, 8 lines), transport `ι` through the
--   localization (`IsLocalizedModule.map`, 6 lines), the naturality square `hcompose` (7 lines),
--   and the descent `IsLocalizedModule.eq_zero_iff` + sign bookkeeping (12 lines). Each piece is
--   stated in Mathlib's own vocabulary already; extracting any of them would create a private
--   lemma with the same hypothesis block and one user.
-- * Suboptimal or circular strategy? The docstring's alternative — Smith normal form on a f.g.
--   free subobject — is strictly longer (it needs the finite-support reduction and two basis
--   transports); the flatness/localization route is the short one. Nothing here is proved from
--   the theorem it serves.
-- blueprint.tex triviality:hom-tensor-helpers (4) (Tor₁(-,B) torsion, module-ℤ-explicit)
theorem isTorsion_ker_rTensor' {R F : Type} [AddCommGroup R] [AddCommGroup F]
    [Module ℤ R] [Module ℤ F] [Module.Free ℤ R] [Module.Free ℤ F]
    (ι : R →ₗ[ℤ] F) (hι : Function.Injective ι)
    (B : Type) [AddCommGroup B] [Module ℤ B] (x : R ⊗[ℤ] B)
    (hx : TensorProduct.map ι (LinearMap.id) x = 0) :
    ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0 := by
  classical
  -- Pin `TensorProduct.instModule` as *the* `Module ℤ (R ⊗[ℤ] B)` throughout the
  -- body, so the localization instances and naturality square use it consistently
  -- (with non-canonical `Module ℤ R/B` it is not defeq to `AddCommGroup.toIntModule`).
  let : Module ℤ (R ⊗[ℤ] B) := TensorProduct.instModule
  have flat : ∀ (M : Type) [AddCommGroup M] [Module ℤ M],
      Module.Flat ℤ (ℚ ⊗[ℤ] M) := by
    intro M _ _
    have : Module.IsTorsionFree ℤ (ℚ ⊗[ℤ] M) :=
      Module.IsTorsionFree.comap (algebraMap ℤ ℚ)
        (fun r hr => by
          rw [isRegular_iff_ne_zero] at hr ⊢
          exact fun h => hr (FaithfulSMul.algebraMap_injective ℤ ℚ (by simpa using h)))
        (fun r m => by rw [eq_intCast, Int.cast_smul_eq_zsmul])
    infer_instance
  have := flat F
  have := flat B
  let fR : R →ₗ[ℤ] ℚ ⊗[ℤ] R := TensorProduct.mk ℤ ℚ R 1
  let fF : F →ₗ[ℤ] ℚ ⊗[ℤ] F := TensorProduct.mk ℤ ℚ F 1
  let fB : B →ₗ[ℤ] ℚ ⊗[ℤ] B := TensorProduct.mk ℤ ℚ B 1
  have iR : IsLocalizedModule (nonZeroDivisors ℤ) fR :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ (M := R)
  have iF : IsLocalizedModule (nonZeroDivisors ℤ) fF :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ (M := F)
  have iB : IsLocalizedModule (nonZeroDivisors ℤ) fB :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ (M := B)
  let ιS : ℚ ⊗[ℤ] R →ₗ[ℤ] ℚ ⊗[ℤ] F := IsLocalizedModule.map (nonZeroDivisors ℤ) fR fF ι
  have hιS : Function.Injective ιS :=
    IsLocalizedModule.map_injective (nonZeroDivisors ℤ) fR fF ι hι
  have hg : Function.Injective (TensorProduct.map ιS (LinearMap.id (R := ℤ) (M := ℚ ⊗[ℤ] B))) :=
    TensorProduct.map_injective_of_flat_flat ιS LinearMap.id hιS Function.injective_id
  have hcompose :
      (TensorProduct.map ιS (LinearMap.id (R := ℤ) (M := ℚ ⊗[ℤ] B))) ∘ₗ
          (TensorProduct.map fR fB)
        = (TensorProduct.map fF fB) ∘ₗ (TensorProduct.map ι LinearMap.id) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      ιS, IsLocalizedModule.map_apply]
  have key : (TensorProduct.map ιS (LinearMap.id (R := ℤ) (M := ℚ ⊗[ℤ] B)))
      (TensorProduct.map fR fB x) = 0 := by
    have h := LinearMap.congr_fun hcompose x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at h
    exact h
  have hx0 : TensorProduct.map fR fB x = 0 := hg (by rw [key, map_zero])
  obtain ⟨s', hs'⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.map fR fB)).mp hx0
  refine ⟨(s' : ℤ).natAbs, ?_, ?_⟩
  · rw [Int.natAbs_pos]; exact nonZeroDivisors.coe_ne_zero s'
  · -- `hs'` uses `TensorProduct.instModule`; the goal's `•` may be
    -- `AddCommGroup.toIntModule` (= `zsmul`). Bridge via `Int.cast_smul_eq_zsmul`
    -- so the two `Module ℤ (R ⊗[ℤ] B)` instances agree.
    have hd : (s' : ℤ) • x = 0 := by
      rw [← Int.cast_smul_eq_zsmul ℤ (s' : ℤ) x, Int.cast_id]; exact hs'
    calc ((s' : ℤ).natAbs : ℤ) • x
        = (s' : ℤ).sign • ((s' : ℤ) • x) := by
            rw [smul_smul]; congr 1; exact (Int.sign_mul_self_eq_natAbs _).symm
      _ = 0 := by rw [hd]; exact smul_zero ((s' : ℤ).sign)

/-- **`Tor₁^ℤ(-, B)` is torsion, elementary kernel form**
(`triviality:hom-tensor-helpers`(4)).

For an injective `ℤ`-linear map `ι : R →ₗ[ℤ] F` of free `ℤ`-modules and any
abelian group `B`, every element `x` of `ker(ι ⊗ 1_B)` has finite order: there
is `n > 0` with `n • x = 0`. This is the `Rep`-free heart of
`groupCohomology.isTorsion_presTor`. -/
-- blueprint.tex triviality:hom-tensor-helpers (4) (Tor₁(-,B) torsion, kernel form)
theorem isTorsion_ker_rTensor {R F : Type} [AddCommGroup R] [AddCommGroup F]
    [Module.Free ℤ R] [Module.Free ℤ F] (ι : R →ₗ[ℤ] F) (hι : Function.Injective ι)
    (B : Type) [AddCommGroup B] (x : R ⊗[ℤ] B)
    (hx : TensorProduct.map ι (LinearMap.id) x = 0) :
    ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0 :=
  -- Deduplicated in the port (2 × ~70-line copies of one localization argument): this is the
  -- special case of `isTorsion_ker_rTensor'` in which the `Module ℤ` structures are the
  -- canonical `AddCommGroup.toIntModule` ones that instance search finds here.
  isTorsion_ker_rTensor' ι hι B x hx

end groupCohomology
