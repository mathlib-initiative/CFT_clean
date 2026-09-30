/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation
import CFT.Foundations.DiagonalHomEquivComp
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Part 7: degree-wise duality iso for the truncated Hom-complex

This module carries the *degree-wise* `k`-linear isomorphism underlying the
cohomology–homology duality of
`blueprint.tex \label{profinite-cohom:homology-duality}` (used in the proof of
`\label{profinite-cohom:deflation-chain}`).

For a finite group `G` and `A : Rep k G`, the degree-`n` term of the truncated
Hom-complex `τ_{≤-2} Hom_G(X•,A)` is
`truncHomTerm A n = Hom_{Rep k G}(negTerm k G (n+2), A)`, where
`negTerm k G (n+2) = Rep.ofMulAction k G (Fin (n+2) → G) = Rep.diagonal k G (n+2)`
is the diagonal representation on `k[G^{n+2}]`. Because `k[G^{m+1}]` is free over
`k[G]` (Mathlib's `Rep.diagonalSuccIsoFree`), the hom-adjunction gives a
`k`-linear equivalence

  `Hom_{Rep k G}(k[G^{m+1}], A) ≃ₗ[k] ((Fin m → G) → A)`

(Mathlib's `Rep.diagonalHomEquiv`). Since `G` is finite, `Fin m → G` is finite,
so a plain function `(Fin m → G) → A` is `k`-linearly identified with the finitely
supported function `(Fin m → G) →₀ A` via `Finsupp.linearEquivFunOnFinite`. With
`m = n+1` the target is exactly the degree-`(n+1)` term
`(groupHomology.inhomogeneousChains A).X (n+1) = ModuleCat.of k ((Fin (n+1) → G) →₀ A)`
of the inhomogeneous chain complex computing group homology — the degree shift by
one that realises `H_{i-1}(G,A) = H^{-i}((X•)⁺⊗A)_G`.

## Contents

* `CFT.ProfiniteCohomology.truncHomTermLEquiv` — the `k`-linear equivalence
  `(negTerm k G (n+2) ⟶ A) ≃ₗ[k] ((Fin (n+1) → G) →₀ A)`.
* `CFT.ProfiniteCohomology.truncHomTermIso` — its packaging as a `ModuleCat k`
  isomorphism `truncHomTerm A n ≅ (inhomogeneousChains A).X (n+1)`.
* apply lemmas describing the (co)domain maps in terms of `Rep.diagonalHomEquiv`.

The generator formulas `diagonalHomEquiv_apply` / `diagonalHomEquiv_symm_apply`
live in `CFT.Foundations.DiagonalHomEquivComp` (single source of truth) and are
re-exported into this namespace below.

## Reuse

`Rep.diagonalHomEquiv` (`Mathlib.RepresentationTheory.Rep.Iso`, built from
`Rep.diagonalSuccIsoFree` / `Rep.freeLiftLEquiv`),
`CFT.Foundations.diagonalHomEquiv_apply` / `_symm_apply`
(`CFT.Foundations.DiagonalHomEquivComp`),
`Finsupp.linearEquivFunOnFinite` (`Mathlib.LinearAlgebra.Finsupp.Defs`),
`groupHomology.inhomogeneousChains` (`Mathlib` GroupHomology `Basic`),
`truncHomTerm` (`Deflation.lean`).
-/

open CategoryTheory

namespace CFT.ProfiniteCohomology

universe u

open scoped MonoidalCategory

-- The explicit generator formulas for `Rep.diagonalHomEquiv`
-- (`diagonalHomEquiv_apply` / `diagonalHomEquiv_symm_apply`) live in the
-- Foundations layer (`CFT.Foundations.DiagonalHomEquivComp`), the single source
-- of truth at the bottom of the DAG. We re-export them into this namespace so
-- downstream `ProfiniteCohomology` consumers keep resolving them unqualified.
export CFT.Foundations (diagonalHomEquiv_apply diagonalHomEquiv_symm_apply)

-- Route P (p15-finite-refactor-6-2): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally, per declaration, via `Fintype.ofFinite`
-- (PORT_STANDARD.md rule 1: no file-level `attribute [local instance]`).
variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

/-- **Degree-wise homology-duality equivalence.** For finite `G`, the `k`-module
`Hom_{Rep k G}(negTerm k G (n+2), A)` of the truncated Hom-complex is `k`-linearly
isomorphic to `(Fin (n+1) → G) →₀ A`, the degree-`(n+1)` term of the
inhomogeneous chain complex.

`negTerm k G (n+2) = Rep.diagonal k G (n+2)` is free over `k[G]`, so
`Rep.diagonalHomEquiv A (n+1)` identifies the hom-module with the plain function
space `(Fin (n+1) → G) → A`; finiteness of `Fin (n+1) → G` then identifies that
with `(Fin (n+1) → G) →₀ A`. -/
-- blueprint.tex profinite-cohom:homology-duality (degree-wise duality iso; finite-free
-- duality for the diagonal free module, cf. profinite-cohom:deflation-chain)
noncomputable def truncHomTermLEquiv (n : ℕ) :
    (negTerm k G (n + 2) ⟶ A) ≃ₗ[k] ((Fin (n + 1) → G) →₀ A) :=
  Rep.diagonalHomEquiv k G (n + 1) A ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite k A (Fin (n + 1) → G)).symm

@[simp]
theorem truncHomTermLEquiv_apply (n : ℕ) (f : negTerm k G (n + 2) ⟶ A) :
    truncHomTermLEquiv A n f
      = (Finsupp.linearEquivFunOnFinite k A (Fin (n + 1) → G)).symm
          (Rep.diagonalHomEquiv k G (n + 1) A f) := rfl

@[simp]
theorem truncHomTermLEquiv_symm_apply (n : ℕ) (x : (Fin (n + 1) → G) →₀ A) :
    (truncHomTermLEquiv A n).symm x
      = (Rep.diagonalHomEquiv k G (n + 1) A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin (n + 1) → G) x) := rfl

/-- **Degree-wise homology-duality isomorphism** (as a `ModuleCat k` iso).
The degree-`n` term `truncHomTerm A n = Hom_G(negTerm k G (n+2), A)` of the
truncated Hom-complex is isomorphic to the degree-`(n+1)` term
`(groupHomology.inhomogeneousChains A).X (n+1) = (Fin (n+1) → G) →₀ A` of the
inhomogeneous chain complex computing group homology.  This is the degree-shift
input to the chain-complex duality iso (next child). -/
-- blueprint.tex profinite-cohom:homology-duality (degree-wise iso truncHomTerm A n ≅
-- (inhomogeneousChains A).X (n+1))
noncomputable def truncHomTermIso (n : ℕ) :
    truncHomTerm A n ≅ (groupHomology.inhomogeneousChains A).X (n + 1) :=
  (truncHomTermLEquiv A n).toModuleIso

-- `truncHomTerm A n` is `ModuleCat.of k (negTerm k G (n+2) ⟶ A)`, so the statement only typechecks
-- with that carrier visible: the wrapper has to unfold here.  The repair is
-- `@[implicit_reducible]` on the definition in `CFT/ProfiniteCohomology/Deflation.lean` (verified
-- to clear this seam), blocked on that module's rule-1 debt — task
-- port-profinitecohomology-contcochain-api-2-1.
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem truncHomTermIso_hom_apply (n : ℕ) (f : negTerm k G (n + 2) ⟶ A) :
    (truncHomTermIso A n).hom f = truncHomTermLEquiv A n f := rfl

@[simp]
theorem truncHomTermIso_inv_apply (n : ℕ) (x : (Fin (n + 1) → G) →₀ A) :
    (truncHomTermIso A n).inv x = (truncHomTermLEquiv A n).symm x := rfl

end CFT.ProfiniteCohomology
