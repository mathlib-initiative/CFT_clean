/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Homology.Homotopy
import CFT.ForMathlib.RepresentationTheory.Rep.Basic

/-!
# Foundations: the abstract notion of a complete `ℤ[H]`-resolution of `ℤ`

The Tate-Shapiro / resolution-independence argument of `foundations-10-1-3`
(blueprint `foundations:restr-complete`, Lemma 1.19) rests on the fact that
Tate cohomology may be computed from *any* **complete** `ℤ[H]`-resolution of the
trivial module `ℤ`, not just the complete standard resolution `X_•(H, ℤ)`
underlying Mathlib's `tateComplex`.  To phrase and prove that independence
abstractly we first need a faithful Lean notion of such a resolution.

This module introduces `CFT.Foundations.CompleteResolution`, a structure
packaging the three completeness ingredients that the blueprint attaches to the
complete standard resolution (`foundations:tate-def`, blueprint Definition 1.…):

1. a **two-sided** complex of `ℤ[H]`-modules indexed by `ℤ`, degreewise
   finitely generated `ℤ[H]`-**free** (`free`);
2. **acyclic** as a complex of abelian groups, via a `ℤ`-split contracting
   homotopy — encoded as contractibility of the underlying `k`-module complex,
   i.e. a `Homotopy` between the identity and the zero map (`contractible`);
3. the **norm seam** `∂₀ = μ ∘ ε` (the `H`-norm) linking the positive chain part
   to the negative cochain part, where `ε` is the augmentation `X₀ → ℤ` and `μ`
   the coaugmentation `ℤ → X₋₁` sending `1` to the norm element (`seam`);
4. **seam exactness at `k`**: the augmentation `ε` is an epimorphism
   (`augmentation_epi`) and the coaugmentation `μ` is a monomorphism
   (`coaugmentation_mono`), so that `k` is genuinely the (co)homology object at
   the seam (`foundations:acyclic-resolution`, `A = im(Y⁻¹ → Y⁰)`).  Without
   these the degenerate zero complex would spuriously qualify.

This mirrors Mathlib's `ProjectiveResolution` / `Rep.standardComplex` design,
extended from the bounded-below (positive) setting to the two-sided complete
setting glued at the norm seam (`Rep.tateNorm`).  The two motivating instances —
the restricted complete resolution `Res^G_H X_•(G)` (whose three ingredients are
`restrictedStandardComplex_free`, `restrictedStandardComplex_zsplit_acyclic`,
`restrictedTateComplex_seam` of `foundations-10-1-2`) and the complete standard
resolution `X_•(H)` for `H` — both satisfy this predicate; packaging them as
terms of this structure requires the two-sided complete standard resolution as
an exposed object, which is not yet available in the project (Mathlib exposes
only the *Hom*-complex `tateComplex`, not the resolution `X_•` itself).  See the
task `notes` and the follow-up task `foundations-10-1-3-1-1-1-1-1`.

## Main definitions

* `CFT.Foundations.CompleteResolution k H` — a complete `k[H]`-resolution of the
  trivial module `k` (used with `k = ℤ`), for a finite group `H`.
-/

open CategoryTheory

namespace CFT.Foundations

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

/-- A **complete `k[H]`-resolution of the trivial module `k`** for a finite
group `H` (used with `k = ℤ`).

This is the faithful abstract notion behind the complete standard resolution
`X_•(H, ℤ)` of `foundations:tate-def`: a doubly-infinite complex of `k[H]`-modules
(here representations of `H`) that is degreewise finitely generated free, acyclic
as a complex of abelian groups, and glued at the norm seam.  Tate cohomology of
any `H`-module `A` may be computed as the cohomology of `Hom_H(-, A)` applied to
such a resolution, and any two of them are chain-homotopy-equivalent over `k[H]`
(the content of `foundations-10-1-3-1-1-1`).

The structure records exactly the three completeness ingredients the blueprint
attaches to `X_•(H)`; see the module docstring. -/
-- blueprint.tex foundations:tate-def / foundations:restr-complete (Lemma 1.19)
structure CompleteResolution where
  /-- The underlying **two-sided** complex of `k[H]`-modules, indexed by `ℤ`
  (differentials lower the degree by one, matching `X_n → X_{n-1}`). -/
  complex : ChainComplex (Rep k H) ℤ
  /-- The **augmentation** `ε : X₀ → k` to the trivial module, part of the
  norm-seam data. -/
  augmentation : complex.X 0 ⟶ Rep.trivial k H k
  /-- The **coaugmentation** `μ : k → X₋₁`, sending `1` to the norm element;
  part of the norm-seam data. -/
  coaugmentation : Rep.trivial k H k ⟶ complex.X (-1)
  /-- **Ingredient 1.** Each term is finitely generated free over `k[H]`
  (`MonoidAlgebra k H`), expressed on the underlying `asModule` of the
  representation. -/
  free : ∀ n : ℤ,
    Module.Free (MonoidAlgebra k H) ((complex.X n).ρ.asModule) ∧
      Module.Finite (MonoidAlgebra k H) ((complex.X n).ρ.asModule)
  /-- **Ingredient 2.** The underlying complex of `k`-modules (forgetting the
  `H`-action) is contractible — a `k`-split, hence `ℤ`-split when `k = ℤ`,
  contracting homotopy witnessing acyclicity in every degree. -/
  contractible : Nonempty
    (Homotopy
      (𝟙 (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj complex))
      0)
  /-- **Ingredient 3.** The norm seam `∂₀ = μ ∘ ε` links the positive chain part
  to the negative cochain part (the `H`-norm `X₀ → k → X₋₁`). -/
  seam : complex.d 0 (-1) = augmentation ≫ coaugmentation
  /-- **Seam exactness, augmentation end.** The augmentation `ε : X₀ → k` is an
  **epimorphism**: `k` is genuinely the cokernel/homology object at the positive
  seam end, i.e. `ε` is surjective onto the trivial module `k`.  This is part of
  the blueprint's requirement that the augmented complex be *exact* at `k`
  (`foundations:acyclic-resolution`, `A = im(Y⁻¹ → Y⁰)`); without it the zero
  complex would spuriously qualify as a complete resolution (its augmentation is
  the non-surjective zero map), breaking `CompleteResolution.liftBase`. -/
  augmentation_epi : Epi augmentation
  /-- **Seam exactness, coaugmentation end.** The coaugmentation `μ : k → X₋₁` is
  a **monomorphism**: `k` injects onto the norm element, i.e. `μ` is injective.
  Dual to `augmentation_epi`, this expresses exactness at `k` on the negative
  seam end (`foundations:acyclic-resolution`, `foundations:tate-def`) and rules
  out the degenerate zero complex whose coaugmentation is the zero map. -/
  coaugmentation_mono : Mono coaugmentation

end CFT.Foundations
