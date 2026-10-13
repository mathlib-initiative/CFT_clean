/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Foundations: per-term finite self-duality pairing (tensor-coinvariants ↔ Hom)

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:shapiro` (Prop. 1.13).

This module supplies the **Tate-free, degreewise, coefficient-level finite
self-duality pairing** that ties the ⊗-coinvariants picture of a complete-standard
(negative / dual-permutation-module) resolution term to its `Hom` picture, for a
finite subgroup `K ≤ G`.

For the negative complete-standard resolution term `X_n^∨ =
(dualStandardComplex k ↥K).X n` (the `k`-linear dual `Hom_k(X_n, k)` of the free
term `X_n = k[K^{n+1}]`), csC's negative half already identifies the `Hom` picture
with the `n`-th group-homology chains module via `dualHomChainsXEquiv`:

  `Hom_K(X_n^∨, B)  ≅  (Fin n → ↥K) →₀ B`.

Mathlib's `Rep.coinvariantsTensorFreeLEquiv` identifies the **⊗-coinvariants**
picture of the free term `B ⊗ k[K^n]` with the *same* chains module:

  `(B ⊗ (Fin n → ↥K →₀ k[K]))_K  ≅  (Fin n → ↥K) →₀ B`.

Composing the two through the common object `(Fin n → ↥K) →₀ B` gives the per-term
finite self-duality pairing

  `completeStandardTermHomTensorDualityEquiv`
  `  : (B ⊗ Rep.free k ↥K (Fin n → ↥K))_K  ≃ₗ[k]  (X_n^∨ ⟶ B)`

and its `ModuleCat` isomorphism form `completeStandardTermHomTensorDualityIso`.
Because it is a composite of `LinearEquiv`s, its iso laws are automatic (no
`sorry`).

## Tate-freeness / hard constraint

The construction uses only csC's **standard-leg** machinery
(`dualHomChainsXEquiv` / `dualHomChainsXIso`, built from
`dualStandardComplex_xIso` — the permutation-module self-duality — and
`Rep.diagonalHomEquiv`, verified coind-free in `CompleteResolutionTateBridge.lean`)
together with the mathlib `Rep.coinvariantsTensorFreeLEquiv` / `Coinvariants` API.
It does **not** import or route through the forbidden `C`-side Tate–Shapiro
consumer files (`HomologyRestrictionShapiroCoeffAlignmentDegOne.lean`,
`HomologyIndIsoCoinf.lean`) or `tateCohomologyCoindIso*` / `homologyCoindIso*`.

## Relation to the Ind/Shapiro consumer

The consumer bridge task `profinite-cohom-…-3-1-3-2-2-1` needs to equate the
tensor Shapiro transport `Rep.coinvariantsTensorIndHom K.subtype C Q` (which lands
in `((coinvariantsTensor k ↥K).obj C).obj (Rep.res K.subtype Q)`) with the `Hom`
transpose `resCoindHomEquiv` / `indCoindIso`.  The tensor side, after
`coinvariantsTensorIndHom`, is the ⊗-coinvariants of the *restricted* free
resolution term `Rep.res K.subtype Q` — which is a free `K`-module — so it is
exactly the domain identified by this per-term pairing.  This module isolates that
per-term identification (the sole genuinely-missing degreewise ingredient flagged
across the parent's reconnaissance sessions); the parent bridge then supplies the
Shapiro reindex `res K.subtype (free k G β) ≅ free k ↥K …` and applies
`resIndAdjunction_homEquiv_apply` on top of it.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory Opposite Rep MonoidalCategory Finsupp Representation

universe u

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G]
variable (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

attribute [local instance] Fintype.ofFinite in
/-- **Per-term finite self-duality pairing (linear form).**  The `k`-module of
`⊗`-coinvariants `(B ⊗ k[K^n])_K = (B ⊗ Rep.free k ↥K (Fin n → ↥K))_K` is
`k`-linearly equivalent to the `H`-Hom out of the negative complete-standard
resolution term `X_n^∨ = (dualStandardComplex k ↥K).X n` into `B`:

  `(B ⊗ Rep.free k ↥K (Fin n → ↥K))_K  ≃ₗ[k]  (X_n^∨ ⟶ B)`.

Both sides are identified with the common `n`-th group-homology chains module
`(Fin n → ↥K) →₀ B`: the tensor side by `Rep.coinvariantsTensorFreeLEquiv`, the
`Hom` side by `dualHomChainsXEquiv` (csC's negative half).  This is the
degreewise, Tate-free heart of the Hom ↔ tensor-coinvariants duality.
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:shapiro (Prop. 1.13) -/
noncomputable def completeStandardTermHomTensorDualityEquiv (B : Rep k ↥K) (n : ℕ) :
    Representation.Coinvariants (B ⊗ Rep.free k ↥K (Fin n → ↥K)).ρ ≃ₗ[k]
      ((dualStandardComplex k ↥K).X n ⟶ B) :=
  Rep.coinvariantsTensorFreeLEquiv B (Fin n → ↥K) ≪≫ₗ (dualHomChainsXEquiv B n).symm

/-- **Per-term finite self-duality pairing (isomorphism form).**  The `ModuleCat k`
isomorphism underlying `completeStandardTermHomTensorDualityEquiv`. -/
noncomputable def completeStandardTermHomTensorDualityIso (B : Rep k ↥K) (n : ℕ) :
    ModuleCat.of k (Representation.Coinvariants (B ⊗ Rep.free k ↥K (Fin n → ↥K)).ρ) ≅
      ModuleCat.of k ((dualStandardComplex k ↥K).X n ⟶ B) :=
  (completeStandardTermHomTensorDualityEquiv K B n).toModuleIso

attribute [local instance] Fintype.ofFinite in
/-- **Generator lemma.**  On the ⊗-coinvariants generator
`⟦x ⊗ single i (single g r)⟧`, the per-term self-duality pairing sends it to the
inverse Tate-duality transport of the chains generator
`single i (r • ρ(g⁻¹)(x))`.  This is the coefficient-level identity underlying the
Ind/Shapiro generator `⟦IndV.mk h a⟧ ⊗ b ↦ ⟦a ⊗ ρ(h) b⟧` of
`coinvariantsTensorIndHom` (the `ρ(g⁻¹)` here is the free/permutation-module
self-duality bookkeeping that `dualHomChainsXEquiv.symm` then re-Hom-ifies). -/
@[simp]
lemma completeStandardTermHomTensorDualityEquiv_mk_tmul_single
    (B : Rep k ↥K) (n : ℕ) (x : B) (i : Fin n → ↥K) (g : ↥K) (r : k) :
    completeStandardTermHomTensorDualityEquiv K B n
        (Coinvariants.mk _ (x ⊗ₜ Finsupp.single i (MonoidAlgebra.single g r))) =
      (dualHomChainsXEquiv B n).symm (Finsupp.single i (r • B.ρ g⁻¹ x)) := by
  simp only [completeStandardTermHomTensorDualityEquiv, LinearEquiv.trans_apply]
  congr 1
  simp

end TateCohomology
