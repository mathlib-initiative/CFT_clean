/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardTermHomTensorDuality


/-!
# Foundations: chain-level finite tensor–Hom self-duality of the (co)standard resolutions

`(B ⊗ standardResolution)_K ≅ Hom(dualStandardComplex, B)`

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:shapiro` (Prop. 1.13).

This module assembles the per-term finite self-duality pairing
`TateCohomology.completeStandardTermHomTensorDualityIso`
(`CompleteStandardTermHomTensorDuality.lean`) into a **reusable chain
isomorphism**, for a finite subgroup `K ≤ G`:

  `(B ⊗ standardResolution)_K  ≅  Hom_K(dualStandardComplex k ↥K, B)`

i.e. `(barComplex k ↥K).coinvariantsTensorObj B ≅ dualStandardComplexHomComplex B`.

The point (recorded by session 33 of the parent crux `…-3-1`) is that this is a
genuine, self-contained, strictly-smaller **degreewise / chain-level** identity
with NO homology descent: it is the tensor–Hom self-duality of the (co)standard
resolutions, a faithful, reusable Foundations result.

## Construction (Tate-free, wrapper-free)

Both halves already exist sorry-free:

* `groupHomology.inhomogeneousChainsIso B : inhomogeneousChains B ≅
  (barComplex k ↥K).coinvariantsTensorObj B` (mathlib) — the
  `Rep.coinvariantsTensorFreeLEquiv`-conjugation identifying the ⊗-coinvariants of
  the bar resolution with the inhomogeneous chains complex;
* `TateCohomology.inhomogeneousChainsDualHomIso B : inhomogeneousChains B ≅
  dualStandardComplexHomComplex B` (`CompleteResolutionTateBridge.lean`) — the
  negative Tate bridge, whose differential-commutation
  `dualHomChainsXIso_symm_comm` was itself proved via the explicit self-dual
  coface `dualStandardComplex_xIso_conj_d` (the transpose of `standardComplex.d`'s
  alternating `Fin.contractNth` delete-faces).

Composing gives the chain iso; its degreewise component is exactly
`completeStandardTermHomTensorDualityIso K B n` (proved in
`completeStandardTensorHomDualityIso_hom_f`), so the per-degree commuting square
`completeStandardTensorHomDualityIso_comm` is the naturality of the composite
chain map — a real (non-wrapper) chain-level identity, no `sorry`.

## Tate-freeness / hard constraint

The construction imports only csC's standard-leg machinery
(`CompleteStandardTermHomTensorDuality` → `CompleteResolutionTateBridge`) and the
mathlib `groupHomology.inhomogeneousChainsIso` / `Coinvariants` API.  It does
**not** import or route through the forbidden `C`-side Tate–Shapiro composite
`tateCohomologyCoindIso` / `homologyCoindIso_comp_tateNegIsoHomology`.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory MonoidalCategory Rep

universe u

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G]
variable {K : Subgroup G} [Finite ↥K] [DecidableEq ↥K]

attribute [local instance] Fintype.ofFinite in
/-- **Chain-level finite tensor–Hom self-duality of the (co)standard resolutions.**
For a finite subgroup `K ≤ G` and `B : Rep k ↥K`, the tensor-coinvariants complex
`(B ⊗ standardResolution)_K = (barComplex k ↥K).coinvariantsTensorObj B` is
isomorphic, as a `ChainComplex (ModuleCat k) ℕ`, to the contravariant `K`-Hom
complex `Hom_K(dualStandardComplex k ↥K, B) = dualStandardComplexHomComplex B` of
the negative (dual) half of the complete standard resolution.

Assembled from the mathlib bar-coinvariants ↔ inhomogeneous-chains identification
`groupHomology.inhomogeneousChainsIso` and the negative Tate bridge
`inhomogeneousChainsDualHomIso`; its degreewise component is the per-term pairing
`completeStandardTermHomTensorDualityIso K B n` (see
`completeStandardTensorHomDualityIso_hom_f`).
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:shapiro (Prop. 1.13) -/
noncomputable def completeStandardTensorHomDualityIso (B : Rep k ↥K) :
    (barComplex k ↥K).coinvariantsTensorObj B ≅ dualStandardComplexHomComplex B :=
  (groupHomology.inhomogeneousChainsIso B).symm ≪≫ inhomogeneousChainsDualHomIso B

/-- **Degreewise identification.**  The `n`-th component of the chain iso
`completeStandardTensorHomDualityIso` is the per-term finite self-duality pairing
`completeStandardTermHomTensorDualityIso K B n`. -/
lemma completeStandardTensorHomDualityIso_hom_f (B : Rep k ↥K) (n : ℕ) :
    (completeStandardTensorHomDualityIso B).hom.f n
      = (completeStandardTermHomTensorDualityIso K B n).hom := by
  simp only [completeStandardTensorHomDualityIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, inhomogeneousChainsDualHomIso,
    groupHomology.inhomogeneousChainsIso,
    HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_inv]
  rfl

/-- **Degreewise commuting square (sorry-free).**  The per-term pairings
`completeStandardTermHomTensorDualityIso K B n` intertwine the tensor-side
homogeneous differential of `(B ⊗ standardResolution)_K` with the Hom-side
differential of `Hom_K(dualStandardComplex k ↥K, B)`.  This is the chain-level
identity that confirms the parent's reduction is real. -/
lemma completeStandardTensorHomDualityIso_comm (B : Rep k ↥K) (n : ℕ) :
    (completeStandardTermHomTensorDualityIso K B (n + 1)).hom ≫
        (dualStandardComplexHomComplex B).d (n + 1) n =
      ((barComplex k ↥K).coinvariantsTensorObj B).d (n + 1) n ≫
        (completeStandardTermHomTensorDualityIso K B n).hom := by
  have h := (completeStandardTensorHomDualityIso B).hom.comm (n + 1) n
  rw [completeStandardTensorHomDualityIso_hom_f, completeStandardTensorHomDualityIso_hom_f] at h
  exact h

end TateCohomology
