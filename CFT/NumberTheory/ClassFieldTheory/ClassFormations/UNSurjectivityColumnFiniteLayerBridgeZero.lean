/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryPeelZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnFiniteLayerBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixedCore

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixedTargetReconcile

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaNegOneSeam


/-!
# Part 9: the zero-branch (`n = -1`) finite-layer `tateδ` bridge

Task `profinite-cup-8-6-1-1-2-4` (prerequisite of `profinite-cup-8-6-1-1-2`, the
level-compact negative-side core of the first-variable δ-compatibility); the
`i = 0` / `n = -1` analogue of `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`
(`UNSurjectivityColumnFiniteLayerBridge.lean`, the `i ≤ -1` branch).

## Why a separate bridge is needed at `i = 0`

The parent's residual negative peel branches on `i` (because `hi : i ≤ 0`):

* the `i ≤ -1` branch (target degree `n = i - 1 ≤ -2`) peels via
  `tateδLESNeg_comp_π` (`TateLESBoundaryPeel.lean`), whose post-flexibility output
  is `unSurjColumnδFlex' … n ≫ (tateCohomologyFunctor (n+1)).map (inclusion V)`;
  the *rfl* bridge `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` turns that
  exactly into the core's negative representative
  `tateδ (unSurjColumn_shortExact …) n ≫ (tateCohomologyFunctor (n+1)).map (…coeff…)`.
* the `i = 0` branch (`n = -1`) cannot use `tateδLESNeg_comp_π` (it needs
  `n ≤ -1` *and* `n + 1 ≤ -1`).  The peel is instead `tateδLESZero_comp_π`
  (`TateLESBoundaryPeelZero.lean`), whose post-flexibility output has the
  degree-`0` *zero-snake* shape

    `unSnakeδFactored_U … V V.2
       ≫ unSnakeTargetLayerToTateZero … V
       ≫ (profiniteLayerTateZeroIso A' V).inv`.

This module supplies the missing identity equating that zero-snake output with
the core's negative representative at `n = -1`, so the `i = 0` branch lands on the
same `Ĥ⁰(G/V, (A')^V)` codomain as the core's RHS
(`profiniteLayerCup_delta_fst_lc_core … (i := 0)`), exactly as the `-2-1` bridge
does for the negative branch.

The two constructions of the degree-`(-1)` connecting map — the snake-lemma one
(`unSnakeδFactored_U`, built from `normSnakeInputUN`) and the abstract
`TateCohomology.tateδ` of the universal-norm column `unSurjColumn_shortExact` —
compute the same Tate connecting homomorphism `Θ⁻¹(G/V, \UN_V(A'')) → Θ⁰(G/V, A'(V))`,
reconciled to the fixed-point codomain through the same coefficient bridge
`(unSurjColumnResidualLayerRepIso …).inv ≫ (flexibleFamilyResidual …).inclusion V`
the negative branch uses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

-- blueprint.tex cf:tate-les-lc(i) (zero-branch finite-layer `tateδ` bridge, n = -1)
omit [TotallyDisconnectedSpace G] in
/-- **The zero-branch (`n = -1`) finite-layer `tateδ` bridge.**  The degree-`0`
zero-snake output of `tateδLESZero_comp_π` (the per-layer factored snake
connecting map `unSnakeδFactored_U` bracketed by the target comparison-quotient
`unSnakeTargetLayerToTateZero` and the layer-iso inverse
`(profiniteLayerTateZeroIso A' V).inv`) equals the finite-group Tate connecting
map `TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) (-1)` of the
genuinely short-exact universal-norm layer column
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`, post-composed with the *same* coefficient
bridge `(unSurjColumnResidualLayerRepIso …).inv ≫ (flexibleFamilyResidual …).inclusion V`
that the `i ≤ -1` bridge `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` uses.

This is the `i = 0` (`n = -1`) analogue of
`unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`; it is the genuine identity of the
two degree-`(-1)` connecting-map constructions (snake-lemma vs abstract
`tateδ`), and is what the level-compact negative-side core
(`profinite-cup-8-6-1-1-2`) consumes on its `i = 0` branch. -/
theorem unSnakeδFactored_zero_bridge_eq_tateδ (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (hV : UNNormImageSurjAt A A'' j V) :
    unSnakeδFactored_U A' A A'' i j hij hexact hmono V hV
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
        ≫ (profiniteLayerTateZeroIso A' V).inv
      = TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) (-1)
        ≫ (tateCohomologyFunctor ((-1 : ℤ) + 1)).map
            ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv ≫
              (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) := by
  -- Step 1: rewrite the abstract complete-resolution `tateδ (-1)` on the RHS into the
  -- homogeneous norm-SES snake connecting map `normSESδ`, conjugated by the concrete
  -- kernel/cokernel presentation isos, via the `(-1,0)` Tate-δ norm seam.
  have seam := ContinuousCohomology.tateδNegOne_seam
    (unSurjColumn_shortExact A A'' j V hV)
  rw [Iso.inv_comp_eq, Iso.comp_inv_eq] at seam
  rw [seam]
  -- Step 2: rewrite the snake-lemma connecting map `unSnakeδFactored_U` on the LHS into
  -- `normSESδ` conjugated by the concrete source/target presentation brackets (`-4-1`).
  rw [unSnakeδFactored_U_eq_normSESδ A' A A'' i j hij hexact hmono V hV]
  -- Step 3: reassociate so the target bracket `unSnakeTargetPres` sits immediately before the
  -- comparison-quotient/layer-iso, then reconcile against the degree-`0` cokernel presentation
  -- and coefficient bridge (`-4-2`); the two sides then coincide.
  rw [Category.assoc, Category.assoc,
    unSnakeTargetPres_reconcile A' A A'' i j hij hexact hmono V hV]
  -- Only right/left associativity remains between the two composites.
  simp only [Category.assoc]

end ClassFieldTheory
