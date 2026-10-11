/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupTNAgreementNonpos


/-!
# Swapped finite-layer cup ↔ `nakayamaPairing` reconciliation at `G ⧸ U` (pos range `i ≥ 2`)

Task `dual-4-3-3-2-4-1-1`: the swapped theta-side finite-layer cup
`profiniteLayerCup A (homRep A C) C ((β_ A (homRep A C)).hom ≫ evalPairing A C)
(2-i) i … U` (`CFT/ProfiniteCup/Basic.lean`) — the graded-commutativity
orientation used by `finiteLayerDualityPairing₂` (negative `A`-factor
`Ĥ²⁻ⁱ(G/U, A^U)` first, positive Hom-factor `Hⁱ(G/U, Hom(A,C)^U)` second,
blueprint `cor:profinite-cup-pairing-swapped`) — agrees, through the coefficient
reduction iso `homFixedRepIso : Hom(A,C)^U ≅ Hom(A^U, C^U)` on the Hom factor and
the standard `Ĥ ↔ H` degree comparisons, with the finite Nakayama–Tate cup at
`G ⧸ U` in its swapped orientation
`tateCup (A^U) (Hom(A^U,C^U)) (C^U) ((β_ …).hom ≫ evalPairing (A^U) (C^U)) (2-i) i`.

This is the `i ≥ 2` / swapped analogue of the nonpos building block
`profiniteLayerCup_evalPairing_eq_nakayamaPairing`
(`CFT/Duality/FiniteLayerCupTNAgreementNonpos.lean`, child `dual-4-3-1-3-1-2`).
The genuine content is `evalPairing_fixedLayer_coeff_square_swapped` (the swapped
trivial-action coefficient square) fed through the coefficient-functoriality
clause `IsTateCup.functorial` of the finite Tate cup at `G ⧸ U`
(`tateCup_isTateCup`), exactly as in the nonpos case but with the coefficient
reduction on the *second* (Hom) factor and the swapped pairing.

* `evalPairing_fixedLayer_coeff_square_swapped` — the swapped trivial-action
  coefficient square: the layer coefficient leg `tensorCoeff ≫ fixedRepMap
  ((β_ A (Hom(A,C))).hom ≫ evalPairing A C)` equals `(𝟙 ⊗ homFixedRepIso.hom)`
  followed by the swapped finite-group pairing `(β_ …).hom ≫ evalPairing (A^U) (C^U)`.
* `tateCup_evalPairing_fixedLayer_coeff_reduction_swapped` — the *core* swapped
  inner-cup reduction, purely in Tate cohomology at `G ⧸ U`.
* `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing` — the wrapped
  statement the task asks for: the swapped finite-layer cup equals the finite
  Nakayama–Tate cup at `G ⧸ U` in its swapped orientation.

The rearrangement of the swapped-orientation cup into the canonically-oriented
literal `nakayamaPairing (C^U) (A^U) i` (braiding + graded-comm sign
`(-1)^{((2-i)*i).natAbs}`) is a one-step application of `tateCup_graded_comm`; it
is left to the consumer `dual-4-3-3-2-4-1-2`, which already carries that sign on
the theta side (`dualityPairing₂_reflection`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  TateCohomology TateCohomology groupCohomology
open ContinuousCohomology (tensorCoeff fixedRepMap)

namespace TateCohomology

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

-- Declared seam: the `tmul` case is `rfl` across `tensorCoeff` and `homFixedRepIsoOfSubgroup`
-- (dashboard/annotations.json).
set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Swapped trivial-action coefficient square for the evaluation pairing**
(blueprint `tn:nakayama-tate` coefficient identification at a finite layer,
swapped orientation `cor:profinite-cup-pairing-swapped`).

If the open normal subgroup `U` acts trivially on `A` (`htriv`, i.e. `A^U = A`),
then the finite-layer coefficient leg used by the swapped finite-layer cup
`profiniteLayerCup A (homRep A C) C ((β_ A (homRep A C)).hom ≫ evalPairing A C)
… U`, namely `tensorCoeff A (homRep A C) ≫ fixedRepMap ((β_ …).hom ≫ evalPairing
A C)`, equals the change-of-coefficient identification `homFixedRepIso :
Hom(A,C)^U ≅ Hom(A^U, C^U)` on the *second* (Hom) factor followed by the swapped
finite-group evaluation pairing `(β_ (A^U) (Hom(A^U,C^U))).hom ≫ evalPairing
(A^U) (C^U)`.

Both are morphisms `A^U ⊗ Hom(A,C)^U ⟶ C^U` of `G ⧸ U`-representations.  On the
underlying vectors both send `a₀ ⊗ x₀` to `x₀.1 a₀.1` (evaluation of the `U`-fixed
homomorphism `x₀` at `a₀`), the braiding on both sides swapping the factors before
evaluation.  This is the swapped analogue of `evalPairing_fixedLayer_coeff_square`. -/
-- blueprint.tex tn:nakayama-tate (evalPairing coefficient identification, finite layer, swapped)
theorem evalPairing_fixedLayer_coeff_square_swapped (A C : Rep ℤ G)
    (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    tensorCoeff A (TateCohomology.homRep A C) (U : Subgroup G) ≫
        fixedRepMap (A ⊗ (TateCohomology.homRep A C)) C
          ((β_ A (TateCohomology.homRep A C)).hom ≫ groupCohomology.evalPairing A C)
            (U : Subgroup G)
      = MonoidalCategory.tensorHom
            (𝟙 (Rep.quotientToInvariants A (U : Subgroup G)))
            (ClassFieldTheory.homFixedRepIso A C U htriv).hom ≫
          (β_ (Rep.quotientToInvariants A (U : Subgroup G))
              ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                  (Rep.quotientToInvariants C (U : Subgroup G)))).hom ≫
          groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
              (Rep.quotientToInvariants C (U : Subgroup G)) := by
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul a₀ x₀ =>
    -- Both sides reduce, on underlying vectors, to `x₀.1 a₀.1`.
    rfl

set_option linter.unusedDecidableInType false in
/-- **Core swapped inner-cup coefficient reduction** (blueprint `tn:nakayama-tate`,
finite-layer coefficient identification, swapped orientation, `i ≥ 2`).

The swapped theta-side finite Tate cup at the finite quotient `G ⧸ U`, with the
layer coefficient leg `tensorCoeff A (homRep A C) ≫ fixedRepMap ((β_ A (homRep A
C)).hom ≫ evalPairing A C)`, equals the Tate coefficient map `Ĥⁱ(G/U,
homFixedRepIso)` on the *second* (Hom) factor followed by the swapped finite
Nakayama–Tate cup `tateCup (A^U) (Hom(A^U,C^U)) (C^U) ((β_ …).hom ≫ evalPairing
(A^U) (C^U)) (2-i) i`.

Proof: coefficient-functoriality (`IsTateCup.functorial` for `tateCup` at
`G ⧸ U`) applied to `fA = 𝟙`, `fB = homFixedRepIso.hom`, `fC = 𝟙`, whose
compatibility square is exactly `evalPairing_fixedLayer_coeff_square_swapped`. -/
-- blueprint.tex tn:nakayama-tate (finite-layer evalPairing coefficient reduction, swapped, i ≥ 2)
theorem tateCup_evalPairing_fixedLayer_coeff_reduction_swapped (A C : Rep ℤ G)
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) (i : ℤ) :
    groupCohomology.tateCup (Rep.quotientToInvariants A (U : Subgroup G))
        (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G))
        (tensorCoeff A (TateCohomology.homRep A C) (U : Subgroup G) ≫
          fixedRepMap (A ⊗ (TateCohomology.homRep A C)) C
            ((β_ A (TateCohomology.homRep A C)).hom ≫ groupCohomology.evalPairing A C)
              (U : Subgroup G))
        (2 - i) i
      = MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
          ((tateCohomologyFunctor i).map
            (ClassFieldTheory.homFixedRepIso A C U htriv).hom)
        ≫ groupCohomology.tateCup (Rep.quotientToInvariants A (U : Subgroup G))
            ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                (Rep.quotientToInvariants C (U : Subgroup G)))
            (Rep.quotientToInvariants C (U : Subgroup G))
            ((β_ (Rep.quotientToInvariants A (U : Subgroup G))
                ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                    (Rep.quotientToInvariants C (U : Subgroup G)))).hom ≫
              groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                  (Rep.quotientToInvariants C (U : Subgroup G)))
            (2 - i) i := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- The swapped trivial-action coefficient square.
  have hsq := evalPairing_fixedLayer_coeff_square_swapped A C U htriv
  -- Coefficient-functoriality of the finite Tate cup at `G ⧸ U`, with
  -- `fA = 𝟙`, `fB = homFixedRepIso.hom`, `fC = 𝟙`.
  have hfun := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ (U : Subgroup G))).functorial
    (𝟙 (Rep.quotientToInvariants A (U : Subgroup G)))
    (ClassFieldTheory.homFixedRepIso A C U htriv).hom
    (𝟙 (Rep.quotientToInvariants C (U : Subgroup G)))
    (tensorCoeff A (TateCohomology.homRep A C) (U : Subgroup G) ≫
      fixedRepMap (A ⊗ (TateCohomology.homRep A C)) C
        ((β_ A (TateCohomology.homRep A C)).hom ≫ groupCohomology.evalPairing A C) (U : Subgroup G))
    ((β_ (Rep.quotientToInvariants A (U : Subgroup G))
        ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj (Rep.quotientToInvariants C
            (U : Subgroup G)))).hom ≫
      groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
          (Rep.quotientToInvariants C (U : Subgroup G)))
    (by rw [Category.comp_id]; exact hsq.symm) (2 - i) i
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hfun
  exact hfun.symm

set_option linter.unusedDecidableInType false in
-- Declared seam: the second `rw` matches the unfolded `profiniteLayerCup` body only up to
-- `tensorCoeff` (dashboard/annotations.json).
set_option backward.isDefEq.respectTransparency false in
/-- **Wrapped swapped finite-layer cup ↔ swapped Nakayama–Tate cup reconciliation**
(blueprint `prop:profinite-cup-compat` reconciled with `tn:nakayama-tate`,
swapped orientation `cor:profinite-cup-pairing-swapped`, `i ≥ 2`).

Through the coefficient reduction iso `homFixedRepIso` on the (second) Hom factor
and the standard `Ĥ ↔ H` degree comparison isos
(`tateCohomologyIsoGroupCohomology`), the swapped theta-side finite-layer cup
`profiniteLayerCup A (homRep A C) C ((β_ A (homRep A C)).hom ≫ evalPairing A C)
(2-i) i … U` equals the finite Nakayama–Tate cup in its swapped orientation
`tateCup (A^U) (Hom(A^U,C^U)) (C^U) ((β_ …).hom ≫ evalPairing (A^U) (C^U)) (2-i) i`
at the finite quotient `G ⧸ U`.

The residual/degree wrapping (identity on the negative `A`-factor, which is
already in Tate cohomology; trailing degree cast + comparison iso on the target
`C`-factor) is exactly the wrapping that `profiniteLayerCup` applies around its
internal finite Tate cup; the genuine content is
`tateCup_evalPairing_fixedLayer_coeff_reduction_swapped`.  The rearrangement to
the canonically-oriented `nakayamaPairing (C^U) (A^U) i` is a one-step
application of `tateCup_graded_comm` (braiding + graded-comm sign), left to the
consumer `dual-4-3-3-2-4-1-2`. -/
-- blueprint.tex prop:profinite-cup-compat ↔ tn:nakayama-tate (finite-layer cup, swapped, i ≥ 2)
theorem profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing (A C : Rep ℤ G)
    (U : OpenNormalSubgroup G) (i : ℤ) (hi : 2 ≤ i)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [NeZero i.toNat] [NeZero ((2 - i) + i).toNat]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    ContinuousCohomology.profiniteLayerCup A (TateCohomology.homRep A C) C
        ((β_ A (TateCohomology.homRep A C)).hom ≫ groupCohomology.evalPairing A C)
        (2 - i) i (by omega) (by omega) U
      = MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (TateCohomology.homRep A C)
              (U : Subgroup G))
                i.toNat).inv ≫
            eqToHom (show tateCohomology
                  (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G))
                      ((i).toNat : ℤ) =
                tateCohomology
                  (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G)) i
              by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
            (tateCohomologyFunctor i).map
              (ClassFieldTheory.homFixedRepIso A C U htriv).hom)
        ≫ groupCohomology.tateCup (Rep.quotientToInvariants A (U : Subgroup G))
              ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                  (Rep.quotientToInvariants C (U : Subgroup G)))
              (Rep.quotientToInvariants C (U : Subgroup G))
              ((β_ (Rep.quotientToInvariants A (U : Subgroup G))
                  ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                      (Rep.quotientToInvariants C (U : Subgroup G)))).hom ≫
                groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                    (Rep.quotientToInvariants C (U : Subgroup G)))
              (2 - i) i
          ≫ eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                  ((2 - i) + i) =
                tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                  (((2 - i) + i).toNat : ℤ)
              by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (2 - i) + i)])
            ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                ((2 - i) + i).toNat).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [ContinuousCohomology.profiniteLayerCup,
    tateCup_evalPairing_fixedLayer_coeff_reduction_swapped A C U htriv i]
  -- Combine the two leading `𝟙 ⊗ (…)` legs (both identity on the negative
  -- `A`-factor) into a single `𝟙 ⊗ ((iso.inv ≫ eqToHom) ≫ Ĥⁱ(homFixedRepIso))`.
  simp only [Category.assoc]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp]
  simp only [Category.assoc]

end TateCohomology
