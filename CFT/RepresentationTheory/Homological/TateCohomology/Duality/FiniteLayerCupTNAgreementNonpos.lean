/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupTNAgreement

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem


/-!
# Finite-layer cup ↔ `nakayamaPairing` reconciliation at `G ⧸ U` (nonpos range `i ≤ 0`)

Task `dual-4-3-1-3-1-2`: the theta-side finite-layer cup
`profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2-i) … U`
(`CFT/ProfiniteCup/Basic.lean`) agrees, through the coefficient reduction iso
`homFixedRepIso : Hom(A,C)^U ≅ Hom(A^U, C^U)` and the standard `Ĥ ↔ H` degree
comparisons, with the finite Tate–Nakayama cup
`nakayamaPairing (C^U) (A^U) i = tateCup … (evalPairing A^U C^U) i (2-i)`
(`CFT/TateNakayama/Theorem.lean`) at the finite quotient `G ⧸ U`.

This is the nonpos (`i ≤ 0`) analogue of the degree-`1` both-positive agreement in
`CFT/Duality/FiniteLayerCupTNAgreement.lean` (route `dual-4-3-2-2-1-2`).  The
genuine content is `evalPairing_fixedLayer_coeff_square` (the trivial-action
coefficient square, already available and degree-independent) fed through the
coefficient-functoriality clause `IsTateCup.functorial` of the finite Tate cup at
`G ⧸ U` (`tateCup_isTateCup`).

* `tateCup_evalPairing_fixedLayer_coeff_reduction` — the *core* inner-cup
  reduction, purely in Tate cohomology at `G ⧸ U`: the theta-side finite Tate cup
  with layer coefficient leg `tensorCoeff ≫ fixedRepMap (evalPairing A C)` equals
  the coefficient map `Ĥⁱ(G/U, homFixedRepIso)` followed by `nakayamaPairing`.
* `profiniteLayerCup_evalPairing_eq_nakayamaPairing` — the wrapped statement the
  task asks for: `profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2-i) … U`
  equals, through `homFixedRepIso` on the Hom factor and the `Ĥ ↔ H` comparison
  isos and degree casts, `nakayamaPairing (C^U) (A^U) i`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  TateCohomology TateCohomology groupCohomology
open ContinuousCohomology (tensorCoeff fixedRepMap)

namespace TateCohomology

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

set_option linter.unusedDecidableInType false in
/-- **Core inner-cup coefficient reduction** (blueprint `tn:nakayama-tate`,
finite-layer coefficient identification, nonpos range).

The theta-side finite Tate cup at the finite quotient `G ⧸ U`, with the layer
coefficient leg `tensorCoeff ≫ fixedRepMap (evalPairing A C)` on the coefficient
object `Hom(A,C)^U`, equals the Tate coefficient map
`Ĥⁱ(G/U, homFixedRepIso) : Ĥⁱ(G/U, Hom(A,C)^U) ⟶ Ĥⁱ(G/U, Hom(A^U,C^U))` followed
by the finite Nakayama–Tate cup `nakayamaPairing (C^U) (A^U) i`.

Proof: coefficient-functoriality (`IsTateCup.functorial` for `tateCup` at
`G ⧸ U`) applied to `fA = homFixedRepIso.hom`, `fB = 𝟙`, `fC = 𝟙`, whose
compatibility square is exactly `evalPairing_fixedLayer_coeff_square`. -/
-- blueprint.tex tn:nakayama-tate (finite-layer evalPairing coefficient reduction, i ≤ 0)
theorem tateCup_evalPairing_fixedLayer_coeff_reduction (A C : Rep ℤ G)
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) (i : ℤ) :
    groupCohomology.tateCup (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G))
        (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
        (tensorCoeff (TateCohomology.homRep A C) A (U : Subgroup G) ≫
          fixedRepMap ((TateCohomology.homRep A C) ⊗ A) C (groupCohomology.evalPairing A C)
            (U : Subgroup G)) i (2 - i)
      = MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map
            (ClassFieldTheory.homFixedRepIso A C U htriv).hom)
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
        ≫ TateCohomology.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
            (Rep.quotientToInvariants A (U : Subgroup G)) i := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- The trivial-action coefficient square: `coeffLeg = (homFixedRepIso.hom ⊗ 𝟙) ≫ evalPairing`.
  have hsq := evalPairing_fixedLayer_coeff_square A C U htriv
  -- Coefficient-functoriality of the finite Tate cup at `G ⧸ U`, with
  -- `fA = homFixedRepIso.hom`, `fB = 𝟙`, `fC = 𝟙`.
  have hfun := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ (U : Subgroup G))).functorial
    (ClassFieldTheory.homFixedRepIso A C U htriv).hom
    (𝟙 (Rep.quotientToInvariants A (U : Subgroup G)))
    (𝟙 (Rep.quotientToInvariants C (U : Subgroup G)))
    (tensorCoeff (TateCohomology.homRep A C) A (U : Subgroup G) ≫
      fixedRepMap ((TateCohomology.homRep A C) ⊗ A) C (groupCohomology.evalPairing A C)
        (U : Subgroup G))
    (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
      (Rep.quotientToInvariants C (U : Subgroup G)))
    (by rw [Category.comp_id]; exact hsq.symm) i (2 - i)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hfun
  rw [TateCohomology.nakayamaPairing]
  exact hfun.symm

set_option linter.unusedDecidableInType false in
-- BUMP: A.1 (`respectTransparency.types`), per-declaration knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Wrapped finite-layer cup ↔ `nakayamaPairing` reconciliation** (blueprint
`prop:profinite-cup-compat` reconciled with `tn:nakayama-tate`, nonpos range).

Through the coefficient reduction iso `homFixedRepIso` on the Hom factor and the
standard `Ĥ ↔ H` degree comparison isos (`tateCohomologyIsoGroupCohomology`), the
theta-side finite-layer cup `profiniteLayerCup (homRep A C) A C (evalPairing A C)
i (2-i) … U` equals the finite Nakayama–Tate cup `nakayamaPairing (C^U) (A^U) i`
at the finite quotient `G ⧸ U`.

The residual/degree wrapping (leading comparison iso on the positive `A`-factor,
trailing degree cast + comparison iso on the target `C`-factor) is exactly the
wrapping that `profiniteLayerCup` applies around its internal finite Tate cup;
the genuine content is `tateCup_evalPairing_fixedLayer_coeff_reduction`.  This is
the form `dual-4-3-1-3-1-3` rewrites the theta cup into the finite NT cup with. -/
-- blueprint.tex prop:profinite-cup-compat ↔ tn:nakayama-tate (finite-layer cup, i ≤ 0)
theorem profiniteLayerCup_evalPairing_eq_nakayamaPairing (A C : Rep ℤ G)
    (U : OpenNormalSubgroup G) (i : ℤ) (hi : i ≤ 0)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [NeZero (2 - i).toNat] [NeZero (i + (2 - i)).toNat]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    ContinuousCohomology.profiniteLayerCup (TateCohomology.homRep A C) A C
        (groupCohomology.evalPairing A C) i (2 - i) (by omega) (by omega) U
      = MonoidalCategory.tensorHom
          (show tateCohomology
                (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G)) i ⟶
              tateCohomology
                ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                  (Rep.quotientToInvariants C (U : Subgroup G))) i from
            (tateCohomologyFunctor i).map
              (ClassFieldTheory.homFixedRepIso A C U htriv).hom)
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
              (2 - i).toNat).inv ≫
            eqToHom (show tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                  ((2 - i).toNat : ℤ) =
                tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)
              by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)]))
        ≫ TateCohomology.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
              (Rep.quotientToInvariants A (U : Subgroup G)) i
          ≫ eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                  (i + (2 - i)) =
                tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                  ((i + (2 - i)).toNat : ℤ)
              by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + (2 - i))])
            ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                (i + (2 - i)).toNat).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [ContinuousCohomology.profiniteLayerCup,
    tateCup_evalPairing_fixedLayer_coeff_reduction A C U htriv i]
  -- Combine the leading `(𝟙 ⊗ cmpB) ≫ (Ĥⁱ(homFixedRepIso) ⊗ 𝟙)` into `Ĥⁱ(homFixedRepIso) ⊗ cmpB`.
  simp only [Category.assoc]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

end TateCohomology
