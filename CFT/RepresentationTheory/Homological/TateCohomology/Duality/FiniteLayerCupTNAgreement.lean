/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDegOneTNChar

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Functorial

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Duality


/-!
# Finite-layer cup ↔ `nakayamaPairing` agreement at `G ⧸ U₀` (degree `i = 1`)

Route bridge `dual-4-3-2-2-1-2`: the both-positive finite-layer cup used by
`finiteLayerDualityPairing₁`,
`profiniteLayerCupPos (homRep A C) A C (evalPairing A C) 1 1 … U₀`
(`CFT/ProfiniteCup/Basic.lean`), evaluated on classes at the finite quotient
`G ⧸ U₀`, agrees on the transported classes with the degree-`1` Tate–Nakayama cup
`nakayamaPairing (C^{U₀}) (A^{U₀}) 1 = tateCup … (evalPairing A^{U₀} C^{U₀}) 1 1`
(`CFT/TateNakayama/Theorem.lean`).

The genuine content is the **trivial-action coefficient square** for the
evaluation pairing (`evalPairing_fixedLayer_coeff_square`): when `U₀` acts
trivially on `A` (`A^{U₀} = A`), the finite-layer coefficient leg
`tensorCoeff ≫ fixedRepMap (evalPairing A C)` at `G ⧸ U₀` equals the finite-group
evaluation pairing `evalPairing (A^{U₀}) (C^{U₀})` precomposed with the
`homFixedRepIso` identification `Hom(A,C)^{U₀} ≅ Hom(A^{U₀}, C^{U₀})`.  Both cups
are then reduced to the same positive-degree `cupH` formula
(`profiniteLayerCupPos_apply`, `tateCup_explicit_pos`) and matched via
`cupHPairing_naturality`, with the `Ĥ¹ ≅ H¹` degree bridge
(`tateCohomologyIsoGroupCohomology`) absorbed on both sides.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  TateCohomology TateCohomology groupCohomology
open ContinuousCohomology (tensorCoeff tensorCoeff_hom_apply_tmul fixedRepMap
  finiteLayerCup finiteLayerCup_apply)

namespace TateCohomology

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Trivial-action coefficient square for the evaluation pairing**
(blueprint `tn:nakayama-tate` coefficient identification at a finite layer).

If the open normal subgroup `U` acts trivially on `A` (`htriv`, i.e.
`A^U = A`), then the finite-layer coefficient leg used by the both-positive cup
`profiniteLayerCupPos (homRep A C) A C (evalPairing A C) … U`, namely
`tensorCoeff ≫ fixedRepMap (evalPairing A C)`, equals the finite-group evaluation
pairing `evalPairing (A^U) (C^U)` precomposed with the change-of-coefficient
identification `homFixedRepIso : Hom(A,C)^U ≅ Hom(A^U, C^U)` on the left factor.

Both are morphisms `Hom(A,C)^U ⊗ A^U ⟶ C^U` of `G ⧸ U`-representations. On the
underlying vectors both send `x₀ ⊗ₜ a₀` to `x₀.1 a₀.1`, i.e. evaluation of the
`U`-fixed homomorphism `x₀` at `a₀` (`homFixedRepIso_hom_hom_apply_coe`,
`evalPairing_hom_tmul`, `tensorCoeff_hom_apply_tmul`). -/
-- blueprint.tex tn:nakayama-tate (evalPairing coefficient identification, finite layer)
theorem evalPairing_fixedLayer_coeff_square (A C : Rep ℤ G) (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    tensorCoeff (TateCohomology.homRep A C) A (U : Subgroup G) ≫
        fixedRepMap ((TateCohomology.homRep A C) ⊗ A) C
          (groupCohomology.evalPairing A C) (U : Subgroup G)
      = MonoidalCategory.tensorHom
            (ClassFieldTheory.homFixedRepIso A C U htriv).hom
            (𝟙 (Rep.quotientToInvariants A (U : Subgroup G))) ≫
          groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
            (Rep.quotientToInvariants C (U : Subgroup G)) := by
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul x₀ a₀ =>
    -- Both sides reduce, on underlying vectors, to `x₀.1 a₀.1` (evaluation of the
    -- `U`-fixed homomorphism `x₀` at `a₀`): `tensorCoeff` sends `x₀ ⊗ₜ a₀` to
    -- `x₀.1 ⊗ₜ a₀.1` and the layer coefficient map is the corestriction of
    -- `(evalPairing A C).hom` (LHS), while `homFixedRepIso.hom` then the
    -- finite-group `evalPairing (A^U) (C^U)` evaluate the fixed hom at `a₀` (RHS).
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer both-positive cup = `cupHPairing` of the finite-group evaluation
pairing on the transported class** (blueprint `profinite-cup:pairing`,
`cor:profinite-cup-pairing`, positive range, reconciled with `tn:nakayama-tate`).

At the finite quotient `G ⧸ U` with `U` acting trivially on `A`, the both-positive
finite-layer cup `profiniteLayerCupPos (homRep A C) A C (evalPairing A C) 1 1`,
evaluated on `x ⊗ y`, equals the ordinary-cohomology paired cup `cupHPairing` of the
finite-group evaluation pairing `evalPairing (A^U) (C^U)`, applied to the coefficient
transport `homFixedRepIso`-image of `x` and to `y`.  This is the group-cohomology
heart of the cup agreement; the Tate/`nakayamaPairing` form follows by
`tateCup_explicit_pos` (see `profiniteLayerCupPos_apply_eq_tateCup`). -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing) ↔ tn:nakayama-tate (cup)
theorem profiniteLayerCupPos_apply_eq_cupHPairing (A C : Rep ℤ G) (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x : groupCohomology (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G)) 1)
    (y : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) 1) :
    (ContinuousCohomology.profiniteLayerCupPos (TateCohomology.homRep A C) A C
          (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl U).hom (x ⊗ₜ[ℤ] y)
      = (eqToHom (by rw [Int.toNat_add (by omega : (0:ℤ) ≤ 1) (by omega : (0:ℤ) ≤ 1)] :
            groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
              ((1:ℤ).toNat + (1:ℤ).toNat)
              = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                ((1:ℤ) + (1:ℤ)).toNat)).hom
          (groupCohomology.cupHPairing
              ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                (Rep.quotientToInvariants C (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G))
                (Rep.quotientToInvariants C (U : Subgroup G))
              (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                (Rep.quotientToInvariants C (U : Subgroup G)))
              (1:ℤ).toNat (1:ℤ).toNat
              ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
                  (ClassFieldTheory.homFixedRepIso A C U htriv).hom (1:ℤ).toNat).hom x) y) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [ContinuousCohomology.profiniteLayerCupPos_apply (TateCohomology.homRep A C) A C
    (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl U x y]
  congr 1
  rw [finiteLayerCup_apply, ← ModuleCat.comp_apply, ← groupCohomology.map_id_comp,
    evalPairing_fixedLayer_coeff_square A C U htriv,
    groupCohomology.map_id_comp
      (MonoidalCategory.tensorHom (ClassFieldTheory.homFixedRepIso A C U htriv).hom
        (𝟙 (Rep.quotientToInvariants A (U : Subgroup G))))
      (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G)))
      ((1:ℤ).toNat + (1:ℤ).toNat),
    ModuleCat.comp_apply, groupCohomology.cupH_naturality]
  rw [groupCohomology.cupHPairing_apply
    ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
      (Rep.quotientToInvariants C (U : Subgroup G)))
    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
    (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
      (Rep.quotientToInvariants C (U : Subgroup G)))
    (1:ℤ).toNat (1:ℤ).toNat
    ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
      (ClassFieldTheory.homFixedRepIso A C U htriv).hom (1:ℤ).toNat).hom x) y]
  congr 1
  rw [groupCohomology.map_id]
  rfl

-- Linter kept off: `[DecidableEq (G ⧸ U)]` is part of the port-source statement; dropping it would
-- change the signature (PORT_STANDARD rule 5).
set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer both-positive cup = degree-1 Tate–Nakayama cup at `G ⧸ U`**
(blueprint `profinite-cup:pairing` reconciled with `tn:nakayama-tate`, `i = 1`).

The both-positive finite-layer cup `profiniteLayerCupPos (homRep A C) A C
(evalPairing A C) 1 1` at the finite quotient `G ⧸ U`, evaluated on `x ⊗ y`,
equals — through the `Ĥ¹ ≅ H¹` comparison `tateCohomologyIsoGroupCohomology` and the
coefficient transport `homFixedRepIso` — the value of the Tate–Nakayama cup
`tateCup (Hom(A^U,C^U)) A^U C^U (evalPairing A^U C^U) 1 1` (i.e.
`nakayamaPairing (C^U) (A^U) 1`, since `nakayamaPairing D A i = tateCup … i (2-i)`
and `2 - 1 = 1`) on the transported classes.

Both sides are `inv_{G/U} ∘ (both-positive cup for `evalPairing`)` at `G ⧸ U`; the
equality is `profiniteLayerCupPos_apply_eq_cupHPairing` combined with
`tateCup_explicit_pos`, cancelling the two `Ĥ¹ ≅ H¹` isomorphisms on the positive
factors. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing) ↔ tn:nakayama-tate (cup, i=1)
theorem profiniteLayerCupPos_apply_eq_tateCup (A C : Rep ℤ G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x : groupCohomology (Rep.quotientToInvariants (TateCohomology.homRep A C) (U : Subgroup G)) 1)
    (y : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) 1) :
    (ContinuousCohomology.profiniteLayerCupPos (TateCohomology.homRep A C) A C
          (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl U).hom (x ⊗ₜ[ℤ] y)
      = (eqToHom (rfl :
            groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
              ((1:ℤ).toNat + (1:ℤ).toNat)
              = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2)).hom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants C (U : Subgroup G)) 2).hom.hom
            ((eqToHom (by rw [show (((1:ℕ):ℤ) + ((1:ℕ):ℤ)) = ((2:ℕ):ℤ) by norm_num] :
                tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (((1:ℕ):ℤ) + ((1:ℕ):ℤ))
                  = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) ((2:ℕ):ℤ))).hom
              ((groupCohomology.tateCup
                    ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                      (Rep.quotientToInvariants C (U : Subgroup G)))
                    (Rep.quotientToInvariants A (U : Subgroup G))
                      (Rep.quotientToInvariants C (U : Subgroup G))
                    (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                      (Rep.quotientToInvariants C (U : Subgroup G))) ((1:ℕ):ℤ) ((1:ℕ):ℤ)).hom
                (((TateCohomology.tateCohomologyIsoGroupCohomology
                      ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                        (Rep.quotientToInvariants C (U : Subgroup G))) 1).inv.hom
                    ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
                        (ClassFieldTheory.homFixedRepIso A C U htriv).hom 1).hom x))
                  ⊗ₜ[ℤ]
                  ((TateCohomology.tateCohomologyIsoGroupCohomology
                      (Rep.quotientToInvariants A (U : Subgroup G)) 1).inv.hom y))))) := by
  rw [profiniteLayerCupPos_apply_eq_cupHPairing A C U htriv x y,
    groupCohomology.cupHPairing_apply
      ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
        (Rep.quotientToInvariants C (U : Subgroup G)))
      (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
      (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G)))
      (1:ℤ).toNat (1:ℤ).toNat
      ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
        (ClassFieldTheory.homFixedRepIso A C U htriv).hom (1:ℤ).toNat).hom x) y,
    groupCohomology.tateCup_explicit_pos
      ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
        (Rep.quotientToInvariants C (U : Subgroup G)))
      (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
      (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G))) 1 1]
  -- Cancel the two positive-factor `Ĥ¹ ≅ H¹` isos, collapse the degree `eqToHom`s,
  -- and reconcile `functor.map`/`map (id)` on the coefficient leg.
  simp only [Int.toNat_one, Nat.reduceAdd, ← ModuleCat.comp_apply, Category.assoc,
    eqToHom_refl, Category.comp_id, Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  -- BUMP (Mathlib v4.36 rc2): after the `simp only` the two sides differ only by the
  -- `(functor ℤ (G ⧸ U) 2).map` vs `groupCohomology.map (id) … 2` spelling on the outer factor
  -- (`ConcreteCategory.hom`/`ModuleCat.Hom.hom` otherwise defeq).  `functor.map` unfolds to
  -- `map (id) … 2` by its structure projection, so the two sides are defeq at `default`
  -- transparency; a `rw`/`simp` here fails only because v4.36 re-checks the (default-only
  -- type-correct) `Rep.res (id)` term under `implicit` transparency.  `rfl` closes at `default`.
  rfl

end TateCohomology
