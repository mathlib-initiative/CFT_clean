/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposApply


/-!
# Applied form of the cofinal positive-degree layer Nakayama–Tate `MulEquiv` (`i ≥ 2`)

This module computes the **applied form** of the per-`U` cofinal layer duality
`cofinalHomSidePosLayerPontryaginEquiv`
(`CFT/ClassFormations/CofinalLayerHomTNPos.lean`) on the cofinal trivializing
subsystem (`A^U = A`), `i ≥ 2`: the character it induces on a pair of layer classes
`(xU, w)` is the `Circle`-valued pairing `(xU, w) ↦ inv(xU ∪ w)` read over the
residual quotient `Q = (G/U)/N`, `N = U.map (mk' U)` (which acts trivially on
`A^U`).  This is the positive-degree, swapped-orientation analogue of the
nonpositive-degree applied form
`cofinalHomSideNonposLayerPontryaginEquiv_apply`
(`CFT/ClassFormations/CofinalLayerHomTNNonposApply.lean`, `dual-4-3-1-3-1-3-1-2`).

## Route (`dual-4-3-3-2-4-1-3`)

`cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi U hAU = f1.trans (f2.trans f3)`
(`cofinalHomSidePosLayerPontryaginEquiv_apply`,
`CFT/ClassFormations/CofinalLayerHomTNPos.lean`), so
`E (ofAdd xU) (ofAdd w) = f3 (f2 (f1 (ofAdd xU))) (ofAdd w)`.

* `f3 = cofinalHomSidePosLayerASideEquiv = pontryaginDualLayerCongr (cofinalPosASideFactorIso)`
  (`cofinalHomSidePosLayerASideEquiv_eq`), so
  `(f3 χ) (ofAdd w) = χ (ofAdd ((cofinalPosASideFactorIso …).hom.hom w))`
  (`PontryaginDual.map_apply`, `layerHomToMulCont_apply`);
* `f2 = cofinalHomSidePosLayerRelativeNTEquiv = cofinalLayerNakayamaTatePontryaginEquiv`
  (`cofinalHomSidePosLayerRelativeNTEquiv_apply`), which by
  `cofinalLayerNakayamaTatePontryaginEquiv_eq` is
  `cofinalLayerCoeffEquiv.trans (residualNakayamaTatePontryaginEquiv …)` — apply the
  landed residual applied form `residualNakayamaTatePontryaginEquiv_apply`
  (child `dual-4-3-1-3-1-1`) to land on `qCircleHom ∘ qModAddCircleEquiv ∘ zmodQZ ∘
  invTop ∘ nakayamaPairing` over `Q`;
* `f1 = cofinalHomSidePosLayerReductionEquiv` and the coefficient iso
  `cofinalLayerCoeffEquiv` carry the Hom-domain class `xU` into the first slot of
  `nakayamaPairing`.

This is the NT-side incarnation consumed by the finite-layer pairing reconciliation
`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`
(`CFT/Duality/FiniteLayerPairingReconcilePos.lean`, `dual-4-3-3-2-4-1`).

Cycle-safe: `ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.

blueprint.tex `cf:nakayama-tate-profinite`, `tn:nakayama-tate`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `pontryaginDualLayerCongr` applied form (local `rfl` accessor), unfolding the
`MulEquiv` coercion to `PontryaginDual.map (layerHomToMulCont e.hom)`.  Local copy of
the private helper in `CofinalLayerHomTNNonposApply.lean`. -/
private lemma pdlc_apply' {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e x = PontryaginDual.map (layerHomToMulCont e.hom) x := rfl

/-- **The A-side dualization iso `f3` of `cofinalHomSidePosLayerPontryaginEquiv`
(`i ≥ 2`), at the `ModuleCat` (un-dualized) level.**  Positive-degree analogue of
`cofinalNonposASideFactorIso`: the Noether-III collapse at `H = F = U.unop`
(`infTransEquiv`/`infTransCoeffIso`) transported by
`tateCohomologyIsoOfCompatiblePair`, in the direction that `pontryaginDualLayerCongr`
consumes as the A-side factor.  Exposing it as a named iso lets the applied-form
proof rewrite `cofinalHomSidePosLayerASideEquiv` to `pontryaginDualLayerCongr` of it
(bridge lemma `cofinalHomSidePosLayerASideEquiv_eq`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, A-side dualization iso, ModuleCat level)
noncomputable def cofinalPosASideFactorIso (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (i : ℤ) (hi : 2 ≤ i) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (tateProfiniteDiagram A (2 - i) (by omega)).obj U.unop
      ≅ (_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) := by
  classical
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  exact (TateCohomology.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
        (le_refl _)).symm
      (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
        (le_refl _)) (2 - i)).symm

omit [TotallyDisconnectedSpace G] in
/-- **Bridge lemma**: `cofinalHomSidePosLayerASideEquiv` is the Pontryagin
dualization (`pontryaginDualLayerCongr`) of the ModuleCat-level iso
`cofinalPosASideFactorIso`.  Definitional (`rfl`), since
`cofinalHomSidePosLayerASideEquiv` is *defined* as `pontryaginDualLayerCongr aIso.symm`
with `aIso.symm = cofinalPosASideFactorIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, A-side dualization factor bridge)
theorem cofinalHomSidePosLayerASideEquiv_eq (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (i : ℤ) (hi : 2 ≤ i) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    cofinalHomSidePosLayerASideEquiv A i hi U
      = pontryaginDualLayerCongr (cofinalPosASideFactorIso A i hi U) := rfl

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Applied form of `cofinalHomSidePosLayerPontryaginEquiv` (`i ≥ 2`),
intermediate residual form.**  The character
`cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU (ofAdd xU)`, evaluated
at `ofAdd w`, is the residual full-group Nakayama–Tate character over
`Q = (G/U)/N` fed the `f1`/coefficient-iso transport of `xU` and the `f3` A-side
transport of `w`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, cofinal layer NT applied form, residual step)
theorem cofinalHomSidePosLayerPontryaginEquiv_apply_residual
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    (xU : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj (op U)))
    (w : ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj U)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU
          (Multiplicative.ofAdd xU))
        (Multiplicative.ofAdd w)
      = (residualNakayamaTatePontryaginEquiv
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
            (cofinalResidualCocycleLayer fm U)
            (cofinalResidualCocycleLayer_isFundamental fm U) i
            (cofinalLayerCoeffEquiv
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C
                  (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i
              (cofinalHomSidePosLayerReductionEquiv A i hi (op U) hAU
                (Multiplicative.ofAdd xU))))
          (Multiplicative.ofAdd
            ((cofinalPosASideFactorIso A i hi (op U)).hom.hom w)) := by
  classical
  rw [cofinalHomSidePosLayerPontryaginEquiv_apply, cofinalHomSidePosLayerASideEquiv_eq,
    pdlc_apply', PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd,
    cofinalHomSidePosLayerRelativeNTEquiv_apply,
    cofinalLayerNakayamaTatePontryaginEquiv_eq, MulEquiv.trans_apply]

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Applied form of `cofinalHomSidePosLayerPontryaginEquiv` (`i ≥ 2`).**  The
character `cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU (ofAdd xU)`,
evaluated at `ofAdd w`, is the `Circle`-valued pairing `(xU, w) ↦ inv(xU ∪ w)` over
the residual quotient `Q = (G/U)/N`, `N = U.map (mk' U)`: cup the `f1`/coeff
transport of `xU` with the `f3` A-side transport of `w` to `Ĥ²(Q, (C^U)^N)` via
`nakayamaPairing` for the residual data, apply the invariant map `invTop`
(`tn:cup-delta-gamma`), and read the resulting `ℚ/ℤ`-character into `Circle` by
`qCircleHom ∘ qModAddCircleEquiv ∘ zmodQZ`.

Positive-degree, swapped-orientation analogue of
`cofinalHomSideNonposLayerPontryaginEquiv_apply`.  Obtained from the intermediate
residual form `cofinalHomSidePosLayerPontryaginEquiv_apply_residual` followed by the
landed residual applied form `residualNakayamaTatePontryaginEquiv_apply`
(child `dual-4-3-1-3-1-1`).  This is the NT-side incarnation consumed by the
finite-layer pairing reconciliation `finiteLayerDualityPairing₂_eq_cofinalHomSidePos`
(`dual-4-3-3-2-4-1`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, cofinal layer NT = inv ∘ nakayamaPairing over Q)
theorem cofinalHomSidePosLayerPontryaginEquiv_apply_eval
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    (xU : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj (op U)))
    (w : ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj U)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      module_finite_fixedRep _ _
    haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
    (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU
          (Multiplicative.ofAdd xU))
        (Multiplicative.ofAdd w)
      = ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
          (qModAddCircleEquiv (zmodQZ
            (G := (G ⧸ (U : Subgroup G)) ⧸
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
            (invTop (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
              (cofinalResidualCocycleLayer fm U)
              (isClassModule_fixedRep
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                (Rep.quotientToInvariants C (U : Subgroup G))
                (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)))
              (cofinalResidualCocycleLayer_isFundamental fm U)
              ((eqToHom (show tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C
                  (U : Subgroup G))
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
                  tateCohomology (Rep.quotientToInvariants (Rep.quotientToInvariants C
                      (U : Subgroup G))
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
                  by norm_num)).hom
                ((nakayamaPairing (Rep.quotientToInvariants (Rep.quotientToInvariants C
                    (U : Subgroup G))
                      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                    (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
                  (Multiplicative.toAdd
                      (cofinalLayerCoeffEquiv
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                        (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C
                            (U : Subgroup G))
                        (cofinalResidualTrivialAction A U) i
                        (cofinalHomSidePosLayerReductionEquiv A i hi (op U) hAU
                          (Multiplicative.ofAdd xU)))
                    ⊗ₜ[ℤ]
                    Multiplicative.toAdd
                      (Multiplicative.ofAdd
                        ((cofinalPosASideFactorIso A i hi (op U)).hom.hom w))))))))) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  rw [cofinalHomSidePosLayerPontryaginEquiv_apply_residual,
    residualNakayamaTatePontryaginEquiv_apply]

end ClassFieldTheory
