/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualASideLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginApply


/-!
# Applied form of the cofinal nonpositive-degree layer Nakayama–Tate `MulEquiv` (`i ≤ 0`)

This module computes the **applied form** of the per-`U` cofinal layer duality
`cofinalHomSideNonposLayerPontryaginEquiv`
(`CFT/ClassFormations/CofinalLayerHomTNNonpos.lean`) on the cofinal trivializing
subsystem (`A^U = A`), `i ≤ 0`: the character it induces on a pair of layer
classes `(z, yU)` is the `Circle`-valued pairing `(z, yU) ↦ inv(z ∪ yU)` read over
the residual quotient `Q = (G/U)/N`, `N = U.map (mk' U)` (which acts trivially on
`A^U`).

## Route (`dual-4-3-1-3-1-3-1-2`)

`cofinalHomSideNonposLayerPontryaginEquiv = f1.trans (f2.trans f3)`
(`cofinalHomSideNonposLayerPontryaginEquiv_factor`,
`CFT/ClassFormations/NakayamaTateNonposLayerNatural.lean`), so
`E (ofAdd z) (ofAdd yU) = f3 (f2 (f1 (ofAdd z))) (ofAdd yU)`.

* `f3 = cofinalNonposASideFactor = pontryaginDualLayerCongr (cofinalNonposASideFactorIso)`
  (`cofinalNonposASideFactor_eq`), so
  `(f3 χ) (ofAdd yU) = χ (ofAdd ((cofinalNonposASideFactorIso …).hom.hom yU))`
  (`PontryaginDual.map_apply`, `layerHomToMulCont_apply`);
* `f2 = cofinalNonposRelativeNTFactor = cofinalLayerNakayamaTatePontryaginEquiv`
  (`cofinalNonposRelativeNTFactor_apply`), which by
  `cofinalLayerNakayamaTatePontryaginEquiv_eq` is
  `cofinalLayerCoeffEquiv.trans (residualNakayamaTatePontryaginEquiv …)` — apply the
  landed residual applied form `residualNakayamaTatePontryaginEquiv_apply`
  (child `dual-4-3-1-3-1-1`) to land on `qCircleHom ∘ qModAddCircleEquiv ∘ zmodQZ ∘
  invTop ∘ nakayamaPairing` over `Q`;
* `f1 = cofinalNonposReductionFactor` and the coefficient iso `cofinalLayerCoeffEquiv`
  carry the Hom-domain class `z` into the first slot of `nakayamaPairing`.

This is the NT-side incarnation consumed by the finite-layer pairing
reconciliation `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`
(`dual-4-3-1-3-1-3-1`).

Cycle-safe: `ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.

blueprint.tex `cf:nakayama-tate-profinite`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `N = U.map (mk' U)` acts trivially on `A^U`: every element of `N` is the
trivial coset (`= 1` in `G ⧸ U`).  Named form of the `htriv` hypothesis baked into
`cofinalHomSideNonposLayerPontryaginEquiv`'s `f2` factor. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, trivial residual-N action on A^U)
theorem cofinalResidualTrivialAction (A : Rep ℤ G) (U : OpenNormalSubgroup G) :
    ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants A (U : Subgroup G)),
      (Rep.quotientToInvariants A (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a := by
  rintro u a
  have hu1 : (u : G ⧸ (U : Subgroup G)) = 1 := by
    obtain ⟨g, hg, hgu⟩ := u.property
    rw [← hgu]
    exact (QuotientGroup.eq_one_iff g).mpr hg
  rw [hu1]; simp

/-- `pontryaginDualLayerCongr` applied form (local `rfl` accessor), unfolding the
`MulEquiv` coercion to `PontryaginDual.map (layerHomToMulCont e.hom)`. -/
private lemma pdlc_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e x = PontryaginDual.map (layerHomToMulCont e.hom) x := rfl

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Applied form of `cofinalHomSideNonposLayerPontryaginEquiv` (`i ≤ 0`),
intermediate residual form.**  The character
`cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU (ofAdd z)`, evaluated
at `ofAdd yU`, is the residual full-group Nakayama–Tate character over
`Q = (G/U)/N` fed the `f1`/coefficient-iso transport of `z` and the `f3` A-side
transport of `yU`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal layer NT applied form, residual step)
theorem cofinalHomSideNonposLayerPontryaginEquiv_apply_residual
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    (z : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))))
    (yU : ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    (cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU
          (Multiplicative.ofAdd z))
        (Multiplicative.ofAdd yU)
      = (residualNakayamaTatePontryaginEquiv
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G))
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
            (cofinalResidualCocycleLayer fm U)
            (cofinalResidualCocycleLayer_isFundamental fm U) i
            (cofinalLayerCoeffEquiv
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G))
                  (Rep.quotientToInvariants C (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i
              (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z))))
          (Multiplicative.ofAdd
            ((cofinalNonposASideFactorIso A i hi U).hom.hom yU)) := by
  classical
  rw [cofinalHomSideNonposLayerPontryaginEquiv_factor]
  simp only [MulEquiv.trans_apply]
  rw [cofinalNonposASideFactor_eq, pdlc_apply, PontryaginDual.map_apply,
    layerHomToMulCont_apply, toAdd_ofAdd]
  rw [cofinalNonposRelativeNTFactor_apply, cofinalLayerNakayamaTatePontryaginEquiv_eq,
    MulEquiv.trans_apply]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Applied form of `cofinalHomSideNonposLayerPontryaginEquiv` (`i le 0`).**  The
character `cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU (ofAdd z)`,
evaluated at `ofAdd yU`, is the `Circle`-valued pairing `(z, yU) => inv(z cup yU)`
over the residual quotient `Q = (G/U)/N`, `N = U.map (mk' U)`: cup the `f1`/coeff
transport of `z` with the `f3` A-side transport of `yU` to `H2(Q, (C^U)^N)` via
`nakayamaPairing` for the residual data, apply the invariant map `invTop`
(`tn:cup-delta-gamma`), and read the resulting `Q/Z`-character into `Circle` by
`qCircleHom . qModAddCircleEquiv . zmodQZ`.

Obtained from the intermediate residual form
`cofinalHomSideNonposLayerPontryaginEquiv_apply_residual` followed by the landed
residual applied form `residualNakayamaTatePontryaginEquiv_apply`
(child `dual-4-3-1-3-1-1`).  This is the NT-side incarnation consumed by the
finite-layer pairing reconciliation `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`
(`dual-4-3-1-3-1-3-1`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i le 0, cofinal layer NT = inv . nakayamaPairing / Q)
theorem cofinalHomSideNonposLayerPontryaginEquiv_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    (z : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))))
    (yU : ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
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
    (cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU
          (Multiplicative.ofAdd z))
        (Multiplicative.ofAdd yU)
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
              ((eqToHom
                  (show tateCohomology
                      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (i + (2 - i)) =
                  tateCohomology (Rep.quotientToInvariants
                      (Rep.quotientToInvariants C (U : Subgroup G))
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 from
                  by norm_num)).hom
                ((nakayamaPairing
                    (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                    (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) i).hom
                  (Multiplicative.toAdd
                      (cofinalLayerCoeffEquiv
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
                        (Rep.quotientToInvariants A (U : Subgroup G))
                            (Rep.quotientToInvariants C (U : Subgroup G))
                        (cofinalResidualTrivialAction A U) i
                        (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z)))
                    ⊗ₜ[ℤ]
                    Multiplicative.toAdd
                      (Multiplicative.ofAdd
                        ((cofinalNonposASideFactorIso A i hi U).hom.hom yU))))))))) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let _hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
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
  rw [cofinalHomSideNonposLayerPontryaginEquiv_apply_residual,
    residualNakayamaTatePontryaginEquiv_apply]

end ClassFieldTheory
