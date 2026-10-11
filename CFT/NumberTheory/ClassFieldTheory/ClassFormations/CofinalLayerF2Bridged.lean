/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2ResidualCore

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2DomainCoeff

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLayerNatural


/-!
# `f2` final assembly — the STEP-B-usable `f2 = ρ_{G/U}⁻¹` bridged identity (`-3-3-2`)

This module DISCHARGES the final-assembly piece `-3-3-2` of STEP B factor `f2`
(`class-formations-10-1-2-2-3-3-2`).  It chains the two landed inputs

* the domain coeff-collapse reconciliation `-3-3-1`
  (`cofinalLayerCoeffEquiv_eq_coeffModuleTateHomMap_domainBridge`,
  `CofinalLayerF2DomainCoeff.lean`), and
* the residual-core NT congruence `-3-2`
  (`cofinalResidualCoreNakayamaTatePontryaginEquiv_eq_reciprocityIso`,
  `CofinalLayerF2ResidualCore.lean`),

into a **self-contained** identification of the STEP B middle factor
`f2 = cofinalNonposRelativeNTFactor (Rep.trivial ℤ G ℤ) fm 0 (le_refl 0) U hAU`
(`NakayamaTateNonposLayerNatural.lean`) with the finite reciprocity isomorphism
`ρ_{G/U}⁻¹ = reciprocityIso (Rep.quotientToInvariants C U) (fundamentalCocycleLayer fm U) …`, read
through the STEP B **domain bridge** (`cofinalF2DomainCoeffBridge` +
`tateZeroNormIso` + `cokernelNormTransport`) and **codomain bridge**
(`abMapModule (cofinalResidualQuotientEquiv U)` + the finite heart's
`characterModulePontryaginDualEquiv`/`tnTargetDual` tail).

## Route

At `A = Rep.trivial ℤ G ℤ`, `i = 0`, the factor `f2` unfolds (via the landed
accessors `cofinalNonposRelativeNTFactor_apply`,
`cofinalLayerNakayamaTatePontryaginEquiv_eq`,
`residualNakayamaTatePontryaginEquiv_eq`) into
`nakayamaTatePontryaginEquiv (Rep.quotientToInvariants(Rep.quotientToInvariants C U)N) c hDN hγ
    (Rep.quotientToInvariants(Rep.quotientToInvariants(triv)U)N) 0 (cofinalLayerCoeffEquiv N … y)`.
     Rewriting the
domain coeff factor by `-3-3-1` turns `cofinalLayerCoeffEquiv … y` into
`ofAdd (coeffModuleTateHomMap … (cofinalResidualZrepCollapseIsoQ U) 0
        (toAdd (cofinalF2DomainCoeffBridge U htriv y)))`, which is *exactly* the
inner NT argument of `-3-2` at `x = cofinalF2DomainCoeffBridge U htriv y`.  Applying
`-3-2` at that `x` then rewrites the residual-core NT to the bridged `ρ_{G/U}⁻¹`.

Consumed by STEP B's final assembly `-6` (`class-formations-10-1-2-2-6`), which
chains this with the f1 domain bridge (`-4`) and the f3 codomain bridge (`-5`).

Keep `A = ℤ`, `i = 0` exact.  No new axioms.

blueprint.tex: `tn:nakayama-tate`, `def:finrec-rec`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed groupCohomology Rep
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

variable (fm : FormationModule C) (U : OpenNormalSubgroup G)

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **`f2` reduced to the residual-core NT (`-3-3-2` building block).**  The STEP B
middle factor `f2 = cofinalNonposRelativeNTFactor (Rep.trivial ℤ G ℤ) fm 0
(le_refl 0) U hAU`, applied to `y : Ĥ⁰(Q, Hom(A^U, C^U)^N)`, unfolds — via the
landed factorization accessors and the `-3-3-1` domain coeff reconciliation — into
the residual full-group Nakayama–Tate isomorphism over `Q = (G/U)/N` fed the
`coeffModuleTateHomMap`-Zrep-collapse of the Hom-domain bridge
`cofinalF2DomainCoeffBridge U htriv y`.  This is *exactly* the inner NT argument of
the `-3-2` residual-core identity at `x = cofinalF2DomainCoeffBridge U htriv y`. -/
-- blueprint.tex tn:nakayama-tate (f2 = residual NT of the Zrep-collapse bridge, A = ℤ, i = 0)
theorem cofinalNonposRelativeNTFactor_eq_residualCore
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
          (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a)
    (y : Multiplicative ↥((_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
            (U : Subgroup G))).obj
            (Rep.quotientToInvariants C (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    cofinalNonposRelativeNTFactor (Rep.trivial ℤ G ℤ) fm 0 (le_refl 0) U hAU y
      = nakayamaTatePontryaginEquiv
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
          (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
            (fixedRep_isClassModule fm U.toOpenSubgroup))
          (cofinalResidualCocycleLayer_isFundamental fm U)
          (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 0
          (Multiplicative.ofAdd
            ((coeffModuleTateHomMap
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                (cofinalResidualZrepCollapseIsoQ U) 0).hom
              (Multiplicative.toAdd (cofinalF2DomainCoeffBridge U htriv y)))) := by
  rw [cofinalNonposRelativeNTFactor_apply, cofinalLayerNakayamaTatePontryaginEquiv_eq]
  rw [MulEquiv.trans_apply, residualNakayamaTatePontryaginEquiv_eq]
  rw [cofinalLayerCoeffEquiv_eq_coeffModuleTateHomMap_domainBridge]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **`f2` final assembly — the STEP-B-usable `f2 = ρ_{G/U}⁻¹` bridged identity
(`-3-3-2`).**  For `y : Ĥ⁰(Q, Hom(A^U, C^U)^N)` (the domain of the STEP B middle
factor `f2 = cofinalNonposRelativeNTFactor (Rep.trivial ℤ G ℤ) fm 0 (le_refl 0) U
hAU`), the finite reciprocity iso `ρ_{G/U}⁻¹ = reciprocityIso (Rep.quotientToInvariants C U)
(fundamentalCocycleLayer fm U) …` for the layer class module `Rep.quotientToInvariants C U` over
`G/U`, read on the STEP B **domain bridge**
`cokernelNormTransport (cofinalResidualQuotientEquiv U)
    (cofinalResidualLayerCollapseIso C U)` ∘ `tateZeroNormIso` of
`cofinalF2DomainCoeffBridge U htriv y`, equals the finite heart's **codomain
bridge** (`abMapModule (cofinalResidualQuotientEquiv U)` + the
`characterModulePontryaginDualEquiv`/`tnTargetDual` tail of
`nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`) applied to `f2 y`.

Proved by rewriting `f2 y` to the `-3-2` residual-core inner NT argument (via
`cofinalNonposRelativeNTFactor_eq_residualCore`) and then applying the landed
`-3-2` identity at `x = cofinalF2DomainCoeffBridge U htriv y`.  This is the
self-contained factor identification STEP B's final assembly `-6`
(`class-formations-10-1-2-2-6`) chains with the f1 (`-4`) domain bridge and the f3
(`-5`) codomain bridge into
`cofinalHomSideNonposLayerPontryaginEquiv (ℤ,0,U) = recLayerHom fm U`. -/
-- blueprint.tex tn:nakayama-tate, def:finrec-rec (STEP-B-usable f2 = ρ_{G/U}⁻¹ bridged)
theorem cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
          (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a)
    (y : Multiplicative ↥((_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
            (U : Subgroup G))).obj
            (Rep.quotientToInvariants C (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (reciprocityIso (Rep.quotientToInvariants C (U : Subgroup G))
          (fundamentalCocycleLayer fm U.toOpenSubgroup)
          (fixedRep_isClassModule fm U.toOpenSubgroup)
          (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)).hom.hom
        ((cokernelNormTransport (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U)).hom
          ((tateZeroNormIso (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
            (Multiplicative.toAdd (cofinalF2DomainCoeffBridge U htriv y))))
      = (abMapModule (cofinalResidualQuotientEquiv U)).hom
          (Multiplicative.toAdd
            ((AddEquiv.toMultiplicative
                (tnTargetDual (G := (G ⧸ (U : Subgroup G)) ⧸
                  ((U : Subgroup G).map
                    (QuotientGroup.mk' (U : Subgroup G))))).toLinearEquiv.toAddEquiv)
              ((characterModulePontryaginDualEquiv
                    (tateCohomology
                      (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) (2 - 0))).symm
                (PontryaginDual.map
                    (multiplicativeCtsHom
                      ((tateCohomologyFunctor (R := ℤ)
                          (G := (G ⧸ (U : Subgroup G)) ⧸
                            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                          (2 - 0)).map
                        (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom.toAddMonoidHom)
                  (cofinalNonposRelativeNTFactor (Rep.trivial ℤ G ℤ) fm 0 (le_refl 0)
                    U hAU y))))) := by
  rw [cofinalNonposRelativeNTFactor_eq_residualCore]
  exact cofinalResidualCoreNakayamaTatePontryaginEquiv_eq_reciprocityIso
    fm U (cofinalF2DomainCoeffBridge U htriv y)

end ClassFieldTheory
