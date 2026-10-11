/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNTAsideTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualReciprocityBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTateReciprocity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualASideMatch


/-!
# `f2` residual-core NT congruence — final assembly

This module DISCHARGES the middle piece `-3-2` of STEP B factor `f2`
(`class-formations-10-1-2-2-3-2`): it identifies the residual-core Nakayama–Tate
Pontryagin isomorphism over `Q = (G/U)/N`,
`nakayamaTatePontryaginEquiv (Rep.quotientToInvariants (Rep.quotientToInvariants C U) N)
    (cofinalResidualCocycleLayer fm U) hDN hγ
    (Rep.quotientToInvariants (Rep.quotientToInvariants (triv ℤ) U) N) 0`,
with the finite reciprocity isomorphism `ρ_{G/U}⁻¹` for the layer class module
`Rep.quotientToInvariants C U` over `G/U`, read through the domain/codomain bridges.

Three landed inputs are composed (no new axioms):

* the **finite heart**
  `nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`
  (`FiniteNakayamaTateReciprocity.lean`), applied DIRECTLY at the finite group
  `Q = (G/U)/N`, `C' = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N`,
  `c = cofinalResidualCocycleLayer fm U`, `A = Zrep (over Q)`;
* the **A-side transport** `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality`
  (`class-formations-10-1-2-2-3-2-1`, `ResidualNTAsideTransport.lean`), specialised
  to `ψ = cofinalResidualZrepCollapseIsoQ U :
  Rep.quotientToInvariants (Rep.quotientToInvariants (triv ℤ) U) N ≅ Zrep`,
  which carries the finite heart's literal-`Zrep` A-argument to the residual
  coefficient module `Rep.quotientToInvariants (Rep.quotientToInvariants (triv ℤ) U) N`;
* the **reciprocity residual bridge** `cofinalResidualReciprocityBridge`
  (`class-formations-10-1-2-2-3-2-2`, `ResidualReciprocityBridge.lean`), which
  carries `reciprocityIso` from `Q` down to `G/U` across the group iso
  `e_N = cofinalResidualQuotientEquiv U` (`abMapModule e_N` on the codomain,
  `cokernelNormTransport e_N` on the domain).

blueprint.tex: `tn:nakayama-tate`, `def:finrec-rec`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed groupCohomology Rep
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteCofinalLayerF2ResidualCore (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

/-! ## A-side coefficient-transport is a two-sided identity -/

section CoeffCollapse

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- `Ĥ²(Γ, ℤ)` is finite for any finite group `Γ` (`foundations:annihilation`); needed
for the `characterModulePontryaginDualEquiv` reconciliation on the `Zrep` codomain. -/
instance instFiniteTateZrepTwo {Γ : Type} [Group Γ] [Finite Γ] :
    Finite ↑(tateCohomology (Zrep (G := Γ)) 2) :=
  TateCohomology.finite_tateCohomology (Zrep (G := Γ)) 2

/-- **The A-side coefficient-transport `coeffModuleTateHomMap` collapses along an
iso and its inverse.**  For a `Rep`-iso `ψ : A₁ ≅ A₂` over the finite group `Γ`
and the class module `C'`, the contravariant Hom-side transports for `ψ` and `ψ.symm`
are mutually inverse: applying `coeffModuleTateHomMap C' ψ i` and then
`coeffModuleTateHomMap C' ψ.symm i` is the identity.  Immediate from the
functoriality of `MonoidalClosed.pre` (`pre_map`, `pre_id`) and the Tate cohomology
functor. -/
lemma coeffModuleTateHomMap_symm_hom_apply (C' : Rep ℤ Γ) {A₁ A₂ : Rep ℤ Γ}
    (ψ : A₁ ≅ A₂) (i : ℤ)
    (z : ↥(tateCohomology ((Rep.ihom A₂).obj C') i)) :
    (coeffModuleTateHomMap C' ψ.symm i).hom ((coeffModuleTateHomMap C' ψ i).hom z) = z := by
  have hpre : MonoidalClosed.pre ψ.hom ≫ MonoidalClosed.pre ψ.symm.hom = 𝟙 _ := by
    rw [Iso.symm_hom, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
  have happ : (MonoidalClosed.pre ψ.hom).app C' ≫ (MonoidalClosed.pre ψ.symm.hom).app C' = 𝟙 _ := by
    have := NatTrans.congr_app hpre C'
    simpa using this
  have hcomp : coeffModuleTateHomMap C' ψ i ≫ coeffModuleTateHomMap C' ψ.symm i = 𝟙 _ := by
    have h2 : coeffModuleTateHomMap C' ψ i ≫ coeffModuleTateHomMap C' ψ.symm i
        = (_root_.tateCohomologyFunctor (R := ℤ) (G := Γ) i).map
            ((MonoidalClosed.pre ψ.hom).app C' ≫ (MonoidalClosed.pre ψ.symm.hom).app C') :=
      (Functor.map_comp _ _ _).symm
    rw [h2, happ]
    exact (_root_.tateCohomologyFunctor (R := ℤ) (G := Γ) i).map_id _
  have := congrArg (fun m : tateCohomology ((Rep.ihom A₂).obj C') i ⟶ _ =>
    (ConcreteCategory.hom m) z) hcomp
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using this

end CoeffCollapse

/-! ## The residual-core NT congruence -/

variable (fm : FormationModule C) (U : OpenNormalSubgroup G)

omit [TotallyDisconnectedSpace G] in
/-- **`f2` residual-core NT congruence (`-3-2`).**  The residual-core Nakayama–Tate
Pontryagin isomorphism over `Q = (G/U)/N`, evaluated at the A-argument
`Rep.quotientToInvariants (Rep.quotientToInvariants (triv ℤ) U) N` (via the coefficient transport
`coeffModuleTateHomMap … (cofinalResidualZrepCollapseIsoQ U)`), is identified — read
through the finite heart's `charDual`/`tnTargetDual` bridges and the residual
reciprocity bridge (`abMapModule e_N`, `cokernelNormTransport e_N`) — with the
finite reciprocity iso `ρ_{G/U}⁻¹` for the layer class module `Rep.quotientToInvariants C U` over
`G/U`, on its domain `cokernel (tateH0Norm (Rep.quotientToInvariants C U))`.

Concretely, for `x : Multiplicative Ĥ⁰(Q, Hom(Zrep, (C^U)^N))`,
`reciprocityIso_{G/U} (cokernelNormTransport (tateZeroNormIso x))`
equals `abMapModule e_N` of the finite-heart codomain bridge applied to the
residual-core NT at `Rep.quotientToInvariants (Rep.quotientToInvariants (triv ℤ) U) N` (transported
from `Zrep`). -/
-- blueprint.tex tn:nakayama-tate, def:finrec-rec (f2 residual-core NT = bridged ρ_{G/U}⁻¹, N = U/U)
-- Long proof (≈98 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  The logic is three steps (A-side transport `hE2`, the finite heart
--   at `Q`, the codomain bridge); ≈60 lines are the explicit statements of `hE2` and of the
--   instantiated heart, which repeat the goal's double-fixed coefficient terms verbatim.
-- * Extract / fix a construction?  `hE2` is already one application of the landed
--   `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality`; extracting it would only move the
--   same term text into a second statement.  No construction is at fault.
-- * Suboptimal or circular?  No: a direct rewrite chain, no circular dependency.
theorem cofinalResidualCoreNakayamaTatePontryaginEquiv_eq_reciprocityIso
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) 0)) :
    (reciprocityIso (Rep.quotientToInvariants C (U : Subgroup G))
          (fundamentalCocycleLayer fm U.toOpenSubgroup)
          (fixedRep_isClassModule fm U.toOpenSubgroup)
          (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)).hom.hom
        ((cokernelNormTransport (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U)).hom
          ((tateZeroNormIso (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
            (Multiplicative.toAdd x)))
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
                  (nakayamaTatePontryaginEquiv
                      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                      (cofinalResidualCocycleLayer fm U)
                      (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
                        (fixedRep_isClassModule fm U.toOpenSubgroup))
                      (cofinalResidualCocycleLayer_isFundamental fm U)
                      (Rep.quotientToInvariants
                        (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 0
                      (Multiplicative.ofAdd
                        ((coeffModuleTateHomMap
                            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                            (cofinalResidualZrepCollapseIsoQ U) 0).hom
                          (Multiplicative.toAdd x)))))))) := by
  -- Free/finite instances for the residual A-argument `(ℤ^U)^N` (submodule of `ℤ`).
  have : Module.Finite ℤ (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :=
    module_finite_fixedRep _ _
  have : Module.Finite ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    module_finite_fixedRep _ _
  have : Module.Free ℤ
      (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  -- **A-side transport (E2').**  The residual-core NT at the transported A-argument,
  -- dualised back through `ψ.symm`, is the finite heart's literal-`Zrep` NT at `x`.
  have hE2 :
      nakayamaTatePontryaginEquiv
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
          (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
            (fixedRep_isClassModule fm U.toOpenSubgroup))
          (cofinalResidualCocycleLayer_isFundamental fm U)
          (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) 0 x
        = PontryaginDual.map
            (multiplicativeCtsHom
              ((tateCohomologyFunctor (R := ℤ)
                  (G := (G ⧸ (U : Subgroup G)) ⧸
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                  (2 - 0)).map
                (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom.toAddMonoidHom)
            (nakayamaTatePontryaginEquiv
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                (cofinalResidualCocycleLayer fm U)
                (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
                  (fixedRep_isClassModule fm U.toOpenSubgroup))
                (cofinalResidualCocycleLayer_isFundamental fm U)
                (Rep.quotientToInvariants
                  (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 0
                (Multiplicative.ofAdd
                  ((coeffModuleTateHomMap
                      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                      (cofinalResidualZrepCollapseIsoQ U) 0).hom
                    (Multiplicative.toAdd x)))) := by
    have h := nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (cofinalResidualCocycleLayer fm U)
      (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
        (fixedRep_isClassModule fm U.toOpenSubgroup))
      (cofinalResidualCocycleLayer_isFundamental fm U)
      (cofinalResidualZrepCollapseIsoQ U).symm 0
      (Multiplicative.ofAdd
        ((coeffModuleTateHomMap
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
            (cofinalResidualZrepCollapseIsoQ U) 0).hom
          (Multiplicative.toAdd x)))
    simpa only [toAdd_ofAdd, coeffModuleTateHomMap_symm_hom_apply, ofAdd_toAdd] using h
  -- **Finite heart at `Q`.**
  have heart := DFunLike.congr_fun
    (nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (cofinalResidualCocycleLayer fm U)
      (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
        (fixedRep_isClassModule fm U.toOpenSubgroup))
      (cofinalResidualCocycleLayer_isFundamental fm U)) x
  simp only [MulEquiv.trans_apply] at heart
  -- **Reciprocity residual bridge**, applied at `w = tateZeroNormIso x`.
  have hL :
      (reciprocityIso (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fm U.toOpenSubgroup)
            (fixedRep_isClassModule fm U.toOpenSubgroup)
            (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)).hom.hom
          ((cokernelNormTransport (cofinalResidualQuotientEquiv U)
              (cofinalResidualLayerCollapseIso C U)).hom
            ((tateZeroNormIso
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
              (Multiplicative.toAdd x)))
        = (abMapModule (cofinalResidualQuotientEquiv U)).hom
            ((reciprocityIso (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
                (cofinalResidualCocycleLayer fm U)
                (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
                  (fixedRep_isClassModule fm U.toOpenSubgroup))
                (cofinalResidualCocycleLayer_isFundamental fm U)).hom.hom
              ((tateZeroNormIso
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
                (Multiplicative.toAdd x))) := by
    rw [← ModuleCat.comp_apply, ← cofinalResidualReciprocityBridge fm U, ModuleCat.comp_apply]
  rw [← hE2, hL]
  congr 1
  refine Eq.trans ?_ (congrArg Multiplicative.toAdd heart).symm
  rfl

end ClassFieldTheory
