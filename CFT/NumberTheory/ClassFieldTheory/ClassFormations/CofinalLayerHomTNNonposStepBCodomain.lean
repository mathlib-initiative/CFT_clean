/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerCodomainBridgeCompat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Bridged

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNTAsideTransport

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso


/-!
# STEP B (`-6`) codomain-path reconciliation (`class-formations-10-1-2-2-6-2`)

This module reconciles the two codomain paths that STEP B's final assembly
(`class-formations-10-1-2-2-6`) chains but that the landed children never connect:

* the f3 codomain bridge `cofinalCodomainBridgeResidual U hAU`
  (`CofinalLayerCodomainBridgeCompat.lean`, a **single-quotient** `G ⧸ U` path
  through `pontryaginDualLayerCongr (cofinalCodomainCollapseIso U)` +
  `characterModulePontryaginDualEquiv` + `tnTargetDual (G := G ⧸ U)`), and
* the f2 bridged identity's RHS codomain path
  (`cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged`,
  `CofinalLayerF2Bridged.lean`, a **double-quotient** `Q = (G ⧸ U) ⧸ N` path
  through `PontryaginDual.map (cofinalResidualZrepCollapseIsoQ U)` +
  `characterModulePontryaginDualEquiv` + `tnTargetDual (G := Q)` +
  `abMapModule (cofinalResidualQuotientEquiv U)`).

## Route

Both paths land in `Additive (Group.Abelianization (G ⧸ U))`.  The genuine content is
the **group-iso naturality of `tnTargetDual`** along the residual relabel
`e = cofinalResidualQuotientEquiv U : Q ≃* G ⧸ U`
(`ClassFieldTheory.tnTargetDual_naturality`), plus the two
`characterModulePontryaginDualEquiv` reconciliations
(`pontryaginDualLayerCongr_eq_charDual_congr` for the single-quotient path,
`characterModulePontryaginDualEquiv_symm_naturality` for the double-quotient one).
After running those, both sides collapse to `tnTargetDual (G := G ⧸ U)` of a single
`CharacterModule.dual` of a `tateCohomology` linear map, and agree provided the
two collapse isos agree at the level of `Ĥ²`:

  `cofinalCodomainCollapseIso U .hom`
    `= (tateZDualGroupIso e 2).hom ≫ (tateCohomologyFunctor (2-0)).map`
        `(cofinalResidualZrepCollapseIsoQ U).symm.hom`

which is the pure `Ĥ²`-iso identity `cofinalCodomainCollapseIso_eq_relabel_collapseQ`.

Consumed by STEP B's assembly `-6`: chained after `-5` to turn the f3 codomain
bridge into the f2-identity RHS codomain path.

Keep `A = ℤ`, `i = 0` exact.  No new axioms.

blueprint.tex: `tn:nakayama-tate`, `foundations:H-2-ab`, `def:finrec-rec`.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology ClassFieldTheory
  ContinuousCohomology

namespace ClassFieldTheory


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **The two collapse isos agree at the `Ĥ²` level.**  The single-quotient A-side
collapse iso `cofinalCodomainCollapseIso U : Ĥ²(G ⧸ U, ℤ) ≅ Ĥ²(Q, (ℤ^U)^N)` equals
the composite of the residual relabel `tateZDualGroupIso e 2` (`e = cofinalResidualQuotientEquiv U`)
with the double-quotient Zrep collapse `(tateCohomologyFunctor (2-0)).map
(cofinalResidualZrepCollapseIsoQ U).symm.hom`.  This is the pure change-of-group
content isolated by the codomain-path reconciliation. -/
-- blueprint.tex foundations:H-2-ab, foundations:conj (Prop. 1.18): two collapse isos agree
-- Long proof (≈110 lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: ≈15 lines re-enter the statement's instance context; the
--   rest transports both sides to `groupCohomology` through `tateCohomologyIsoGroupCohomology`
--   (`hstep1`, `hI`, the `map_comp` pair `hf1`/`hf2`) and compares the `groupCohomology.map`
--   composites (`hgc`), each step stated explicitly because the degree `2 - 0` vs `2` casts
--   block `simp`.
-- * Extract / fix a construction?  The degree-2 transport steps are instances of the landed
--   `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`; a Mathlib-side
--   `tateCohomologyFunctor` `@[simps]` API (upstream) would remove the declared seam and most
--   of the bookkeeping.
-- * Suboptimal or circular?  No.
theorem cofinalCodomainCollapseIso_eq_relabel_collapseQ (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
    letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
    (cofinalCodomainCollapseIso U).hom
      = (tateZDualGroupIso (cofinalResidualQuotientEquiv U) 2).hom
          ≫ (_root_.tateCohomologyFunctor (2 - (0 : ℤ))).map
              (cofinalResidualZrepCollapseIsoQ U).symm.hom := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  let : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  rw [show (_root_.tateCohomologyFunctor (2 - (0:ℤ))).map
      (cofinalResidualZrepCollapseIsoQ U).symm.hom
        = ((_root_.tateCohomologyFunctor (2:ℤ)).mapIso (cofinalResidualZrepCollapseIsoQ U).symm).hom
      from rfl, ← Iso.trans_hom]
  refine (Iso.inv_eq_inv (cofinalCodomainCollapseIso U)
    ((tateZDualGroupIso (cofinalResidualQuotientEquiv U) 2) ≪≫
      (_root_.tateCohomologyFunctor (2:ℤ)).mapIso (cofinalResidualZrepCollapseIsoQ U).symm)).1 ?_
  simp only [cofinalCodomainCollapseIso, tateZDualGroupIso, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
  rw [Iso.eq_comp_inv]
  have := neZero_twoSubToNat (le_refl (0 : ℤ))
  have hdeg2 : (((2 - (0 : ℤ)).toNat : ℤ)) = 2 - 0 := Int.toNat_of_nonneg (by omega)
  have hstep1 :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).symm
            (TateCohomology.infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G) (U : Subgroup G)
              (le_refl _)) (2 - (0:ℤ))).hom ≫
          (eqToIso (by rw [hdeg2])).inv ≫
            (tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
              (2 - (0:ℤ)).toNat).hom
        = (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants
                  (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2).hom ≫
            groupCohomology.map
              (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                  (le_refl _)).symm.toMonoidHom
              (TateCohomology.infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).hom 2 :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm
      (TateCohomology.infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G) (U : Subgroup G)
        (le_refl _)) 2
  rw [reassoc_of% hstep1]
  rw [← cancel_mono ((tateCohomologyIsoGroupCohomology
      (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) 2).hom)]
  erw [tateCohomologyFunctor_map_comp_isoGroupCohomology (cofinalResidualZrepCollapseIsoQ U).hom 2]
  have hI :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (TateCohomology.resTrivialIso (cofinalResidualQuotientEquiv U)) 2).hom ≫
          (tateCohomologyIsoGroupCohomology (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) 2).hom
        = (tateCohomologyIsoGroupCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2).hom ≫
            groupCohomology.map (cofinalResidualQuotientEquiv U).toMonoidHom
              (TateCohomology.resTrivialIso (cofinalResidualQuotientEquiv U)).hom 2 :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (cofinalResidualQuotientEquiv U)
      (TateCohomology.resTrivialIso (cofinalResidualQuotientEquiv U)) 2
  simp only [Category.assoc]
  rw [hI]
  simp only [Iso.inv_hom_id_assoc]
  have hgc :
      groupCohomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).symm.toMonoidHom
            (infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).hom 2 ≫
          (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).map
              (trivialQuotInvIso (U : Subgroup G)).hom ≫
            groupCohomology.map (cofinalResidualQuotientEquiv U).toMonoidHom
              (resTrivialIso (cofinalResidualQuotientEquiv U)).hom 2
        = (groupCohomology.functor ℤ ((G ⧸ (U : Subgroup G)) ⧸
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2).map
            (cofinalResidualZrepCollapseIsoQ U).hom := by
    have e1 : (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).map
          (trivialQuotInvIso (U : Subgroup G)).hom
        = groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
            (trivialQuotInvIso (U : Subgroup G)).hom 2 := rfl
    have e2 : (groupCohomology.functor ℤ ((G ⧸ (U : Subgroup G)) ⧸
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2).map
          (cofinalResidualZrepCollapseIsoQ U).hom
        = groupCohomology.map (MonoidHom.id _) (cofinalResidualZrepCollapseIsoQ U).hom 2 := rfl
    have hf1 := (groupCohomology.map_comp
      (A := (Rep.trivial ℤ G ℤ).quotientToInvariants (U : Subgroup G))
      (MonoidHom.id (G ⧸ (U : Subgroup G)))
      (cofinalResidualQuotientEquiv U).toMonoidHom (trivialQuotInvIso (U : Subgroup G)).hom
      (resTrivialIso (cofinalResidualQuotientEquiv U)).hom 2).symm
    have hf2 := (groupCohomology.map_comp
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm.toMonoidHom
      ((MonoidHom.id (G ⧸ (U : Subgroup G))).comp (cofinalResidualQuotientEquiv U).toMonoidHom)
      (infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G) (U : Subgroup G) (le_refl _)).hom
      ((Rep.resFunctor (cofinalResidualQuotientEquiv U).toMonoidHom).map
          (trivialQuotInvIso (U : Subgroup G)).hom
        ≫ (resTrivialIso (cofinalResidualQuotientEquiv U)).hom) 2).symm
    rw [e1, e2]
    rw [hf1, hf2]
    refine groupCohomology.map_congr ?_ ?_ 2
    · ext x
      exact (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm_apply_apply x
    · rfl
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun φ => (tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2).hom ≫ φ) hgc

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **STEP B (`-6`) codomain-path reconciliation.**  The f3 codomain bridge
`cofinalCodomainBridgeResidual U hAU` reads any `w` (the codomain of f2 = domain of
f3) the SAME way as the f2 bridged identity's RHS codomain path.  Both land in
`Additive (Group.Abelianization (G ⧸ U))`; the LHS is the single-quotient `G ⧸ U` path,
the RHS is the double-quotient `Q = (G ⧸ U) ⧸ N` path via
`cofinalResidualZrepCollapseIsoQ` + `charDual_Q` + `tnTargetDual (G := Q)` +
`abMapModule (cofinalResidualQuotientEquiv U)`.

This is exactly the RHS structure of
`cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged` with `f2 y` replaced by a
free `w`, so STEP B's assembly (`-6`) can turn the f3 codomain bridge into the
f2-identity RHS codomain path.  Proved from the group-iso naturality of
`tnTargetDual` (`tnTargetDual_naturality`), the two `characterModulePontryaginDualEquiv`
reconciliations, and the collapse-iso identity
`cofinalCodomainCollapseIso_eq_relabel_collapseQ`. -/
-- blueprint.tex tn:nakayama-tate, foundations:H-2-ab, def:finrec-rec (STEP B codomain)
-- Long proof (≈115 lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: ≈25 lines instance context and abbreviations, ≈35 lines
--   the two applied path evaluations `hLHS`/`hg` (explicit Pontryagin/character-module
--   unfoldings), ≈35 lines one `rw … show` reshaping the RHS; the mathematical steps are
--   `cofinalCodomainCollapseIso_eq_relabel_collapseQ` and `tnTargetDual_naturality`.
-- * Extract / fix a construction?  The collapse-iso identity is already extracted (above); the
--   path evaluations are specific to this bridge.
-- * Suboptimal or circular?  No.
theorem cofinalCodomainBridgeResidual_eq_f2IdentityCodomainPath (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (w : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - (0 : ℤ))).obj
            (Rep.quotientToInvariants
                (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    Multiplicative.toAdd (cofinalCodomainBridgeResidual U hAU w)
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
                  w)))) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  let : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  have : Finite ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2) :=
    TateCohomology.finite_tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2
  -- Abbreviations.
  set e := cofinalResidualQuotientEquiv U with he
  set Yc := (_root_.tateCohomologyFunctor (2 - (0 : ℤ))).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) with hYc
  have : Finite ↥Yc := TateCohomology.finite_tateCohomology _ _
  have : Finite ↥(tateCohomology
      (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) (2 - 0)) :=
    TateCohomology.finite_tateCohomology _ _
  -- The algebraic character on `Yc` corresponding to `w`.
  set φ : CharacterModule ↥Yc :=
    ((characterModulePontryaginDualEquiv ↥Yc).symm w).toAdd with hφ
  -- LHS: the single-quotient codomain path evaluated on `w`.
  have hLHS : Multiplicative.toAdd (cofinalCodomainBridgeResidual U hAU w)
      = (tnTargetDual (G := G ⧸ (U : Subgroup G))).hom
          (CharacterModule.dual (cofinalCodomainCollapseIso U).hom.hom φ) := by
    unfold cofinalCodomainBridgeResidual
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply,
      pontryaginDualLayerCongr_eq_charDual_congr]
    rw [MulEquiv.symm_apply_apply]
    rw [show (AddEquiv.toMultiplicative
          (tnTargetDual (G := G ⧸ (U : Subgroup G))).toLinearEquiv.toAddEquiv)
          (Multiplicative.ofAdd
            (CharacterModule.dual (cofinalCodomainCollapseIso U).hom.hom
              (Multiplicative.toAdd
                ((characterModulePontryaginDualEquiv ↥Yc).symm w))))
          = Multiplicative.ofAdd ((tnTargetDual (G := G ⧸ (U : Subgroup G))).toLinearEquiv
              (CharacterModule.dual (cofinalCodomainCollapseIso U).hom.hom φ)) from rfl]
    rw [toAdd_ofAdd, CategoryTheory.Iso.toLinearEquiv_apply]
  -- RHS: the double-quotient codomain path evaluated on `w`.
  have hg : ((characterModulePontryaginDualEquiv
        (tateCohomology
          (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) (2 - 0))).symm
      (PontryaginDual.map
          (multiplicativeCtsHom
            ((tateCohomologyFunctor (R := ℤ)
                (G := (G ⧸ (U : Subgroup G)) ⧸
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (2 - 0)).map
              (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom.toAddMonoidHom)
        w)).toAdd
      = CharacterModule.dual
          ((_root_.tateCohomologyFunctor (2 - (0 : ℤ))).map
            (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom φ := by
    rw [characterModulePontryaginDualEquiv_symm_naturality]
    rfl
  rw [hLHS]
  -- Rewrite the RHS's inner character via `hg`, then apply the collapse-iso identity
  -- and `tnTargetDual` naturality.
  conv_rhs =>
    rw [show (AddEquiv.toMultiplicative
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
                        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) (2 - 0)).map
                    (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom.toAddMonoidHom)
              w))
        = Multiplicative.ofAdd
            ((tnTargetDual (G := (G ⧸ (U : Subgroup G)) ⧸
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G))))).toLinearEquiv
              ((characterModulePontryaginDualEquiv
                  (tateCohomology
                    (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
                      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) (2 - 0))).symm
                (PontryaginDual.map
                    (multiplicativeCtsHom
                      ((tateCohomologyFunctor (R := ℤ)
                          (G := (G ⧸ (U : Subgroup G)) ⧸
                            ((U : Subgroup G).map
                              (QuotientGroup.mk' (U : Subgroup G)))) (2 - 0)).map
                        (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom.toAddMonoidHom)
                  w)).toAdd) from rfl]
  rw [toAdd_ofAdd, CategoryTheory.Iso.toLinearEquiv_apply, hg]
  -- Abbreviate the double-quotient collapse character `X = dual g' φ`.
  set X : CharacterModule (tateCohomology
      (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) (2 - 0)) :=
    (CharacterModule.dual
      ((_root_.tateCohomologyFunctor (2 - (0 : ℤ))).map
        (cofinalResidualZrepCollapseIsoQ U).symm.hom).hom) φ with hX
  -- Reduce the LHS character to `charModuleTateZMap e 2 X` via the collapse-iso identity.
  have key : (CharacterModule.dual (cofinalCodomainCollapseIso U).hom.hom) φ
      = (charModuleTateZMap e 2).hom X := by
    have hAeq := congrArg ModuleCat.Hom.hom (cofinalCodomainCollapseIso_eq_relabel_collapseQ U)
    rw [ModuleCat.hom_comp] at hAeq
    rw [charModuleTateZMap, ModuleCat.ofHom_apply, hX, hAeq, CharacterModule.dual_comp]
    rfl
  rw [key]
  -- Both sides are now `tnTargetDual` (over the appropriate group) of `charModuleTateZMap`/id;
  -- close by the group-iso naturality of `tnTargetDual`.
  have happ := congrArg (fun m => (ConcreteCategory.hom m) X) (tnTargetDual_naturality e)
  exact happ

end ClassFieldTheory
