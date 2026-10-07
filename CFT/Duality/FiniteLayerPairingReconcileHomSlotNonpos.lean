/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.NakayamaPairingGroupIso
import CFT.ClassFormations.CofinalLayerHomTNNonposApply
import CFT.ClassFormations.CofinalLayerF2Collapse

/-!
# Hom-slot (`f1`) coefficient reconciliation for the residual collapse (`i ≤ 0`)

This module discharges child `dual-4-3-1-3-1-3-1-3-2-1`: the NT-side Hom-slot
class fed to the first slot of the residual `nakayamaPairing` over
`Q = (G ⧸ U) ⧸ N` (`N = U.map (mk' U)`) is the group-iso transport of the
theta-side Hom-slot class over `Γ = G ⧸ U`.

With
* `e := cofinalResidualQuotientEquiv U : Q ≃* Γ`,
* `φB := cofinalResidualLayerCollapseIso A U : (A^U)^N ≅ Rep.res e (A^U)`,
* `φC := cofinalResidualLayerCollapseIso C U : (C^U)^N ≅ Rep.res e (C^U)`,
* `φA := (ihomResGen e φB φC).symm : Rep.res e (Hom(A^U,C^U)) ≅ Hom((A^U)^N,(C^U)^N)`,

and `P := tateCohomologyIsoOfCompatiblePair e φA i`, the deliverable is the
assembly-consumed identity
```
P.inv.hom (NT_hom) = theta_hom
```
where `P.inv` is exactly the group-iso factor
`nakayamaPairing_compatiblePair_groupIso` puts on the first (Hom) slot.

## Route

The element identity is equivalent to the categorical iso identity
`R ≪≫ L = M ≪≫ P` on Tate-cohomology `Iso`s, where
* `R := homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl) i`
  (`cofinalNonposReductionFactor`, multiplicative packaging),
* `L := (tateCohomologyFunctor i).mapIso lN`,
  `lN := homFixedRepIso (A^U) (C^U) N (cofinalResidualTrivialAction A U)`
  (`cofinalLayerCoeffEquiv`, multiplicative packaging),
* `M := (tateCohomologyFunctor i).mapIso mAC`,
  `mAC := homFixedRepIso A C U htriv`.

`R.symm`, `M`, `P` fuse (via `tateCohomologyIsoOfCompatiblePair_trans` twice and
`tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso`) into a single compatible-pair
iso on the composite group iso `(e.trans (refl Γ)).trans ê`, which
`tateCohomologyIsoOfCompatiblePair_congr_group` reduces to `L` given
* `he : (e.trans (refl Γ)).trans ê = MulEquiv.refl Q`
  (`e = ê.symm`, so `e.trans ê = refl`), and
* `hφ`: the carrier-level `ℤ`-linear-map identity of the two `Hom`-coefficient
  isos (deferred to child `dual-4-3-1-3-1-3-1-3-2-1-1`).

`blueprint.tex cf:nakayama-tate-profinite`, `eq:finrec-infl-gamma`.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.ProfiniteCohomology (IsFixedBy)
open CFT.FiniteReciprocity CFT.ClassFormations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Hom-slot (`f1`) reconciliation, `i ≤ 0`.**  The NT-side Hom class fed to the
first slot of the residual `nakayamaPairing` over `Q = (G ⧸ U) ⧸ N` is the
`φA`-transport (the group-iso factor of `nakayamaPairing_compatiblePair_groupIso`)
of the theta-side Hom class over `Γ = G ⧸ U`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Hom-slot residual reconciliation)
theorem cofinalNonposHomSlotReconcile
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (z : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
    letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
    haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
    letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
    (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (ihomResGen (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso A U)
          (cofinalResidualLayerCollapseIso C U)).symm i).inv.hom
      (Multiplicative.toAdd
        (cofinalLayerCoeffEquiv
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
          (cofinalResidualTrivialAction A U) i
          (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z))))
      = ((_root_.tateCohomologyFunctor i).map
          (homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom z := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  -- The categorical iso identity `R ≪≫ L = M ≪≫ P` underlying the element identity.
  have key :
      homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i ≪≫
          cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i
        = (_root_.tateCohomologyFunctor i).mapIso
              (homFixedRepIso A C U (fun u a => hAU a u u.2)) ≪≫
            Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i := by
    -- Reduce `R ≪≫ L = M ≪≫ P` to `L = R.symm ≪≫ M ≪≫ P`, and fuse `R.symm`, `M`, `P`
    -- into a single compatible-pair iso via `_trans` (twice) + `_refl_eq_mapIso`.
    have hL :
        cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i
          = (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).symm ≪≫
              (_root_.tateCohomologyFunctor i).mapIso
                (homFixedRepIso A C U (fun u a => hAU a u u.2)) ≪≫
              Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
                (ihomResGen (cofinalResidualQuotientEquiv U)
                  (cofinalResidualLayerCollapseIso A U)
                  (cofinalResidualLayerCollapseIso C U)).symm i := by
      rw [homLayerCoeffReductionCohomologyIso, Iso.symm_symm_eq,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_trans,
        ← Foundations.tateCohomologyIsoOfCompatiblePair_trans]
      -- LHS `cofinalLayerCoeffRepIso` is the identity-relabel compatible pair on the
      -- residual layer coefficient iso `lN` (`cofinalLayerCoeffRepIso_eq_reflPair`).
      rw [cofinalLayerCoeffRepIso_eq_reflPair]
      -- `_congr_group`: the two compatible pairs agree because the group isos agree
      -- (`he : refl Q = g`, since `e = ê.symm`) and the coefficient isos agree on the
      -- underlying `ℤ`-linear map (`hφ`, the residual Hom-coefficient carrier identity).
      refine Foundations.tateCohomologyIsoOfCompatiblePair_congr_group _ _ i ?he ?hφ
      case he =>
        -- `refl Q = ((e.trans (refl Γ)).trans ê)`.  Collapse the middle `refl Γ`
        -- (`e.trans refl = e`, `MulEquiv.ext`); then `e = ê.symm` (both are
        -- `quotientQuotientEquivQuotient U U _`, the `≤`-arg being proof-irrelevant),
        -- so `e.trans ê = refl` by `self_trans_symm`.
        symm
        have h1 : (cofinalResidualQuotientEquiv U).trans
              (MulEquiv.refl (G ⧸ (U : Subgroup G))) = cofinalResidualQuotientEquiv U :=
          MulEquiv.ext (fun _ => rfl)
        rw [h1]
        show (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).trans
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).symm = MulEquiv.refl _
        exact MulEquiv.self_trans_symm _
      case hφ =>
        -- The carrier-level `Hom`-coefficient identity: the RHS coefficient composite
        -- `χ'` (`homLayerCoeffReductionIso.symm ≫ homFixedRepIso A C U ≫ ihomResGen.symm`,
        -- with all `res`/`Iso.refl` legs identity on vectors) equals the residual
        -- layer coefficient iso `lN = homFixedRepIso (A^U) (C^U) N`.  Both restrict an
        -- `N`-fixed hom `A^U → C^U` to `(A^U)^N → (C^U)^N`.
        letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
        letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
        letI : Module ℤ (↑(Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
              (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
            (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
          (Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
              (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
            (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
        letI : Module ℤ (↑((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
          ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
        refine LinearMap.ext fun x => ?_
        refine LinearMap.ext fun aa => ?_
        refine Subtype.ext ?_
        refine Subtype.ext ?_
        rfl
    rw [hL, Iso.self_symm_id_assoc]
  -- Element derivation: strip the `Multiplicative` packaging, then apply `key`.
  -- Step 1: the NT `Hom` class is `(R ≫ L).hom z` on the underlying carriers.
  have hstep :
      Multiplicative.toAdd
          (cofinalLayerCoeffEquiv
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i
            (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z)))
        = (cofinalLayerCoeffRepIso
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i).hom.hom
            ((homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom.hom z) := by
    rw [cofinalLayerCoeffEquiv_eq_mapIso]
    rfl
  rw [hstep]
  -- Step 2: `R.hom ≫ L.hom = M.hom ≫ P.hom` from `key`.
  have hkeyhom :
      (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom
          ≫ (cofinalLayerCoeffRepIso
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
              (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
              (cofinalResidualTrivialAction A U) i).hom
        = ((_root_.tateCohomologyFunctor i).mapIso
              (homFixedRepIso A C U (fun u a => hAU a u u.2))).hom
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i).hom := by
    have := congrArg Iso.hom key
    simpa only [Iso.trans_hom] using this
  -- Step 3: reassemble and cancel `P.hom ≫ P.inv`.
  have hLR :
      (cofinalLayerCoeffRepIso
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
            (cofinalResidualTrivialAction A U) i).hom.hom
          ((homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom.hom z)
        = (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
              (ihomResGen (cofinalResidualQuotientEquiv U)
                (cofinalResidualLayerCollapseIso A U)
                (cofinalResidualLayerCollapseIso C U)).symm i).hom.hom
            (((_root_.tateCohomologyFunctor i).mapIso
                (homFixedRepIso A C U (fun u a => hAU a u u.2))).hom.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hkeyhom, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  rw [hLR]
  -- `P.inv.hom (P.hom.hom (M.hom.hom z)) = M.hom.hom z`.
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
      (ihomResGen (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso A U)
        (cofinalResidualLayerCollapseIso C U)).symm i).hom_inv_id]
  rfl

end CFT.Duality
