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
  isos (proved by vector-level extensionality).

The iso identity is `cofinalNonposHomSlotReconcile_iso`, `he` is
`cofinalResidualQuotientEquiv_trans_symm`, and the element identity
`cofinalNonposHomSlotReconcile` is read off the iso identity.

`blueprint.tex cf:nakayama-tate-profinite`, `eq:finrec-infl-gamma`.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.ProfiniteCohomology (IsFixedBy)
open CFT.FiniteReciprocity CFT.ClassFormations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The residual group iso is inverse to Noether-III's inverse.**  The residual quotient
equivalence `e = cofinalResidualQuotientEquiv U : (G ⧸ U) ⧸ N ≃* G ⧸ U` followed by
`ê = (quotientQuotientEquivQuotient U U _).symm` (the group iso of
`homLayerCoeffReductionCohomologyIso` at `W = U`) is the identity. -/
theorem cofinalResidualQuotientEquiv_trans_symm (U : OpenNormalSubgroup G) :
    (cofinalResidualQuotientEquiv U).trans
        (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm = MulEquiv.refl _ := by
  ext x
  induction x using QuotientGroup.induction_on with | H y => ?_
  induction y using QuotientGroup.induction_on with | H g => ?_
  rw [MulEquiv.trans_apply, cofinalResidualQuotientEquiv_mk,
    QuotientGroup.quotientQuotientEquivQuotient_symm_mk, MulEquiv.refl_apply]

-- Proof length (~60 lines): necessary as written.  Half of it is the four `Module ℤ := ….hV2`
-- instances that the `LinearMap.ext` step on `Rep.res`/`ihom` carriers needs on rc3
-- (`BUMP.md` §A.1; without them: "synthesized type class instance is not definitionally equal",
-- and `ext` finds no extensionality lemma).  Extracted already: the element derivation
-- (`cofinalNonposHomSlotReconcile`, the port-source proof was 160 lines in one block) and the
-- group-iso identity (`cofinalResidualQuotientEquiv_trans_symm`).  Extracting the coefficient
-- identity `hφ` would restate the `_trans` composite coefficient iso (~15 lines) for a single
-- use.  The strategy (fuse into one compatible pair, then `_congr_group`) is direct, not circular.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The iso identity behind `cofinalNonposHomSlotReconcile`.**  On Tate cohomology,
`R ≪≫ L = M ≪≫ P` with `R` the coefficient reduction (`homLayerCoeffReductionCohomologyIso`),
`L` the residual layer coefficient iso (`cofinalLayerCoeffRepIso`), `M` the `homFixedRepIso`
transport and `P` the compatible-pair iso on `ihomResGen`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Hom-slot residual reconciliation)
theorem cofinalNonposHomSlotReconcile_iso (A C : Rep ℤ G) (i : ℤ)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))] :
    homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i ≪≫
        cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (A.quotientToInvariants (U : Subgroup G)) (C.quotientToInvariants (U : Subgroup G))
          (cofinalResidualTrivialAction A U) i
      = (_root_.tateCohomologyFunctor i).mapIso
            (homFixedRepIso A C U (fun u a => hAU a u u.2)) ≪≫
          Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (ihomResGen (cofinalResidualQuotientEquiv U)
              (cofinalResidualLayerCollapseIso A U)
              (cofinalResidualLayerCollapseIso C U)).symm i := by
  -- Reduce `R ≪≫ L = M ≪≫ P` to `L = R.symm ≪≫ M ≪≫ P`, then fuse `R.symm`, `M`, `P` into a
  -- single compatible-pair iso via `_trans` (twice) + `_refl_eq_mapIso`.
  refine Eq.trans ?_ (Iso.self_symm_id_assoc
    (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i) _)
  congr 1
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
    rw [h1, cofinalResidualQuotientEquiv_trans_symm]
  case hφ =>
    -- The carrier-level `Hom`-coefficient identity: the RHS coefficient composite
    -- `χ'` (`homLayerCoeffReductionIso.symm ≫ homFixedRepIso A C U ≫ ihomResGen.symm`,
    -- with all `res`/`Iso.refl` legs identity on vectors) equals the residual
    -- layer coefficient iso `lN = homFixedRepIso (A^U) (C^U) N`.  Both restrict an
    -- `N`-fixed hom `A^U → C^U` to `(A^U)^N → (C^U)^N`.
    let : Module ℤ (↑(Rep.quotientToInvariants (A.quotientToInvariants (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (A.quotientToInvariants (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
    let : Module ℤ (↑(Rep.quotientToInvariants (C.quotientToInvariants (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (C.quotientToInvariants (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).hV2
    let : Module ℤ (↑(Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
          (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (A.quotientToInvariants (U : Subgroup G))).obj
          (C.quotientToInvariants (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
      (Rep.res (MulEquiv.refl ((G ⧸ (U : Subgroup G)) ⧸
          (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (A.quotientToInvariants (U : Subgroup G))).obj
          (C.quotientToInvariants (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
    let : Module ℤ (↑((Rep.ihom
          (Rep.quotientToInvariants (A.quotientToInvariants (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
        (Rep.quotientToInvariants (C.quotientToInvariants (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
      ((Rep.ihom (Rep.quotientToInvariants (A.quotientToInvariants (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).obj
        (Rep.quotientToInvariants (C.quotientToInvariants (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hV2
    refine LinearMap.ext fun x => ?_
    refine LinearMap.ext fun aa => ?_
    refine Subtype.ext ?_
    refine Subtype.ext ?_
    rfl

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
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
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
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
          (A.quotientToInvariants (U : Subgroup G)) (C.quotientToInvariants (U : Subgroup G))
          (cofinalResidualTrivialAction A U) i
          (cofinalNonposReductionFactor A i hi U hAU (Multiplicative.ofAdd z))))
      = ((_root_.tateCohomologyFunctor i).map
          (homFixedRepIso A C U (fun u a => hAU a u u.2)).hom).hom z := by
  classical
  have key := cofinalNonposHomSlotReconcile_iso A C i U hAU
  have h := congrArg (fun φ => φ.hom.hom z) key
  simp only [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [cofinalLayerCoeffEquiv_eq_mapIso]
  change (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
      (ihomResGen (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso A U)
        (cofinalResidualLayerCollapseIso C U)).symm i).inv.hom
    ((cofinalLayerCoeffRepIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
        (A.quotientToInvariants (U : Subgroup G)) (C.quotientToInvariants (U : Subgroup G))
        (cofinalResidualTrivialAction A U) i).hom.hom
      ((homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).hom.hom z)) = _
  rw [h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, Functor.mapIso_hom,
    ModuleCat.hom_id, LinearMap.id_apply]

end CFT.Duality
