/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeReconcile

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeStepA

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeBridge


/-!
# Honest (hfixC-free) nonpos primal deflation match — TARGET EQUATION assembly
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-3`)

ASSEMBLY layer of the honest hfixC-free nonpos primal deflation match (parent
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1`).  It states and proves the
TARGET EQUATION `cofinalNonposHomSideLayerResidualPrimalMatchHfixCFree`, the honest,
`IsFixedBy C`-free analogue of the Route-1 primal match
`cofinalNonposHomSideLayerResidualPrimalMatch`
(`CFT/ClassFormations/CofinalLayerHomTNNonposResidualPrimalMatch.lean`), carrying
ONLY `hfixA = IsFixedBy A (V : Subgroup G)`.

## The equation

With `Mconj` the Route-1 LHS chain
`eL_W.inv ≫ f1_W.inv ≫ tateProfiniteTransition (ihom A C) ≫ f1_V.hom ≫ eL_V.hom`
and `ψ_tate = nonposCoeffTransportTateMor` the honest coefficient-transport MORPHISM,

  `map(resIhomIso q̄ Apar Cpar).inv ≫ finiteHeartHomDeflation Cpar q̄ hq̄ Apar i hi
     = ψ_tate ≫ Mconj`

(both `Ĥⁱ(ihom (res q̄ Apar)(res q̄ Cpar)) ⟶ Ĥⁱ(ihom Apar Cpar)`).

## Proof route (mechanical assembly of the honest constituents)

Mirroring the Route-1 proof, but using the honest STEP-A *naturality square*
`nonposHomHfixCFreeDeflStepANatSquare` (child `-1-1-3-A`) instead of the Route-1
iso factorization (which needs `hfixC`):

* Unfold `finiteHeartHomDeflation`, `tateProfiniteTransition_eq`.
* `rw [nonposHomMidDeflationRecon]` (honest-clean MID) to split the middle
  deflation `D_src` into `CP(refl, midCollapse).hom ≫ D_mid ≫ CP(midQuot, midLayerCompat).inv`.
* `rw [reassoc_of% <PRE>]` (child `-2-1`) folds the honest source prefix
  `ψ_tate ≫ eL_W.inv ≫ f1_W.inv ≫ CP(refl, mid).hom` into
  `map(resIhomIso).inv ≫ map(collapseMor) ≫ CP(e, refl).inv`.
* The PURE group-relabel `deflation_compatiblePair_naturality_general` at
  `φ = Iso.refl` rewrites `CP(e, refl).inv ≫ D_mid` into
  `D_e ≫ CP(eQ, refl).inv`, where `D_e = deflation (res e (ihom A^W C^W)) q̄.ker`.
* The honest STEP-A SQUARE moves `map(collapseMor) ≫ D_e` back to
  `deflation (res q̄ (ihom Apar Cpar)) q̄.ker ≫ map(φ^{q̄.ker})`.
* `rw [<POST>]` (child `-2-2`) folds the honest target suffix, closing against the
  `finiteHeartHomDeflation` output leg `CP(kerQuot, resFixedTriv).inv`.

CONSTRAINTS.  Compile with `lake build`; no new axioms; no `IsFixedBy C`
consumption; `ClassFormations`-local (no `CFT/Duality/` import); `[Module.Finite ℤ A]`,
`[Module.Free ℤ A]`.  Coeff reps pinned to universe `0` (ELABORATION.md technique
6/10/12).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Pin the coefficient reps to universe `0` (ELABORATION.md technique 6), as Route-1.
variable (A C : Rep.{0, 0, 0} ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

/-- Local copy of the Route-1 `private` helper `fixedRep_apply_eq_one_of_fixedBy`,
needed to spell the `htriv` layer-triviality side goals of `cofinalLayerCoeffRepIso`
identically to Route-1/PRE/POST so the reconcile lemmas rewrite. -/
private theorem fixedRep_apply_eq_one_of_fixedBy {k H : Type} [CommRing k] [Group H]
    (A : Rep k H) {W V : Subgroup H} [W.Normal]
    (hfix : IsFixedBy A V) (s : H ⧸ W) (hs : s ∈ TateCohomology.quotOfQuot W V) :
    (Rep.quotientToInvariants A W).ρ s = 1 := by
  obtain ⟨u, hu, hval⟩ := hs
  refine LinearMap.ext fun x => ?_
  change (Rep.quotientToInvariants A W).ρ s x = x
  apply Subtype.ext
  rw [show s = QuotientGroup.mk' W u from hval.symm]
  change A.ρ u (x : A.V) = (x : A.V)
  exact hfix (x : A.V) u hu

set_option maxHeartbeats 400000 in
-- the doubly-fixed residual carriers of the deflation core: 200000 times out at `whnf`
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Honest (hfixC-free) deflation-core reconciliation** — the residual obligation
of the honest primal deflation match after the machine-checked front-half assembly
(unfold + honest MID `nonposHomMidDeflationRecon` + honest PRE
`cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePRE`).

It is the pure deflation-transport core: the abstract reduced-quotient deflation
`deflation (res q̄ (ihom Apar Cpar)) q̄.ker` (with the `finiteHeartHomDeflation`
output leg `CP(kerQuot, resFixedTriv).inv`) reconciled with the honest collapse
morphism transport, the middle profinite deflation `D_mid`, and the honest V-side
POST suffix.  It combines the honest STEP-A naturality SQUARE
`nonposHomHfixCFreeDeflStepANatSquare`, the PURE group-relabel
`deflation_compatiblePair_naturality_general` at `φ = Iso.refl`, and the honest POST
reconciliation `cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePOST` (all
`hfixC`-free).  The `ihom A^W C^W`-side coefficient transport reconciliation (the ψ
and W-side eL/f1 packaging) has already been discharged and consumed by PRE, so this
residual is strictly smaller than the full match. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Route 2, hfixC-free deflation core);
-- profinite-cohom:deflation; foundations:inf-res (Prop. 1.29)
-- Long proof (≈135 lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: ≈15 lines re-enter the statement's instance context,
--   ≈20 lines instantiate the four honest constituents (STEP-A square, pure relabel, bridge,
--   POST) with their explicit arguments, ≈45 lines `set` the recurring deflations, `map`s and
--   compatible-pair isos as named atoms; the rest is category algebra over those atoms.
-- * Extract / fix a construction?  The constituents are already extracted (the `…StepA`,
--   `…Bridge`, `…Reconcile` modules); what remains is their telescoping, specific to this
--   five-iso configuration.  No general lemma would be shorter than its instantiation here.
-- * Suboptimal or circular?  No; mirrors the Route-1 primal match, `hfixC`-free.
theorem nonposHomHfixCFreeDeflCoreRecon (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
    letI : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    ContinuousCohomology.deflation
          (Rep.res (cofinalNonposReducedQuot V W hVW)
            ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
          (cofinalNonposReducedQuot V W hVW).ker i hi
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
              (cofinalNonposReducedQuot_surjective V W hVW))
            (resFixedTrivIso (cofinalNonposReducedQuot V W hVW)
              (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
                (cofinalNonposReducedQuot_surjective V W hVW))
              (kerQuotEquiv_mk (cofinalNonposReducedQuot V W hVW)
                (cofinalNonposReducedQuot_surjective V W hVW))
              ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) i).inv
      = (_root_.tateCohomologyFunctor i).map (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
            (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
              ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                  (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv
        ≫ ContinuousCohomology.deflation ((Rep.ihom
              (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G)))
            (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) i hi
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair (nonposHomMidQuotEquiv V W hVW)
            (nonposHomMidLayerCompatIso A C V W hVW hfixA) i).inv
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW).symm
            (TateCohomology.infTransCoeffIso ((Rep.ihom A).obj C)
              (W : Subgroup G) (V : Subgroup G) hVW) i).hom
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G))
                (Rep.quotientToInvariants C (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
              rw [h]; rfl) i).hom := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
  let : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  -- The four honest, `hfixC`-free constituents (all already built and consumed elsewhere).
  have hstepA := nonposHomHfixCFreeDeflStepANatSquare A C i hi V W hVW hfixA
  have hpure := deflation_compatiblePair_naturality_general
    (cofinalResidualQuotientEquiv W)
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
        (Rep.quotientToInvariants C (W : Subgroup G)))
    (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
      ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G))))
    (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
      ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))))
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalNonposReducedQuot V W hVW).ker
    (residualNonposHomKer_eq_comap V W hVW)
    (residualNonposHomQuotEquiv V W hVW)
    (residualNonposHomBridgeIso A C V W hVW hfixA)
    (by ext g; rfl)
    (fun x => (residualNonposHomBridgeIso_hom_apply_coe A C V W hVW hfixA x).trans rfl)
    i hi
  have hbridge := nonposHomHfixCFreeDeflBridge A C i V W hVW hfixA
  have hpost := cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePOST A C i V W hVW hfixA
  -- Abbreviate the recurring reps, deflations, `map`s and compatible-pair Tate isos so
  -- the residual reconciliation is pure category algebra over named atoms.
  set Apar := Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hApar
  set Cpar := Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hCpar
  set MW := (Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G)) with hMW
  set Dsrc := ContinuousCohomology.deflation (Rep.res
      (cofinalNonposReducedQuot V W hVW) ((Rep.ihom Apar).obj Cpar))
    (cofinalNonposReducedQuot V W hVW).ker i hi with hDsrc
  set Dmid := ContinuousCohomology.deflation MW (TateCohomology.quotOfQuot (W : Subgroup G)
      (V : Subgroup G)) i hi with hDmid
  set DeA := ContinuousCohomology.deflation (Rep.res
      (cofinalResidualQuotientEquiv W).toMonoidHom MW)
    (cofinalNonposReducedQuot V W hVW).ker i hi with hDeA
  set mcol := (_root_.tateCohomologyFunctor i).map
    (residualNonposHomCollapseCoeffMor A C V W hVW hfixA) with hmcol
  set mqk := (_root_.tateCohomologyFunctor i).map
    ((Rep.quotientToInvariantsFunctor (k := ℤ) (cofinalNonposReducedQuot V W hVW).ker).map
      (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)) with hmqk
  set mlayer := (_root_.tateCohomologyFunctor i).map
    (residualNonposHomLayerCompatMor A C V W hVW hfixA) with hmlayer
  set CPe := TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
    (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom MW)) i with hCPe
  set CPeQφQ := TateCohomology.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv
      V W hVW)
    (residualNonposHomBridgeIso A C V W hVW hfixA) i with hCPeQφQ
  set CPQ := TateCohomology.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
    (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
      (Rep.quotientToInvariants MW
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))))) i with hCPQ
  set CPmid := TateCohomology.tateCohomologyIsoOfCompatiblePair (nonposHomMidQuotEquiv V W hVW)
    (nonposHomMidLayerCompatIso A C V W hVW hfixA) i with hCPmid
  set CPiT := TateCohomology.tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW).symm
    (TateCohomology.infTransCoeffIso ((Rep.ihom A).obj C)
      (W : Subgroup G) (V : Subgroup G) hVW) i with hCPiT
  set f1V := homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i with hf1V
  set eLV := cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
    (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C (V : Subgroup G))
    (fun u a => by
      have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
        (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
      rw [h]; rfl) i with heLV
  set Cker := TateCohomology.tateCohomologyIsoOfCompatiblePair
    (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
      (cofinalNonposReducedQuot_surjective V W hVW))
    (resFixedTrivIso (cofinalNonposReducedQuot V W hVW)
      (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
        (cofinalNonposReducedQuot_surjective V W hVW))
      (kerQuotEquiv_mk (cofinalNonposReducedQuot V W hVW)
        (cofinalNonposReducedQuot_surjective V W hVW))
      ((Rep.ihom Apar).obj Cpar)) i with hCker
  -- Restate the four constituents against the abbreviated atoms.  Term-mode `:=`
  -- elaborates at full defeq, absorbing the `letI` `Fintype`/proof-term differences
  -- between each lemma's statement and this context (which plain `set`-folding misses).
  have hstepA2 : Dsrc ≫ mqk = mcol ≫ DeA := hstepA
  have hpure2 : Dmid ≫ CPeQφQ.hom = CPe.hom ≫ DeA := hpure
  have hbridge2 : mlayer = mqk ≫ CPeQφQ.inv ≫ CPQ.hom := hbridge
  have hpost2 : eLV.inv ≫ f1V.inv ≫ CPiT.inv ≫ CPmid.hom
      = Cker.hom ≫ mlayer ≫ CPQ.inv := hpost
  -- STEP 3 (PURE), rearranged: `CPe.inv ≫ Dmid ≫ CPeQφQ.hom = DeA`.
  have hpure' : CPe.inv ≫ Dmid ≫ CPeQφQ.hom = DeA := by
    rw [hpure2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- STEP 5 assembly (G''): `Dsrc ≫ mlayer = mcol ≫ CPe.inv ≫ Dmid ≫ CPQ.hom`.
  have hG : Dsrc ≫ mlayer = mcol ≫ CPe.inv ≫ Dmid ≫ CPQ.hom := by
    -- All joins are built with `congrArg`/`Category.assoc` in term mode: `rw`ing a
    -- constituent whose codomain is only *definitionally* (not syntactically) equal to the
    -- rewrite site inserts an `Eq.mpr` cast that then blinds `Category.assoc`/`simp`.
    -- `congrArg` pins the composition's middle object via the applied function, so the
    -- final reassociation runs on a cast-free term.
    have s1 : Dsrc ≫ mlayer = Dsrc ≫ mqk ≫ CPeQφQ.inv ≫ CPQ.hom :=
      congrArg (Dsrc ≫ ·) hbridge2
    have lastStep :
        (mcol ≫ DeA) ≫ CPeQφQ.inv ≫ CPQ.hom = mcol ≫ CPe.inv ≫ Dmid ≫ CPQ.hom :=
      calc (mcol ≫ DeA) ≫ CPeQφQ.inv ≫ CPQ.hom
          = mcol ≫ DeA ≫ CPeQφQ.inv ≫ CPQ.hom := Category.assoc _ _ _
        _ = mcol ≫ (CPe.inv ≫ Dmid ≫ CPeQφQ.hom) ≫ CPeQφQ.inv ≫ CPQ.hom :=
              congrArg (mcol ≫ ·) (congrArg (· ≫ CPeQφQ.inv ≫ CPQ.hom) hpure'.symm)
        _ = mcol ≫ CPe.inv ≫ Dmid ≫ CPQ.hom := by
              rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    calc Dsrc ≫ mlayer
        = Dsrc ≫ mqk ≫ CPeQφQ.inv ≫ CPQ.hom := s1
      _ = (Dsrc ≫ mqk) ≫ CPeQφQ.inv ≫ CPQ.hom := (Category.assoc _ _ _).symm
      _ = (mcol ≫ DeA) ≫ CPeQφQ.inv ≫ CPQ.hom :=
            congrArg (· ≫ CPeQφQ.inv ≫ CPQ.hom) hstepA2
      _ = mcol ≫ CPe.inv ≫ Dmid ≫ CPQ.hom := lastStep
  -- POST telescoping: `Cker.hom ≫ (mlayer ≫ CPQ.inv ≫ T) = 𝟙`.
  have htel : Cker.hom ≫ mlayer ≫ CPQ.inv ≫ CPmid.inv ≫ CPiT.hom ≫ f1V.hom ≫ eLV.hom = 𝟙 _ := by
    slice_lhs 1 3 => rw [← hpost2]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id]
  -- STEP 2 (POST, inverted) as `(★)`: `mlayer ≫ CPQ.inv ≫ T = Cker.inv`.
  have hstar : mlayer ≫ CPQ.inv ≫ CPmid.inv ≫ CPiT.hom ≫ f1V.hom ≫ eLV.hom = Cker.inv := by
    rw [← Category.id_comp (mlayer ≫ CPQ.inv ≫ CPmid.inv ≫ CPiT.hom ≫ f1V.hom ≫ eLV.hom),
      ← Iso.inv_hom_id Cker, Category.assoc, htel, Category.comp_id]
  -- Final combine: insert `CPQ.hom ≫ CPQ.inv`, fold via `G''`, then `(★)`.
  rw [← Iso.hom_inv_id_assoc CPQ (CPmid.inv ≫ CPiT.hom ≫ f1V.hom ≫ eLV.hom)]
  slice_rhs 1 4 => rw [← hG]
  simp only [Category.assoc]
  rw [hstar]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Honest (hfixC-free) nonpos primal deflation match** (TARGET EQUATION), the
`IsFixedBy C`-free analogue of `cofinalNonposHomSideLayerResidualPrimalMatch`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Route 2, hfixC-free primal match);
-- tn:nakayama-tate (dual form); foundations:inf-res (Prop. 1.29)
theorem cofinalNonposHomSideLayerResidualPrimalMatchHfixCFree (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : Fintype ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    letI : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
    (_root_.tateCohomologyFunctor i).map
          (resIhomIso (cofinalNonposReducedQuot V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
        ≫ finiteHeartHomDeflation
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (cofinalNonposReducedQuot V W hVW)
            (cofinalNonposReducedQuot_surjective V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) i hi
      = nonposCoeffTransportTateMor A C V W hVW hfixA i
        ≫ (cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
            (Rep.quotientToInvariants A (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
                (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
              rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ tateProfiniteTransition ((Rep.ihom A).obj C) hVW i hi
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G))
                (Rep.quotientToInvariants C (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
              rw [h]; rfl) i).hom := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  let : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
  rw [finiteHeartHomDeflation, tateProfiniteTransition_eq, nonposCoeffTransportTateMor_eq,
    nonposHomMidDeflationRecon A C i hi V W hVW hfixA]
  simp only [Category.assoc]
  rw [reassoc_of% (cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePRE A C i V W hVW hfixA)]
  -- Residual deflation-core reconciliation (child `…-3-B`): honest STEP-A square +
  -- PURE relabel + honest POST.  The ψ/eL_W/f1_W W-side packaging is already consumed
  -- by the PRE rewrite above; only the deflation core remains.  `Category.assoc`
  -- aligns the `reassoc_of% PRE` grouping with the right-associated core statement.
  -- `tateSurjDeflation` (the body of `finiteHeartHomDeflation`) is first exposed through its
  -- API lemma, so the core statement matches syntactically.
  rw [tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv, deflCoeffIso_eq,
    nonposHomHfixCFreeDeflCoreRecon A C i hi V W hVW hfixA]

end ClassFieldTheory
