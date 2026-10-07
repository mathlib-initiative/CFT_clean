/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeDefs

/-!
# Honest (hfixC-free) PRE reconciliation lemma for the nonpos deflation transport
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-2-1`)

RECONCILE layer of the honest hfixC-free nonpos primal deflation match.  It supplies
the honest, `IsFixedBy C`-free PRE reconciliation lemma
(`cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePRE`), the honest analogue of
the Route-1 STEP-B lemma `cofinalNonposHomSideLayerResidualPrimalMatchPRE`
(`CFT/ClassFormations/CofinalLayerHomTNNonposResidualPrimalMatch.lean`), carrying
ONLY `hfixA = IsFixedBy A (V : Subgroup G)`.

## Shape (co-verified against the assembly `…-3`)

The parent-deliverable text describes the honest RHS as `ψ_tate ≫ <honest transport>`
with `ψ_tate = nonposCoeffTransportTateMor`.  Read literally that does not typecheck:
`ψ_tate : Ĥⁱ(ihom (res q̄ Apar)(res q̄ Cpar)) → Ĥⁱ(ihom A^W-par C^W-par)` while the
honest collapse-morphism transport begins at `Ĥⁱ(res q̄ (ihom Apar Cpar))`.  Matching
the assembly split `…-3` (`RHS = ψ_tate ≫ Mconj`, `LHS = map(resIhomIso q̄).inv ≫
finiteHeartHomDeflation`) pins the honest PRE to the following typechecking,
hfixC-free source-side identity:

    ψ_tate ≫ eL_W.inv ≫ f1_W.inv ≫ CP(refl, mid).hom                       -- (honest RHS source)
      = map(resIhomIso q̄ Apar Cpar).inv ≫ map(residualNonposHomCollapseCoeffMor)
          ≫ CP(cofinalResidualQuotientEquiv W, Iso.refl (res e (ihom A^W C^W))).inv
                                                                            -- (honest LHS source)

Here `ψ_tate` sits on the *left* (the Mconj-precomposed prefix of the honest `…-3`
RHS), and the honest deflation-transport source prefix `map(resIhomIso q̄).inv ≫
map(collapseMor) ≫ CP(e, refl).inv` is on the right (the source part that honest
`…-3` STEP A produces from `finiteHeartHomDeflation` via `deflation_naturality` +
the group relabel `CP(e, refl)`).

## Proof route

The honest collapse morphism factors as
`residualNonposHomCollapseCoeffMor = (resIhomIso q̄).hom ≫ nonposCoeffTransportMor ≫ P.inv`,
where `P` is the *pure* residual-collapse iso (no coefficient transport) —
identical to the `P` set inside the Route-1 PRE proof.  Cancelling the leading
`resIhomIso q̄` iso pair and folding `nonposCoeffTransportMor` into `ψ_tate` reduces
the RHS to `ψ_tate ≫ mapIso(P).inv ≫ CP(e, refl).inv`, and coefficient-module
naturality of the compatible-pair Tate iso
(`tateCohomologyIsoOfCompatiblePair_naturality`) collapses `mapIso(P).inv ≫
CP(e, refl).inv = CP(e, P).inv`.  The remaining ψ_tate-free identity
`eL_W.inv ≫ f1_W.inv ≫ CP(refl, mid).hom = CP(e, P).inv` is exactly the residual
goal of the Route-1 PRE proof (STEP 1/2/3) — entirely hfixC-free — reproduced here.

CONSTRAINTS.  Compile with `lake build`; no new axioms; no `IsFixedBy C`
consumption; `ClassFormations`-local (no `CFT/Duality/` import); `[Module.Finite ℤ A]`,
`[Module.Free ℤ A]` not required (the PRE is degree-generic, carries only `hfixA`).
Coeff reps pinned to universe `0` (ELABORATION.md technique 6/10/12).
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u v w


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Pin the coefficient reps to universe `0` (`G : Type`) to avoid the ihom-carrier
-- `max`-universe blowup (ELABORATION.md technique 6), as in the Route-1 module.
variable (A C : Rep.{0, 0, 0} ℤ G)

/-- Local copy of the Route-1 `private` helper `fixedRep_apply_eq_one_of_fixedBy`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean`), needed to discharge the
`htriv` layer-triviality side goals of `cofinalLayerCoeffRepIso`/`homFixedRepIso`.
If `A` is fixed by `V ⊇ W` then the layer subgroup `quotOfQuot W V` acts trivially
on `A^W`.  (Proof-irrelevant: any valid proof of the `htriv` `Prop` works.) -/
private theorem fixedRep_apply_eq_one_of_fixedBy {k H : Type} [CommRing k] [Group H]
    (A : Rep k H) {W V : Subgroup H} [W.Normal]
    (hfix : IsFixedBy A V) (s : H ⧸ W) (hs : s ∈ Foundations.quotOfQuot W V) :
    (Rep.quotientToInvariants A W).ρ s = 1 := by
  obtain ⟨u, hu, hval⟩ := hs
  refine LinearMap.ext fun x => ?_
  change (Rep.quotientToInvariants A W).ρ s x = x
  apply Subtype.ext
  rw [show s = QuotientGroup.mk' W u from hval.symm]
  change A.ρ u (x : A.V) = (x : A.V)
  exact hfix (x : A.V) u hu

section CPMapIso

/-- Canonical `Fintype` enumeration of a `Finite` group, for the Tate complexes of
`tateCP_mapIso_inv_comp_refl_inv` (whose statement binds `[Finite H₁] [Finite H₂]`). -/
private noncomputable local instance instFintypeOfFiniteHfixCFreeReconcile (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **`mapIso(P).inv ≫ CP(e, refl).inv = CP(e, P).inv`.**  Coefficient naturality of the
compatible-pair Tate iso at `g = 𝟙 B`, `fₐ = P.hom`: `CP(e, P) = CP(e, refl) ≪≫ mapIso P`.
Extracted from the honest PRE reconciliation (`PORT_STANDARD.md` §3 rule 7). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — CP(e,P) = CP(e,refl) ≪≫ map P
lemma tateCP_mapIso_inv_comp_refl_inv {k : Type u} [CommRing k]
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (P : Rep.res e.toMonoidHom B ≅ A) (n : ℤ) :
    ((_root_.tateCohomologyFunctor n).mapIso P).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.res e.toMonoidHom B)) n).inv
      = (Foundations.tateCohomologyIsoOfCompatiblePair e P n).inv := by
  have hnat := Foundations.tateCohomologyIsoOfCompatiblePair_naturality e
    (Iso.refl (Rep.res e.toMonoidHom B)) P (𝟙 B) P.hom
    (by rw [CategoryTheory.Functor.map_id]; simp) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hiso : Foundations.tateCohomologyIsoOfCompatiblePair e P n
      = Foundations.tateCohomologyIsoOfCompatiblePair e (Iso.refl (Rep.res e.toMonoidHom B)) n
        ≪≫ (_root_.tateCohomologyFunctor n).mapIso P := by
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    exact hnat
  rw [hiso, Iso.trans_inv]

end CPMapIso

/-- The *pure* residual-collapse iso `P : res e (ihom A^W C^W) ≅ ihom A^W-par C^W-par`
(`e = cofinalResidualQuotientEquiv W`) of the honest PRE reconciliation: `resIhomIso`,
then the layer collapses `cofinalResidualLayerCollapseIso` in both slots of the internal
hom.  Named so the PRE's residual coefficient identity can be stated on its own. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual collapse of the Hom layer
noncomputable def nonposHomHfixCFreeResidualCollapseIso (W : OpenNormalSubgroup G) :
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
        (Rep.quotientToInvariants C (W : Subgroup G))) ≅
  (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).obj
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  resIhomIso (cofinalResidualQuotientEquiv W).toMonoidHom
      (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
          (W : Subgroup G)) ≪≫
    ihomPreIso (cofinalResidualLayerCollapseIso A W)
      (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
          (Rep.quotientToInvariants C (W : Subgroup G))) ≪≫
    (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).mapIso
      (cofinalResidualLayerCollapseIso C W).symm

-- Transparent wrapper (`PORT_STANDARD.md` §5): a composite of three known isos.  See
-- `dashboard/definitions/CFT.ClassFormations.nonposHomHfixCFreeResidualCollapseIso.json`.
attribute [implicit_reducible] nonposHomHfixCFreeResidualCollapseIso

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- The residual (ψ_tate-free) coefficient identity of the honest PRE reconciliation —
the Route-1 PRE residual goal, proved by STEP 1/2/3 (entirely hfixC-free).  Extracted
from `cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePRE` (`PORT_STANDARD.md` §3
rule 7). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest PRE residual coefficient identity
theorem nonposHomHfixCFreePRE_residual (i : ℤ) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    (cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
          (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
              (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.2
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _)
            (nonposHomMidCollapseCoeffIso A C V W hVW hfixA) i).hom
      = (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
          (nonposHomHfixCFreeResidualCollapseIso A C W)
          i).inv := by
  -- Length (rule 7, 68 lines): necessary — nine instance `let`s forced by the statement's
  -- `letI` telescope, then STEP 3 (`tateCP_symm_hom_eq`), the coefficient-naturality fold
  -- (`hnat1`) and the `_trans`/`_congr_group` fold, each a distinct API step.  Already the
  -- extracted half of the PRE; not circular (it does not use the PRE).
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  -- STEP 3 (symm): rewrite the RHS `CP(eW, P).inv` as `CP(eW.symm, reverseCoeff eW P).hom`.
  rw [← tateCP_symm_hom_eq (cofinalResidualQuotientEquiv W)
    (nonposHomHfixCFreeResidualCollapseIso A C W) i]
  set gW :=
    (letI : TopologicalSpace (G ⧸ (W : Subgroup G)) := ⊥
     haveI : DiscreteTopology (G ⧸ (W : Subgroup G)) := ⟨rfl⟩
     homFixedRepIso (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
         (W : Subgroup G))
      { toOpenSubgroup :=
          { toSubgroup := (W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))
            isOpen' := isOpen_discrete _ }
        isNormal' := inferInstance }
      (fun u a => by
        have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
          (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.2
        rw [h]; rfl)) with hgW
  have heL :
      cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
          (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
              (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.2
            rw [h]; rfl) i
        = (_root_.tateCohomologyFunctor i).mapIso gW := rfl
  rw [heL]
  set ebar := (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (W : Subgroup G)
    (le_refl _)).symm with hebar
  set phred := homLayerCoeffReductionIso A C W W (hfixA.mono hVW) (le_refl _) with hphred
  have hf1 :
      (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        = (Foundations.tateCohomologyIsoOfCompatiblePair ebar phred.symm i).hom := rfl
  rw [hf1]
  set psi1 :=
    (Rep.resFunctor ebar.toMonoidHom).mapIso gW.symm ≪≫ phred.symm with hpsi1
  have hcomp1 :
      (Rep.resFunctor ebar.toMonoidHom).map gW.inv ≫ phred.symm.hom
        = psi1.hom ≫ (𝟙 (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G))) := by
    rw [hpsi1]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.comp_id]
  have hnat1 := Foundations.tateCohomologyIsoOfCompatiblePair_naturality ebar
    psi1 phred.symm gW.inv (𝟙 (Rep.quotientToInvariants ((Rep.ihom A).obj C)
        (W : Subgroup G))) hcomp1 i
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hnat1
  set psiW := nonposHomMidCollapseCoeffIso A C V W hVW hfixA with hpsiW
  rw [Functor.mapIso_inv, ← Category.assoc, hnat1]
  rw [← Iso.trans_hom,
    ← Foundations.tateCohomologyIsoOfCompatiblePair_trans
        (MulEquiv.refl (G ⧸ (W : Subgroup G))) ebar psiW psi1 i]
  refine congrArg Iso.hom
    (Foundations.tateCohomologyIsoOfCompatiblePair_congr_group _
      (reverseCoeff (cofinalResidualQuotientEquiv W)
        (nonposHomHfixCFreeResidualCollapseIso A C W)) i ?_ ?_)
  · ext x; rfl
  · rfl


omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Honest (hfixC-free) PRE reconciliation lemma** (source side) for the nonpos
deflation transport — the honest analogue of
`cofinalNonposHomSideLayerResidualPrimalMatchPRE`, carrying ONLY `hfixA`.

Folds the honest source-side prefix `ψ_tate ≫ eL_W.inv ≫ f1_W.inv ≫ CP(refl, mid).hom`
(the ψ_tate-precomposed Mconj prefix of the honest assembly RHS) into the honest
deflation-transport source `map(resIhomIso q̄).inv ≫ map(residualNonposHomCollapseCoeffMor)
≫ CP(e, refl).inv`.  See the module docstring for the shape derivation. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest nonpos Hom-side STEP-B PRE clause
theorem cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePRE (i : ℤ)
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
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
        ≫ (cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
            (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
                (W : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
                (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.2
              rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _)
            (nonposHomMidCollapseCoeffIso A C V W hVW hfixA) i).hom
      = (_root_.tateCohomologyFunctor i).map
            (resIhomIso (cofinalNonposReducedQuot V W hVW)
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
        ≫ (_root_.tateCohomologyFunctor i).map
            (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
            (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
              ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                  (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv := by
  -- Length (rule 7; 238 lines at port-source, 123 now): the extraction attempt moved the
  -- residual coefficient identity (`nonposHomHfixCFreePRE_residual`), the generic
  -- `tateCP_mapIso_inv_comp_refl_inv` and the collapse iso
  -- (`nonposHomHfixCFreeResidualCollapseIso`) out.  What remains is intrinsic: nine instance
  -- `let`s from the statement's `letI` telescope, and `hRHS`, whose `e1`/`e2`/`calc` steps only
  -- re-associate composites whose *types* are ~10 lines each; port-source spells the
  -- re-association out because `rw` hits motive errors across the semireducible
  -- `cofinalNonposReducedQuot` spelling (its in-proof comment).  Strategy is the Route-1 PRE's;
  -- not circular.
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  set P := nonposHomHfixCFreeResidualCollapseIso A C W with hP
  have hres := nonposHomHfixCFreePRE_residual A C i V W hVW hfixA
  have hCP := tateCP_mapIso_inv_comp_refl_inv (cofinalResidualQuotientEquiv W) P i
  -- Morphism-level factorization of the honest collapse morphism through ψ and `P.inv`.
  have hmor :
      (resIhomIso (cofinalNonposReducedQuot V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
          ≫ residualNonposHomCollapseCoeffMor A C V W hVW hfixA
        = nonposCoeffTransportMor A C V W hVW hfixA ≫ P.inv := by
    rw [residualNonposHomCollapseCoeffMor, hP, nonposHomHfixCFreeResidualCollapseIso]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_hom, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  -- Transform the honest deflation-transport source RHS into `ψ_tate ≫ CP(e, P).inv`.
  have hRHS :
      (_root_.tateCohomologyFunctor i).map
            (resIhomIso (cofinalNonposReducedQuot V W hVW)
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
          ≫ (_root_.tateCohomologyFunctor i).map
              (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
              (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
                ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                    (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv
        = (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W) P
              i).inv := by
    -- Fold the two leading `map`s (`resIhomIso q̄` cancels the leading `resIhomIso q̄`
    -- of the honest collapse morphism), leaving `ψ_tate ≫ mapIso(P).inv`.
    have hlead :
        (_root_.tateCohomologyFunctor i).map
              (resIhomIso (cofinalNonposReducedQuot V W hVW)
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
            ≫ (_root_.tateCohomologyFunctor i).map
                (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
          = (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
            ≫ ((_root_.tateCohomologyFunctor i).mapIso P).inv := by
      -- Prove the two `map_comp` splits on their *own* spelling (LHS all-cofinal, RHS
      -- all-homReduced) and bridge across the semireducible `cofinalNonposReducedQuot`
      -- wrapper only via `congrArg`/`exact`, which tolerate the defeq at default
      -- transparency.
      have e1 :
          (_root_.tateCohomologyFunctor i).map
                (resIhomIso (cofinalNonposReducedQuot V W hVW)
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
                  (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
              ≫ (_root_.tateCohomologyFunctor i).map
                  (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
            = (_root_.tateCohomologyFunctor i).map
                ((resIhomIso (cofinalNonposReducedQuot V W hVW)
                    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
                    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
                  ≫ residualNonposHomCollapseCoeffMor A C V W hVW hfixA) :=
        ((_root_.tateCohomologyFunctor i).map_comp _ _).symm
      have e2 :
          (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
              ≫ ((_root_.tateCohomologyFunctor i).mapIso P).inv
            = (_root_.tateCohomologyFunctor i).map
                (nonposCoeffTransportMor A C V W hVW hfixA ≫ P.inv) := by
        rw [Functor.mapIso_inv, ← CategoryTheory.Functor.map_comp]
      rw [e1, e2]
      exact congrArg (_root_.tateCohomologyFunctor i).map hmor
    -- Post-compose with the group-relabel leg via `congrArg`/`Category.assoc` to avoid
    -- `rw`-motive defeq issues (`cofinalNonposReducedQuot` is a semireducible wrapper of
    -- `homReducedQuot`, so the two domain spellings differ syntactically).
    calc
      _ = ((_root_.tateCohomologyFunctor i).map
              (resIhomIso (cofinalNonposReducedQuot V W hVW)
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).inv
            ≫ (_root_.tateCohomologyFunctor i).map
                (residualNonposHomCollapseCoeffMor A C V W hVW hfixA))
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
              (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
                ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                    (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv :=
        (Category.assoc _ _ _).symm
      _ = ((_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
            ≫ ((_root_.tateCohomologyFunctor i).mapIso P).inv)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
              (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
                ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                    (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv :=
        congrArg (· ≫ _) hlead
      _ = (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
          ≫ (((_root_.tateCohomologyFunctor i).mapIso P).inv
            ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
                (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
                  ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                      (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv) :=
        Category.assoc _ _ _
      _ = (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W) P
              i).inv :=
        congrArg (_ ≫ ·) hCP
  rw [hres]
  exact hRHS.symm
theorem layerCompatMorOfTrivial_isIso {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : D ⟶ Rep.res e.toMonoidHom B)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hfix : ∀ (x : (Rep.quotientToInvariants D S₁).V) (s : H₂), s ∈ S₂ → B.ρ s (φ.hom x.1) = φ.hom
        x.1)
    (ginv : (Rep.quotientToInvariants B S₂).V →ₗ[k] (Rep.quotientToInvariants D S₁).V)
    (hleft : ∀ x : (Rep.quotientToInvariants D S₁).V,
      ginv ((layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix).hom x) = x)
    (hright : ∀ y : (Rep.quotientToInvariants B S₂).V,
      (layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix).hom (ginv y) = y) :
    IsIso (layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix) := by
  set mor := layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix with hmor
  -- Forward underlying linear map.
  let L : (Rep.quotientToInvariants D S₁).V ≃ₗ[k] (Rep.res eQ.toMonoidHom
      (Rep.quotientToInvariants B S₂)).V :=
    LinearEquiv.ofLinearMap mor.hom.toLinearMap ginv
      (LinearMap.ext hright) (LinearMap.ext hleft)
  let iso : Rep.quotientToInvariants D S₁ ≅ Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B
      S₂) :=
    Rep.mkIso (Representation.Equiv.mk L mor.hom.isIntertwining')
  have hhom : mor = iso.hom := by
    apply Rep.hom_ext
    rfl
  rw [hhom]
  infer_instance
/-- Reindex a `V`-par vector back to a `W`-fixed vector (underlying vector
unchanged); the inverse of `collapseReindexA` on underlying vectors. Only needs
`W ≤ V`. -/
noncomputable def reindexAinvMap (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
      (Rep.quotientToInvariants A (W : Subgroup G)).V :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  { toFun := fun b => ⟨b.1.1, fun g => b.1.2 ⟨g.1, hVW g.2⟩⟩
    map_add' := fun b b' => by apply Subtype.ext; rfl
    map_smul' := fun c b => by apply Subtype.ext; rfl }

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying-vector action of `reindexAinvMap`: the underlying `A`-vector is unchanged.
The API consumers use instead of unfolding the definition (`PORT_STANDARD.md` §3 rule 3). -/
lemma reindexAinvMap_apply_coe (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (b : (letI : (V : Subgroup G).Normal := V.isNormal'
          letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
            Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V)) :
    ((reindexAinvMap A V W hVW b).1 : A.V) = b.1.1 :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- The values of an `S₂ = quotOfQuot W V`-fixed element `y` of `ihom(A^W)(C^W)` are
`V`-fixed (so land in `C^V`); needs only `hfixA` (via `A^W.ρ (mk' W v) = id`). -/
lemma sfixedImageVfixed (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (y : (letI : (W : Subgroup G).Normal := W.isNormal'
          Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
            (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G))).V)
    (a : (letI : (W : Subgroup G).Normal := W.isNormal'
          (Rep.quotientToInvariants A (W : Subgroup G)).V))
    (v : (V : Subgroup G)) :
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    C.ρ v.1
        (((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
            (Rep.quotientToInvariants C (W : Subgroup G)).V
            from y.1) a).1)
      = (((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
          (Rep.quotientToInvariants C (W : Subgroup G)).V
            from y.1) a).1) := by
  -- `hVW` is part of port-source's interface; this computation does not need it.
  have _ := hVW
  let : (W : Subgroup G).Normal := W.isNormal'
  let : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
  have hs : QuotientGroup.mk' (W : Subgroup G) v.1 ∈
      Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G) := Subgroup.mem_map_of_mem _ v.2
  have hy := y.2 ⟨QuotientGroup.mk' (W : Subgroup G) v.1, hs⟩
  have hcomm := (Representation.linHom.mem_invariants_iff_comm
    (X := Rep.quotientToInvariants A (W : Subgroup G)) (Y := Rep.quotientToInvariants C
        (W : Subgroup G))
    y.1 (QuotientGroup.mk' (W : Subgroup G) v.1)).1 hy
  have haa : (Rep.quotientToInvariants A (W : Subgroup G)).ρ (QuotientGroup.mk' (W : Subgroup G)
      v.1) a = a := by
    apply Subtype.ext
    change A.ρ v.1 a.1 = a.1
    exact hfixA a.1 v.1 v.2
  have happ := LinearMap.congr_fun hcomm a
  simp only [LinearMap.comp_apply] at happ
  rw [haa] at happ
  have hcoe := congrArg (fun z => (z : (Rep.quotientToInvariants C (W : Subgroup G)).V).1) happ
  change _ = (C.ρ v.1 _) at hcoe
  exact hcoe.symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Reindex roundtrip `reindexAinvMap ∘ collapseReindexA = id` on `A^W`-vectors
(both sides have the same underlying `A`-vector; needs only `W ≤ V`). -/
lemma reindexAinvMap_collapseReindexA (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (a : (letI : (W : Subgroup G).Normal := W.isNormal'
          (Rep.quotientToInvariants A (W : Subgroup G)).V)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    reindexAinvMap A V W hVW (collapseReindexA A V W hVW hfixA a) = a := by
  apply Subtype.ext
  rw [reindexAinvMap_apply_coe, collapseReindexA_coe_coe]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Reindex roundtrip `collapseReindexA ∘ reindexAinvMap = id` on `A^V-par`-vectors
(both sides have the same underlying `A`-vector; needs only `W ≤ V`). -/
lemma collapseReindexA_reindexAinvMap (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (b : (letI : (V : Subgroup G).Normal := V.isNormal'
          letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
            Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    collapseReindexA A V W hVW hfixA (reindexAinvMap A V W hVW b) = b := by
  apply Subtype.ext
  apply Subtype.ext
  rw [collapseReindexA_coe_coe, reindexAinvMap_apply_coe]

set_option backward.isDefEq.respectTransparency false in
/-- **Explicit fixed-layer preimage of the honest layer-compat morphism.**  Given a
`quotOfQuot(W,V)`-fixed `y : ihom(A^W)(C^W)`, this builds the `q̄.ker`-fixed element
`x1 : Hom(A^V-par, C^V-par)` with `x1 b = (y (reindexAinvMap b) : C^W).1`, valued in
`C^V` by `sfixedImageVfixed` (needs only `hfixA`).  It is the underlying inverse of
`residualNonposHomLayerCompatMor` on the fixed layer.  All linearity comes from
`LinearMap.codRestrict` of genuine composites (no manual `map_smul'`, dodging the
nested `ℤ`-module diamond). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — fixed-layer preimage (hfixC-free inverse)
noncomputable def residualNonposHomLayerCompatPreimage (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (y : (letI : (W : Subgroup G).Normal := W.isNormal'
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
            (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G))).V)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.quotientToInvariants
        (Rep.res (cofinalNonposReducedQuot V W hVW)
          ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
        (cofinalNonposReducedQuot V W hVW).ker).V :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : Module ℤ (↑C : Type) := C.hV2
  letI : Module ℤ (↑A : Type) := A.hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants A (V : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants C (V : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (V : Subgroup G)).hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  letI : Module ℤ (↑((Rep.ihom (Rep.quotientToInvariants
      (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))) : Type) :=
    ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).hV2
  letI : Module ℤ (↑(Rep.res (cofinalNonposReducedQuot V W hVW)
      ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) : Type) :=
    (Rep.res (cofinalNonposReducedQuot V W hVW)
      ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).hV2
  let yL : (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ] (Rep.quotientToInvariants C
      (W : Subgroup G)).V := y.1
  -- A-slot inverse reindexing, built inline so it bakes the same `hV2` module
  -- structures as the surrounding codRestrict chain (avoids the nested `ℤ`-module
  -- diamond that `reindexAinvMap`'s canonical modules would introduce here).
  let reA : (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
      (Rep.quotientToInvariants A (W : Subgroup G)).V :=
    { toFun := fun b => ⟨b.1.1, fun g => b.1.2 ⟨g.1, hVW g.2⟩⟩
      map_add' := fun b b' => Subtype.ext rfl
      map_smul' := fun c b => Subtype.ext rfl }
  -- underlying `C.V`-valued composite `subtype ∘ y ∘ reA`
  let x1core := (Submodule.subtype _).comp (yL.comp reA)
  -- codRestrict into `C^V` (values are `V`-fixed by `sfixedImageVfixed`)
  let x1mid : (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
      (Rep.quotientToInvariants C (V : Subgroup G)).V :=
    LinearMap.codRestrict _ x1core
    (fun b => (Representation.mem_invariants _ _).2
      (fun v => by
        have h := sfixedImageVfixed A C V W hVW hfixA y (reA b) v
        simpa only [x1core, yL, MonoidHom.comp_apply, LinearMap.comp_apply,
          Submodule.subtype_apply, Subgroup.coe_subtype] using h))
  -- codRestrict into `C^V-par` (`N_V = ⊥` acts trivially)
  let x1 : (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V :=
    LinearMap.codRestrict _ x1mid
    (fun b => (Representation.mem_invariants _ _).2 (fun t => by
      apply Subtype.ext
      obtain ⟨u', hu', hval'⟩ := t.2
      have hval'' : (((V : Subgroup G).map
          (QuotientGroup.mk' (V : Subgroup G))).subtype) t = 1 := by
        rw [show (((V : Subgroup G).map
              (QuotientGroup.mk' (V : Subgroup G))).subtype) t = (t : G ⧸ (V : Subgroup G))
            from rfl, ← hval', QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hu'
      simp only [MonoidHom.comp_apply, hval'', map_one, Module.End.one_apply]))
  let x1D : (Rep.res (cofinalNonposReducedQuot V W hVW)
      ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).V := x1
  ⟨x1D, (Representation.mem_invariants _ _).2 (fun g => by
    change (Rep.res (cofinalNonposReducedQuot V W hVW) _).ρ (g : _) x1D = x1D
    rw [Rep.res_obj_ρ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp g.2, map_one]
    rfl)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `residualNonposHomLayerCompatPreimage`.**  Its value
at `b` is (on underlying `C`-vectors) `y` applied to the `A`-reindex of `b`, i.e.
`(y (reindexAinvMap b)).1` — the honest fixed-layer inverse action, dual to
`residualNonposHomCollapseCoeffMor_hom_apply_coe`.  Closes by `rfl` (the inline
`reA` is defeq to `reindexAinvMap` and the two `codRestrict`s are transparent). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — underlying action of the fixed-layer inverse
lemma residualNonposHomLayerCompatPreimage_apply_coe (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (y : (letI : (W : Subgroup G).Normal := W.isNormal'
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
            (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G))).V))
    (b : (letI : (V : Subgroup G).Normal := V.isNormal'
          letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
            Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    (((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
          from (residualNonposHomLayerCompatPreimage A C V W hVW hfixA y).1) b).1).1
      = (((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
          (Rep.quotientToInvariants C (W : Subgroup G)).V
            from y.1) (reindexAinvMap A V W hVW b)).1) := by
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `residualNonposHomLayerCompatMor`.**  On underlying
`C`-vectors the honest layer-compat morphism applied to `x` and evaluated at `a` is
`x` applied to the `V`-par reindexing of `a` (`collapseReindexA`); this is just the
collapse-coeff apply lemma read through the fixed-layer restriction. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — underlying action of the layer-compat mor
lemma residualNonposHomLayerCompatMor_hom_apply_coe (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (x : (letI : (V : Subgroup G).Normal := V.isNormal'
          letI : (W : Subgroup G).Normal := W.isNormal'
          letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
            Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
          (Rep.quotientToInvariants
            (Rep.res (cofinalNonposReducedQuot V W hVW)
              ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
            (cofinalNonposReducedQuot V W hVW).ker).V))
    (a : (Rep.quotientToInvariants A (W : Subgroup G)).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
        (Rep.quotientToInvariants C (W : Subgroup G)).V
          from ((residualNonposHomLayerCompatMor A C V W hVW hfixA).hom x :
            (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                (Rep.quotientToInvariants C (W : Subgroup G)))
              (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G))).V).1) a).1
      = (((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
            from x.1) (collapseReindexA A V W hVW hfixA a)).1).1 :=
  residualNonposHomCollapseCoeffMor_hom_apply_coe A C V W hVW hfixA x.1 a

/-- **Categorical reduction: `IsIso` from bijectivity of the underlying map.**  A
`layerCompatMorOfTrivial` is an isomorphism as soon as its underlying `k`-linear map is
bijective — build the forward `LinearEquiv` with `LinearEquiv.ofBijective`, lift it to a
`Rep` iso through `mor.hom.isIntertwining'` (`Rep.mkIso`/`Representation.Equiv.mk`), and
identify `mor` with `iso.hom` by `Rep.hom_ext; rfl`.  Generic over `k`, so the concrete
`k = ℤ` nested-`Rep.quotientToInvariants` module diamond never reaches the categorical lift; the
caller supplies bijectivity of the `IntertwiningMap`-coe `fun x => mor.hom x` (NOT
`mor.hom.toLinearMap`, whose `.toLinearMap` field access itself trips the diamond in the
concrete statement). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — IsIso via underlying bijection
theorem layerCompatMorOfTrivial_isIso_of_bijective {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : D ⟶ Rep.res e.toMonoidHom B)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hfix : ∀ (x : (Rep.quotientToInvariants D S₁).V) (s : H₂), s ∈ S₂ → B.ρ s (φ.hom x.1) = φ.hom
        x.1)
    (hbij : Function.Bijective
      (fun x => (layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix).hom x)) :
    IsIso (layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix) := by
  set mor := layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix with hmor
  have hbij' : Function.Bijective mor.hom.toLinearMap := hbij
  let L : (Rep.quotientToInvariants D S₁).V ≃ₗ[k] (Rep.res eQ.toMonoidHom
      (Rep.quotientToInvariants B S₂)).V :=
    LinearEquiv.ofBijective mor.hom.toLinearMap hbij'
  let iso : Rep.quotientToInvariants D S₁ ≅ Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B
      S₂) :=
    Rep.mkIso (Representation.Equiv.mk L mor.hom.isIntertwining')
  have hhom : mor = iso.hom := by
    apply Rep.hom_ext
    rfl
  rw [hhom]
  infer_instance

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the honest layer-compat morphism's underlying map** (hfixC-free).
The fixed-layer preimage `residualNonposHomLayerCompatPreimage` is a section: on
underlying vectors `mor.hom (pre y)` applied at `a` reindexes `a` forward
(`collapseReindexA`), then `pre` reindexes back (`reindexAinvMap`), and the roundtrip
`reindexAinvMap ∘ collapseReindexA = id` collapses it to `y`.  Needs only `hfixA`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest layer-compat mor underlying surjective
theorem residualNonposHomLayerCompatMor_hom_surjective
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    Function.Surjective
      (fun x => (residualNonposHomLayerCompatMor A C V W hVW hfixA).hom x) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  intro y
  refine ⟨residualNonposHomLayerCompatPreimage A C V W hVW hfixA y, ?_⟩
  apply Subtype.ext
  refine LinearMap.ext (fun a => ?_)
  apply Subtype.ext
  rw [residualNonposHomLayerCompatMor_hom_apply_coe A C V W hVW hfixA
      (residualNonposHomLayerCompatPreimage A C V W hVW hfixA y) a,
    residualNonposHomLayerCompatPreimage_apply_coe A C V W hVW hfixA y
      (collapseReindexA A V W hVW hfixA a),
    reindexAinvMap_collapseReindexA A V W hVW hfixA a]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Injectivity of the honest layer-compat morphism's underlying map** (hfixC-free).
If `mor.hom x = mor.hom x'` then, testing at `a = reindexAinvMap b` and using the
forward apply lemma plus the roundtrip `collapseReindexA ∘ reindexAinvMap = id`, the
underlying values `x.1 b` and `x'.1 b` agree for every `b`, hence `x = x'`.  Needs only
`hfixA`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest layer-compat mor underlying injective
theorem residualNonposHomLayerCompatMor_hom_injective
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    Function.Injective
      (fun x => (residualNonposHomLayerCompatMor A C V W hVW hfixA).hom x) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  intro x x' h
  have h2 : (residualNonposHomLayerCompatMor A C V W hVW hfixA).hom x
      = (residualNonposHomLayerCompatMor A C V W hVW hfixA).hom x' := h
  apply Subtype.ext
  refine LinearMap.ext (fun b => ?_)
  apply Subtype.ext
  apply Subtype.ext
  have hx := residualNonposHomLayerCompatMor_hom_apply_coe A C V W hVW hfixA x
    (reindexAinvMap A V W hVW b)
  have hx' := residualNonposHomLayerCompatMor_hom_apply_coe A C V W hVW hfixA x'
    (reindexAinvMap A V W hVW b)
  rw [collapseReindexA_reindexAinvMap A V W hVW hfixA b] at hx hx'
  rw [← hx, ← hx', h2]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **(child `…-2-2-1`) hfixC-free isomorphy of the honest layer-compat morphism.**
The honest `residualNonposHomLayerCompatMor` is an isomorphism WITHOUT `IsFixedBy C`:
its underlying map is the fixed-layer inclusion of `Hom(A^V-par, C^V-par)` into the
`quotOfQuot(W,V)`-fixed layer of `Hom(A^W, C^W)`, and since
`(C^W)^{quotOfQuot(W,V)} = C^V` (fixed points of the layer, no `hfixC` needed) this
inclusion is a bijection.  This is the sole hfixC-free obstruction isolated from the
POST reconciliation; the rest of the POST proof is a compiling reduction that only
consumes this `IsIso` fact (via `asIso`).  Deferred proof:
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-2-2-1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest layer-compat mor is a fixed-layer iso
theorem residualNonposHomLayerCompatMor_isIso
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    IsIso (residualNonposHomLayerCompatMor A C V W hVW hfixA) :=
  -- `residualNonposHomLayerCompatMor = layerCompatMorOfTrivial …`, so the categorical
  -- reduction `layerCompatMorOfTrivial_isIso_of_bijective` applies by defeq; its
  -- bijectivity obligation is discharged by the underlying injectivity/surjectivity
  -- lemmas (both hfixC-free, via the fixed-layer preimage and the reindex roundtrips).
  layerCompatMorOfTrivial_isIso_of_bijective _ _ _ _ _ _ _
    ⟨residualNonposHomLayerCompatMor_hom_injective A C V W hVW hfixA,
      residualNonposHomLayerCompatMor_hom_surjective A C V W hVW hfixA⟩

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **(child `…-2-2-2`) all-iso POST reconciliation** — the honest hfixC-free POST
with the mixed `map(mor) ≫ CP(eQ, refl).inv` target leg already folded (via the
naturality bridge in the parent POST proof) into the single compatible-pair iso
`CP(eQ, (asIso mor).symm).inv`.  This is a genuinely different (all-isomorphism)
reconciliation than the mixed POST: both sides are compatible-pair Tate isos, so it
closes by the Route-1 STEP-B POST fold method — convert every `.inv` leg to a `.hom`
of the reversed pair (`tateCP_symm_hom_eq`), fold both sides into one `CP(E, Φ)`
(`tateCohomologyIsoOfCompatiblePair_trans`), and match via `_congr_group`; the
group-iso clause is identical to Route-1 (C-independent), and the coefficient clause
closes via `reverseCoeff_hom_hom_apply` + `(asIso mor).symm.inv = mor` +
`residualNonposHomCollapseCoeffMor_hom_apply_coe` (mor's forward underlying action).
Deferred proof: `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-2-2-2`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest nonpos Hom-side POST (all-iso form)
theorem cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePOST_alliso (i : ℤ)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    [hiso : IsIso (residualNonposHomLayerCompatMor A C V W hVW hfixA)] :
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
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
          (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
              (V : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
              (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.2
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW).symm
            (Foundations.infTransCoeffIso ((Rep.ihom A).obj C)
              (W : Subgroup G) (V : Subgroup G) hVW) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
            (nonposHomMidQuotEquiv V W hVW)
            (nonposHomMidLayerCompatIso A C V W hVW hfixA) i).hom
      = (Foundations.tateCohomologyIsoOfCompatiblePair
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
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) i).hom
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (asIso (residualNonposHomLayerCompatMor A C V W hVW hfixA)).symm i).inv := by
  -- Length (rule 7, 152 lines): justified rather than extracted.  18 lines are instance
  -- `let`s forced by the statement's `letI` telescope; the body is the Route-1 STEP-B POST fold
  -- (`.inv` → `.hom` via `tateCP_symm_hom_eq`, fold by `_trans`, match by `_congr_group`) with two
  -- branches: the group-relabel identity (~45 lines, one element chase through five quotient
  -- relabels, one named lemma per relabel) and the coefficient clause (~30 lines).  Extracting
  -- the group branch would restate the folded `MulEquiv.trans` chain (~15 lines of statement)
  -- for this single consumer; no construction is wrong.  Not circular.
  classical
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
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  set qbar := cofinalNonposReducedQuot V W hVW with hqbar
  set hqs := cofinalNonposReducedQuot_surjective V W hVW with hqs_def
  set Cpar := (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) with hCpar
  classical
  let : TopologicalSpace ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := ⊥
  have : DiscreteTopology ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := ⟨rfl⟩
  set φEL :=
      homFixedRepIso (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
          (V : Subgroup G))
      { toOpenSubgroup :=
          { toSubgroup := (V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)),
            isOpen' := isOpen_discrete _ },
        isNormal' := inferInstance }
      (fun u a => by
        have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
          (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.2
        rw [h]; rfl) with hφEL_def
  have hφEL :
        cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
                (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.2
              rw [h]; rfl) i
          = Foundations.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _) φEL i := by
    rw [hφEL_def]
    exact (Foundations.tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso _ i).symm
  rw [hφEL]
  rw [← tateCP_symm_hom_eq (A := (Rep.ihom (Rep.quotientToInvariants
      (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))
      (B := Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (V : Subgroup G))).obj
          (Rep.quotientToInvariants C (V : Subgroup G)))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
      (MulEquiv.refl ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))) φEL i]
  rw [show homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i
        = (Foundations.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
              (le_refl _)).symm
            (homLayerCoeffReductionIso A C V V hfixA (le_refl _)).symm i).symm from rfl,
      Iso.symm_inv]
  rw [← tateCP_symm_hom_eq (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G)
      (V : Subgroup G) hVW).symm
        (Foundations.infTransCoeffIso ((Rep.ihom A).obj C)
          (W : Subgroup G) (V : Subgroup G) hVW) i]
  rw [← tateCP_symm_hom_eq (residualNonposHomQuotEquiv V W hVW)
        (asIso (residualNonposHomLayerCompatMor A C V W hVW hfixA)).symm i]
  simp only [← Iso.trans_hom, ← Foundations.tateCohomologyIsoOfCompatiblePair_trans]
  refine congrArg Iso.hom
    (Foundations.tateCohomologyIsoOfCompatiblePair_congr_group _ _ i ?_ ?_)
  · -- Group-iso equality: both folded relabels send `⟦⟦g⟧⟧ ↦ ⟦⟦g⟧⟧`
    -- (C-independent; identical content to the Route-1 POST group clause).
    refine MulEquiv.ext fun z => ?_
    induction z using QuotientGroup.induction_on with
    | H w =>
    induction w using QuotientGroup.induction_on with
    | H g =>
    have hMid : (nonposHomMidQuotEquiv V W hVW)
        (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk (QuotientGroup.mk g) := rfl
    have hInf : (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW)
        (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g := by
      simp
    have hQQ : (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
          (le_refl _)).symm (QuotientGroup.mk g)
        = QuotientGroup.mk (QuotientGroup.mk g) := by
      rw [MulEquiv.symm_apply_eq]
      exact (quotientQuotientEquivQuotient_mk_mk (V : Subgroup G) (V : Subgroup G)
        (le_refl _) g).symm
    have hRes : (residualNonposHomQuotEquiv V W hVW).symm
          (QuotientGroup.mk (QuotientGroup.mk g))
        = QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)) := by
      rw [MulEquiv.symm_apply_eq]
      change QuotientGroup.mk (QuotientGroup.mk g)
        = (QuotientGroup.congr _ _ (cofinalResidualQuotientEquiv W) _)
            (QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)))
      rw [QuotientGroup.congr_mk]
      have he : cofinalResidualQuotientEquiv W
          (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g := by
        -- `erw`: `rw` fails — the goal's `↑↑g` is `QuotientGroup.mk`, the lemma's `mk'`
        -- over `reciprocityDelta W W`/`OpenNormalSubgroup.toOpenSubgroup`, equal only up to
        -- unfolding (Mathlib's `mk'` coercion and our quotient spellings).
        erw [cofinalResidualQuotientEquiv, reciprocityQuotientEquiv_mk]
        rfl
      rw [he]
    have hKer : (kerQuotEquiv qbar hqs)
          (QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)))
        = QuotientGroup.mk (QuotientGroup.mk g) := by
      rw [kerQuotEquiv_mk]
      change qbar (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk (QuotientGroup.mk g)
      rw [hqbar]
      change QuotientGroup.map _ _ (homReducedBase V W hVW)
          (homReduced_N_le V W V W hVW hVW)
          (QuotientGroup.mk (QuotientGroup.mk g)) = _
      rw [QuotientGroup.map_mk, homReducedBase_mk]
    simp only [MulEquiv.trans_apply, MulEquiv.symm_symm, MulEquiv.refl_symm, MulEquiv.refl_apply]
    rw [hMid, hInf, hQQ, hRes, hKer]
  · -- Coefficient linear-map equality: every component coefficient iso is the
    -- identity on the underlying `Hom(A,C)` vectors, so both nested composites agree.
    let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    let : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    let : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    refine DFunLike.ext _ _ fun x => ?_
    refine Subtype.ext ?_
    refine LinearMap.ext fun a => ?_
    refine Subtype.ext ?_
    simp only [Representation.IntertwiningMap.coe_toLinearMap, Iso.trans_hom, Iso.refl_hom,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.id_apply, Rep.hom_id,
      nonposHomMidLayerCompatIso, nonposHomMidCollapseCoeffIso]
    -- Both chains reduce (definitionally, up to `Subtype` proof-irrelevance) to `x`'s
    -- underlying `Hom(A^V-par,C^V-par)` map applied at the `V`-par reindexing of `a`;
    -- the honest target leg's action is exactly `residualNonposHomCollapseCoeffMor_hom_apply_coe`
    -- (the honest analogue of the Route-1 `residualNonposHomCollapseCoeffIso_hom_hom_apply_coe`).
    refine Eq.trans ?_
      (residualNonposHomCollapseCoeffMor_hom_apply_coe A C V W hVW hfixA x a).symm
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Honest (hfixC-free) POST reconciliation lemma** (target side) for the nonpos
deflation transport, carrying ONLY `hfixA`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest nonpos Hom-side STEP-B POST clause
theorem cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePOST (i : ℤ)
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
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
          (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
              (V : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
              (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.2
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW).symm
            (Foundations.infTransCoeffIso ((Rep.ihom A).obj C)
              (W : Subgroup G) (V : Subgroup G) hVW) i).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
            (nonposHomMidQuotEquiv V W hVW)
            (nonposHomMidLayerCompatIso A C V W hVW hfixA) i).hom
      = (Foundations.tateCohomologyIsoOfCompatiblePair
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
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map (residualNonposHomLayerCompatMor A C V W hVW hfixA)
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
              (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A
                  (W : Subgroup G))).obj (Rep.quotientToInvariants C (W : Subgroup G)))
                (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G))))) i).inv := by
  -- Length (rule 7, 57 lines): necessary — instance `let`s from the statement plus one
  -- naturality bridge (`map mor ≫ CP(eQ, refl).inv` → `CP(eQ, (asIso mor).symm).inv`) before
  -- the all-iso reconciliation `…POST_alliso`, which carries the real work.  Not circular.
  -- MACHINE-CHECKED REDUCTION.  The honest layer-compat morphism `mor` is an
  -- isomorphism on the fixed layer (child `…-2-2-1`, `IsIso` fact below); with
  -- `K := (asIso mor).symm : res eQ M_B ≅ M_A`, the mixed target leg
  -- `map(mor) ≫ CP(eQ, refl).inv` folds into the single compatible-pair iso
  -- `CP(eQ, K).inv` by coefficient-module naturality of the compatible-pair Tate iso
  -- (`tateCohomologyIsoOfCompatiblePair_naturality`, using `K.inv = mor`).  The
  -- residual all-isomorphism reconciliation is child `…-2-2-2`.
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
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  have hiso := residualNonposHomLayerCompatMor_isIso A C V W hVW hfixA
  -- The honest layer-compat morphism's induced iso `M_A ≅ res eQ M_B`, and `K := its symm`.
  set MB :=
      Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
      (Foundations.quotOfQuot (W : Subgroup G) (V : Subgroup G)) with hMB
  set K := (asIso (residualNonposHomLayerCompatMor A C V W hVW hfixA)).symm with hKdef
  -- Coefficient-module naturality: `CP(eQ, K) = CP(eQ, refl) ≪≫ mapIso K`.
  have hnat := Foundations.tateCohomologyIsoOfCompatiblePair_naturality
    (residualNonposHomQuotEquiv V W hVW)
    (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom MB))
    K (𝟙 MB) K.hom (by rw [CategoryTheory.Functor.map_id, Iso.refl_hom]) i
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hCPiso :
      Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW) K i
        = Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom MB)) i
          ≪≫ (_root_.tateCohomologyFunctor i).mapIso K := by
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    exact hnat
  -- The naturality bridge: `map(mor) ≫ CP(eQ, refl).inv = CP(eQ, K).inv`.
  have hbridge :
      (_root_.tateCohomologyFunctor i).map (residualNonposHomLayerCompatMor A C V W hVW hfixA)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
              (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom MB)) i).inv
        = (Foundations.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
              K i).inv := by
    rw [hCPiso, Iso.trans_inv, Functor.mapIso_inv]
    -- `K.inv = (asIso mor).symm.inv = (asIso mor).hom = mor` (defeq).
    rfl
  rw [hbridge]
  exact cofinalNonposHomSideLayerResidualPrimalMatchHfixCFreePOST_alliso A C i V W hVW hfixA

end CFT.ClassFormations
