/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposGenuineCoeffClause

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposASideTransportRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineCoeffDescentReconcile

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosRelativeNTNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalNonposGenuineGammaRel


/-!
# Per-transition naturality of the cofinal relative Nakayama–Tate factor (`i ≤ 0`)

This module discharges the content-bearing `f2`-factor naturality square of the
cofinal `i ≤ 0` layer duality, `cofinalNonposRelativeNTFactor_naturality`
(deliverable `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).  The theorem was
formerly stated with a `sorry -- proof:` placeholder in
`NakayamaTateNonposLayerNatural.lean`; it is proved here, *below* the genuine
clause modules it consumes, and the assembly `cofinalNonposLayerNatIso`
(`NakayamaTateNonposLimitLeg.lean`) now imports this module for the name.

## Route (all prerequisite clauses landed)

Mirroring the pos-degree glue `cofinalHomSidePosLayerRelativeNTEquiv_naturality`
(`CofinalLayerHomTNPosRelativeNTNatural.lean`), but with the *genuine*
(`image(ψ)`-escaping) clauses instead of the ψ-capped ones — necessary because
`ψ = nonposCoeffTransportTateMor` is **not** surjective for `i ≤ -1` (parent notes,
Q8 refutation).

For `z := cofinalNonposReductionFactor A i hi V.obj V.property x` the goal is
`f2_W (tau1 f z) = tau2 f (f2_V z)`.  The chain is:

1. `cofinalNonposRelativeNTFactor_apply` (`hfacV`/`hfacW`, via
   `cofinalLayerNakayamaTatePontryaginEquiv_instIrrel` to reconcile the canonical
   quotient `Fintype`/`DecidableEq` with the clause-context `Fintype.ofFinite`/
   `Classical.decEq`), then `cofinalLayerNakayamaTatePontryaginEquiv_eq` +
   `MulEquiv.trans_apply` + `residualNakayamaTatePontryaginEquiv_eq` reduce `f2` to
   `nakayamaTatePontryaginEquiv ∘ eL`.
2. The **genuine coefficient clause** `-3-3-6`
   (`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul`) turns
   `eL_W (tau1 f z)` into `finiteHeartHomDeflationGenuineMul q̄ … φ … (T^A_V (eL_V z))`
   deflating the GENUINE fine class module `C^V` (no `image(ψ)` cap).
3. The **genuine deflation naturality** `-3-3-5`
   (`nakayamaTatePontryaginEquiv_deflationGenuine_naturality`, at
   `φ := cofinalNonposGenuineCoeffDescent`, `ψ := genuineCSlotCollapse`, `hφψ` via
   `genuineCoeffDescent_eq_genuinePhiOfPsi`) intertwines that deflation with the
   A-side inflation dual `PontryaginDual.map (finiteHeartAInflationCMH …)`.
   Upstream (commit 8369db17c) this lemma gained a NEW mandatory hypothesis
   `hgamma` — the degree-2 genuine fundamental-class inflation compatibility
   `RelativeInflation.tateInflation ∘ (compatible-pair transport of γ_W) = #ker q̄ • γ_V`
   — which is NOT derivable from `hγ`/`hδ`/`ψ` (fundamental class pinned only up to
   a unit) but holds with unit `1` for the CANONICAL reciprocity-derived
   `cofinalResidualCocycleLayer`.  It is currently supplied as
   `sorry -- proof: …-3-3-9`; the genuine-hgamma reconciliation is the residual
   obligation of the child `…-3-3-9` (route: bridge the
   `RelativeInflation.tateInflation ≫ tateCohomologyIsoOfCompatiblePair`
   `genuineCSlotCollapse` presentation to the landed `residualInflationHgamma` /
   `cofinalNonposResidualHgamma` / `reciprocityLayer_inflGammaRel`).
4. The **genuine A-side transport reconciliation** `-3-3-8`
   (`cofinalNonposASideTransportRecon`) turns the RHS `tau2 f (f2_V z)` into the
   same A-side inflation dual form; the two sides then coincide.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); no new axioms
beyond the single deferred `hgamma` `sorry -- proof: …-3-3-9` (step 3 above).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0),
`tn:nakayama-tate` (dual form), `foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
  {C : Rep ℤ G} (fm : FormationModule C)

/-- `N = U.map (mk' U)` acts trivially on any representation of `Γ ⧸ U`: every element of
`N` is the trivial coset.  (The `htriv` argument of the cofinal layer-duality equivalences,
shared by the four call sites below.) -/
private lemma map_mk'_self_triv {Γ : Type} [Group Γ] (U : Subgroup Γ) [U.Normal]
    (X : Rep ℤ (Γ ⧸ U)) (u : ↥(U.map (QuotientGroup.mk' U))) (a : X) :
    X.ρ (u : Γ ⧸ U) a = a := by
  have hu1 : (u : Γ ⧸ U) = 1 := by
    obtain ⟨g, hg, hgu⟩ := u.property
    rw [← hgu]
    exact (QuotientGroup.eq_one_iff g).mpr hg
  rw [hu1]
  simp

set_option maxHeartbeats 800000 in
-- The glue rewrites through the deeply nested residual double-fixed coefficient
-- carriers (`Rep.quotientToInvariants (Rep.quotientToInvariants A U.obj) N_U` and their
-- `Rep.res q̄` pullbacks): the
-- `hfacV`/`hfacW` factorizations, the `_eq`/`trans_apply`/`residual_eq` unfoldings,
-- and the three genuine clause rewrites (`-3-3-6`/`-3-3-5`/`-3-3-8`) each unify heavy
-- Tate/`PontryaginDual` carriers.  No transport-API abbreviation shrinks these
-- residual carriers (ELABORATION.md), so the same `800000` budget the landed
-- residual leg (`-3-3-2`) and A-side clause (`-3-3-7`)/reconciliation (`-3-3-8`)
-- modules use is required here.
omit [TotallyDisconnectedSpace G] in
/-- **Per-transition naturality of the cofinal relative Nakayama–Tate factor**
(`f2`, `i ≤ 0`; deliverable `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).  For a
morphism `f : V ⟶ W` of the trivializing subsystem, the content-bearing factor
`cofinalNonposRelativeNTFactor` intertwines the first intermediate transition
`tau1 f` (`cofinalNonposReducedHomTransition`) with the second `tau2 f`
(`cofinalNonposReducedATransition`).  This carries the genuine Nakayama–Tate
duality across the change of quotient `G/V.obj ↝ G/W.obj`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal relative-NT-factor naturality)
-- blueprint.tex tn:nakayama-tate (dual form) ; foundations:inf-res (Prop. 1.29)
theorem cofinalNonposRelativeNTFactor_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G)))) :
    cofinalNonposRelativeNTFactor A fm i hi W.obj W.property
        (cofinalNonposReducedHomTransition A i hi f
          (cofinalNonposReductionFactor A i hi V.obj V.property x))
      = cofinalNonposReducedATransition A i hi f
          (cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
            (cofinalNonposReductionFactor A i hi V.obj V.property x)) := by
  -- Length (rule 6, ~110 lines): extraction done -- port-source's four inline `htriv` proofs
  -- are the private `map_mk'_self_triv` above, the `hφψ` argument is inferred, the instance
  -- block reuses `module_finite_fixedRep`/`module_free_fixedRep` (cut from 182 lines).  The
  -- rest is intrinsic: (i) ~35 lines re-enter the clause lemmas' `let` instance telescope (so
  -- their `cofinalLayerCoeffEquiv` instance arguments coincide; a bundled residual-layer
  -- instance context for the whole cofinal family would remove it, a construction change
  -- beyond this module, as in `cofinalNonposASideTransportRecon`); (ii) `hfacW`/`hfacV` are
  -- the `_apply` accessor plus the `_instIrrel` instance bridge at `W` and `V` -- their
  -- statements carry this proof's local instances, so they cannot leave it; (iii) the
  -- deflation-naturality rewrite names its `D`-side data explicitly (`D`, `cD`, `hD`, `hδ`,
  -- `ψ` occur only in the lemma's right side, so `rw` cannot infer them).  The strategy is
  -- the direct four-step chain of the module note, not circular.
  classical
  let : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  let : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  let : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (V.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
  have : Finite (G ⧸ (W.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
  let : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Classical.decEq _
  let : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Classical.decEq _
  have := neZero_twoSubToNat hi
  have hfinAV := module_finite_fixedRep A (V.obj : Subgroup G)
  have hfinAW := module_finite_fixedRep A (W.obj : Subgroup G)
  have hfreeAV := module_free_fixedRep A (V.obj : Subgroup G)
  have hfreeAW := module_free_fixedRep A (W.obj : Subgroup G)
  have hffV := module_finite_fixedRep (Rep.quotientToInvariants A (V.obj : Subgroup G))
    ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
  have hffW := module_finite_fixedRep (Rep.quotientToInvariants A (W.obj : Subgroup G))
    ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
  have hfrV := module_free_fixedRep (Rep.quotientToInvariants A (V.obj : Subgroup G))
    ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
  have hfrW := module_free_fixedRep (Rep.quotientToInvariants A (W.obj : Subgroup G))
    ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
  have hDV : TateCohomology.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
  -- `hVW` (a `Prop`, proof-irrelevant), matching the clause/`-3-3-8` internal form.
  have hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G) :=
    leOfHom ((trivializingProperty A).ι.map f)
  set z := cofinalNonposReductionFactor A i hi V.obj V.property x with hz
  -- STEP 1: rewrite `f2_W`, `f2_V` to the canonical `cofinalLayerNakayamaTatePontryaginEquiv`
  -- factorization, reconciled to the clause-context instances via `_instIrrel`.
  have hfacW : cofinalNonposRelativeNTFactor A fm i hi W.obj W.property
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
          (Rep.quotientToInvariants A (W.obj : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm W.obj)
          (cofinalResidualCocycleLayer_isFundamental fm W.obj)
          (fun u a => map_mk'_self_triv _ _ u a) i := by
    rw [cofinalNonposRelativeNTFactor_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hfacV : cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
          (Rep.quotientToInvariants A (V.obj : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm V.obj)
          (cofinalResidualCocycleLayer_isFundamental fm V.obj)
          (fun u a => map_mk'_self_triv _ _ u a) i := by
    rw [cofinalNonposRelativeNTFactor_apply]
    exact eq_of_heq (cofinalLayerNakayamaTatePontryaginEquiv_instIrrel _ _ _ _ _ _ _ _ _ _ _ _ _)
  rw [hfacW, hfacV, cofinalLayerNakayamaTatePontryaginEquiv_eq,
    cofinalLayerNakayamaTatePontryaginEquiv_eq, MulEquiv.trans_apply,
    MulEquiv.trans_apply, residualNakayamaTatePontryaginEquiv_eq,
    residualNakayamaTatePontryaginEquiv_eq]
  -- Bridge `eL` to `cofinalNonposEL` (defeq: same `cofinalLayerCoeffEquiv`, htriv
  -- proof-irrelevant), on both the W-side (inside `tau1`) and the V-side.
  rw [show (cofinalLayerCoeffEquiv
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
        (Rep.quotientToInvariants A (W.obj : Subgroup G))
        (Rep.quotientToInvariants C (W.obj : Subgroup G))
        (fun u a => map_mk'_self_triv _ _ u a) i)
        (cofinalNonposReducedHomTransition A i hi f z)
      = cofinalNonposEL A i W (cofinalNonposReducedHomTransition A i hi f z) from rfl]
  rw [cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul A C i hi f hVW z]
  -- STEP 3: apply the genuine deflation naturality on the LHS.
  rw [nakayamaTatePontryaginEquiv_deflationGenuine_naturality
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
    (cofinalResidualCocycleLayer fm W.obj)
    (cofinalNonposReducedQuot W.obj V.obj hVW)
    (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
    (isClassModule_fixedRep _ (Rep.quotientToInvariants C (W.obj : Subgroup G))
      (isClassModule_of_formationModule (formationModule_fixed (W.obj : Subgroup G) fm)))
    (cofinalResidualCocycleLayer_isFundamental fm W.obj)
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
    (cofinalResidualCocycleLayer fm V.obj)
    (isClassModule_fixedRep _ (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
    (cofinalResidualCocycleLayer_isFundamental fm V.obj)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
    (cofinalNonposGenuineCoeffDescent A C V.obj W.obj hVW)
    (genuineCSlotCollapse C V.obj W.obj hVW)
    (genuineCoeffDescent_eq_genuinePhiOfPsi _ _ _ _ _ _)
    -- `hgamma` (degree-2 fundamental-class inflation compatibility at `q̄`; not derivable
    -- from `hγ`/`hδ`, but true with unit 1 for the canonical `cofinalResidualCocycleLayer`):
    -- the reciprocity-canonical genuine ɣ-relation.
    (cofinalNonposGenuineGammaRel C fm V.obj W.obj hVW)
    i hi _]
  -- STEP 4: turn the RHS `tau2 f (f2_V z)` into the same A-side inflation dual form.
  rw [show (cofinalLayerCoeffEquiv
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants A (V.obj : Subgroup G))
        (Rep.quotientToInvariants C (V.obj : Subgroup G))
        (fun u a => map_mk'_self_triv _ _ u a) i) z
      = cofinalNonposEL A i V z from rfl]
  rw [cofinalNonposASideTransportRecon A fm i hi f (cofinalNonposEL A i V z)]

end ClassFieldTheory
