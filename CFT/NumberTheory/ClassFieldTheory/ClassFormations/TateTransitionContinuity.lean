/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportLayerContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationLayerNegOne

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationLayerNegLift


/-!
# Part 9: continuity of the deflation transition maps between the level-compact Tate layers

Final assembly of the deflation transition-continuity result
(`class-formations-6-5-5-5-2-4`, blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`, "all transition maps are continuous").

For `A : Rep k G` level-compact, `V U : OpenNormalSubgroup G` with `V ≤ U`, and
`i ≤ 0`, the categorical profinite Tate transition
`tateProfiniteTransition A hVU i hi : Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)` is continuous
for the compact-Hausdorff layer topologies `wholeLayerTopology` on source and
target (`class-formations-6-5-5-5-1`).

## Route

`tateProfiniteTransition = deflation ≫ transport` (`tateProfiniteTransition_eq`).
The transport factor
`T = tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm
      (infTransCoeffIso A V U hVU) i`
is continuous from the intermediate layer topology `interLayerTopology A V U hlc i`
to the target `wholeLayerTopology hlc U i` by `transportLayer_continuous_hom`
(`class-formations-6-5-5-5-2-3`). The deflation factor
`deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi` is continuous from
`wholeLayerTopology hlc V i` to the same intermediate layer topology; this is
provided per degree:
* `i = 0` — `interLayerTopology_continuous_deflationTateZero`
  (`class-formations-6-5-5-5-2-2`, in `DeflationTermCompact.lean`);
* `i = -1` — `interLayerTopology_continuous_deflationNegOne`
  (`class-formations-6-5-5-5-2-4-1`);
* `i ≤ -2` — `interLayerTopology_continuous_deflationNeg`
  (`class-formations-6-5-5-5-2-4-2`).

Composing the two continuous factors across the shared intermediate layer
topology gives the transition continuity.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep k G) (V U : OpenNormalSubgroup G)
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] in
/-- **Deflation transition continuity, degree `-1` (layer topologies).**
Continuity of the underlying map of the degree-`(-1)` deflation
`deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) (-1)` from the source whole-layer
topology `wholeLayerTopology hlc V (-1)` to the intermediate layer topology
`interLayerTopology A V U hlc (-1)`.

Deferred to `class-formations-6-5-5-5-2-4-1`: bridge the term-level continuity
`interTermTopology_continuous_coeffNormNormKer` (`DeflationTermCompactNegOne.lean`)
to the layer level through the modified-homology presentation and
`deflationTateNegOne_conj`, mirroring the degree-`0` proof
`interLayerTopology_continuous_deflationTateZero`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (iii) deg -1
theorem interLayerTopology_continuous_deflationNegOne (hlc : IsLevelCompact A) :
    @Continuous _ _ (wholeLayerTopology hlc V (-1)) (interLayerTopology A V U hlc (-1))
      ⇑(ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) (-1) (by norm_num)).hom := by
  rw [ContinuousCohomology.deflation_apply_negOne,
    ContinuousCohomology.deflationTateNegOne]
  -- `deflationTateNegOne = inv ≫ ofHom (mapQ coeffNormNormKer) ≫ hom`
  -- across the modified-homology presentation quotient topologies.
  refine @Continuous.congr _ _
    (wholeLayerTopology hlc V (-1)) (interLayerTopology A V U hlc (-1)) _ _
    (@Continuous.comp _ _ _
      (wholeLayerTopology hlc V (-1)) (negOnePresTopoInter A V U hlc)
      (interLayerTopology A V U hlc (-1)) _ _
      (negOnePres_continuous_target A V U hlc)
      (@Continuous.comp _ _ _
        (wholeLayerTopology hlc V (-1)) (negOnePresTopoWhole A V hlc)
        (negOnePresTopoInter A V U hlc) _ _
        (negOnePres_continuous_mapQ A V U hlc)
        (negOnePres_continuous_source A V hlc)))
    (fun x => rfl)

omit [TotallyDisconnectedSpace G] in
/-- **Deflation transition continuity, degrees `i ≤ -2` (layer topologies).**
Continuity of the underlying map of the degree-`i` deflation
`deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi` (for `i ≤ -2`) from the source
whole-layer topology `wholeLayerTopology hlc V i` to the intermediate layer
topology `interLayerTopology A V U hlc i`.

Deferred to `class-formations-6-5-5-5-2-4-2`: apply the reusable homology-map
continuity engine `scLayer_continuous_homologyMap` (`class-formations-6-5-5-5-2-1`)
to the deflation chain map, using the term-level continuity
`wholeTermTopology_continuous_deflationChainsTerm` (`DeflationTermCompactNeg.lean`)
threaded through the homology-duality presentation of `deflationTateNeg`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (i) deg ≤ -2
-- Proof length (~95 lines). Necessary as written: it inlines the descent plumbing (term lift →
-- cocycles → boundary quotient → homology equivalence) of `scLayer_continuous_homologyMap` /
-- `wholeLayerTopology_continuous_of_lift` (WholeLayerCompact.lean), because source and target
-- live over different ambient groups (`G ⧸ V` and `(G ⧸ V) ⧸ (U/V)`), which those engines do not
-- allow. General lemma: a heterogeneous-ambient version of that engine would shrink this to the
-- three landed inputs (`deflationTateNegLift_continuous`, `_cycles`, `deflationTateNeg_desc`);
-- not extracted here because this is its only consumer in `port-source`. Strategy: not circular
-- (the inputs are proved in earlier modules).
theorem interLayerTopology_continuous_deflationNeg (hlc : IsLevelCompact A)
    (i : ℤ) (hi : i ≤ 0) (hi2 : i ≤ -2) :
    @Continuous _ _ (wholeLayerTopology hlc V i) (interLayerTopology A V U hlc i)
      ⇑(ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) i hi).hom := by
  -- Reindex `i = Int.negSucc n` (`i ≤ -2` ⇒ `n ≥ 1`, `NeZero n`).
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n :=
    ⟨(-i - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
  have : NeZero n := ⟨by have := hi2; omega⟩
  -- The endpoints are the source/target whole-layer topologies over the two
  -- ambient groups `G ⧸ V` (source) and `(G ⧸ V) ⧸ (U/V)` (target); the target is
  -- `interLayerTopology = wholeLayerTopology (interLevelCompact A V hlc)
  -- (quotOfQuotONS V U)` by `rfl`.  We run the whole-layer descent-plumbing
  -- argument inline (the heterogeneous-ambient analogue of
  -- `wholeLayerTopology_continuous_of_lift`, WholeLayerCompact.lean), consuming the
  -- three landed pieces `deflationTateNegLift_continuous`,
  -- `deflationTateNegLift_cycles`, `deflationTateNeg_desc`.
  change @Continuous _ _ (wholeLayerTopology hlc V (Int.negSucc n))
    (wholeLayerTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (Int.negSucc n))
    ⇑(ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi).hom
  set A₂ : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA₂
  set g := ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi with hg
  set φ := (deflationTateNegLift (A := A) V U n).hom with hφ
  have hZ : ∀ x ∈ wholeLayerCycles A V (Int.negSucc n),
      φ x ∈ wholeLayerCycles A₂ (quotOfQuotONS V U) (Int.negSucc n) :=
    deflationTateNegLift_cycles V U n
  -- endpoint + intermediate topologies for source (`A V`) and target (`A₂, U/V`)
  let tT₁ : TopologicalSpace ((wholeLayerSc A V (Int.negSucc n)).X₂) :=
    wholeTermTopology hlc V (Int.negSucc n)
  let tT₂ : TopologicalSpace ((wholeLayerSc A₂ (quotOfQuotONS V U) (Int.negSucc n)).X₂) :=
    wholeTermTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (Int.negSucc n)
  let tC₁ : TopologicalSpace ↥(wholeLayerCycles A V (Int.negSucc n)) :=
    wholeCyclesTopology hlc V (Int.negSucc n)
  let tC₂ : TopologicalSpace ↥(wholeLayerCycles A₂ (quotOfQuotONS V U) (Int.negSucc n)) :=
    wholeCyclesTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (Int.negSucc n)
  let tQ₁ : TopologicalSpace (wholeLayerQuot A V (Int.negSucc n)) :=
    wholeQuotTopology hlc V (Int.negSucc n)
  let tQ₂ : TopologicalSpace (wholeLayerQuot A₂ (quotOfQuotONS V U) (Int.negSucc n)) :=
    wholeQuotTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (Int.negSucc n)
  let tL₁ : TopologicalSpace
      ((_root_.tateCohomologyFunctor (Int.negSucc n)).obj
        (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerTopology hlc V (Int.negSucc n)
  let tL₂ : TopologicalSpace
      ((_root_.tateCohomologyFunctor (Int.negSucc n)).obj
        (Rep.quotientToInvariants A₂ (quotOfQuotONS V U).toSubgroup)) :=
    wholeLayerTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) (Int.negSucc n)
  -- continuity of the term-level lift `φ`
  have hcont : @Continuous _ _ tT₁ tT₂ ⇑φ :=
    deflationTateNegLift_continuous V U hlc n
  -- restricted cocycle map `ψ_Z : Zⁱ_source → Zⁱ_target`
  set ψ_Z : ↥(wholeLayerCycles A V (Int.negSucc n)) →
      ↥(wholeLayerCycles A₂ (quotOfQuotONS V U) (Int.negSucc n)) :=
    fun z => ⟨φ z.val, hZ z.val z.property⟩ with hψZ
  have hval₁ : @Continuous _ _ tC₁ tT₁
      (Subtype.val : ↥(wholeLayerCycles A V (Int.negSucc n)) → _) :=
    @continuous_induced_dom _ _ (Subtype.val) tT₁
  have hφval : @Continuous _ _ tC₁ tT₂
      (fun z : ↥(wholeLayerCycles A V (Int.negSucc n)) => φ z.val) :=
    @Continuous.comp _ _ _ tC₁ tT₁ tT₂ _ _ hcont hval₁
  have hψc : @Continuous _ _ tC₁ tC₂ ψ_Z :=
    hφval.subtype_mk (fun z => hZ z.val z.property)
  have hmk₂ : @Continuous _ _ tC₂ tQ₂
      ⇑(wholeLayerBoundaries A₂ (quotOfQuotONS V U) (Int.negSucc n)).mkQ :=
    (wholeLayerBoundaries A₂ (quotOfQuotONS V U) (Int.negSucc n)).continuous_mkQ
  have key : @Continuous _ _ tC₁ tQ₂ (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmk₂.comp hψc
  have hφq : @Continuous _ _ tQ₁ tQ₂
      (fun q => wholeLayerHomologyEquiv A₂ (quotOfQuotONS V U) (Int.negSucc n)
        (g.hom ((wholeLayerHomologyEquiv A V (Int.negSucc n)).symm q))) := by
    refine ((wholeLayerBoundaries A V (Int.negSucc n)).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    -- `backward.isDefEq.respectTransparency.types` (Lean v4.35): the carrier of
    -- `wholeLayerQuot` is Mathlib's `moduleCatLeftHomologyData.H` (a quotient of the cycles of
    -- `(wholeLayerSc …).X₂`), and `Function.comp_apply` only unifies through it at `default`;
    -- removing the option makes this `simp` fail with "made no progress".
    set_option backward.isDefEq.respectTransparency.types false in
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (deflationTateNeg_desc V U n hi z).symm
  have he₁ : @Continuous _ _ tL₁ tQ₁ ⇑(wholeLayerHomologyEquiv A V (Int.negSucc n)) :=
    (Equiv.toHomeomorphOfIsInducing
      (wholeLayerHomologyEquiv A V (Int.negSucc n)).toEquiv ⟨rfl⟩).continuous
  have he₂ : @Continuous _ _ tQ₂ tL₂
      ⇑(wholeLayerHomologyEquiv A₂ (quotOfQuotONS V U) (Int.negSucc n)).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (wholeLayerHomologyEquiv A₂ (quotOfQuotONS V U) (Int.negSucc n)).toEquiv
        ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tL₁ tL₂
      (fun x => (wholeLayerHomologyEquiv A₂ (quotOfQuotONS V U) (Int.negSucc n)).symm
        ((fun q => wholeLayerHomologyEquiv A₂ (quotOfQuotONS V U) (Int.negSucc n)
          (g.hom ((wholeLayerHomologyEquiv A V (Int.negSucc n)).symm q)))
          (wholeLayerHomologyEquiv A V (Int.negSucc n) x))) :=
    (he₂.comp hφq).comp he₁
  have hfin : @Continuous _ _ tL₁ tL₂ ⇑g.hom :=
    hcomp.congr (fun x => by simp only [AddEquiv.symm_apply_apply])
  exact hfin

omit [TotallyDisconnectedSpace G] in
/-- **Deflation transition continuity, all degrees `i ≤ 0` (layer topologies).**
Continuity of the deflation factor of `tateProfiniteTransition` from the source
whole-layer topology `wholeLayerTopology hlc V i` to the intermediate layer
topology `interLayerTopology A V U hlc i`, assembled by the `i ≤ 0` case split
into the three degree clauses. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (layer form)
theorem interLayerTopology_continuous_deflation (hlc : IsLevelCompact A)
    (i : ℤ) (hi : i ≤ 0) :
    @Continuous _ _ (wholeLayerTopology hlc V i) (interLayerTopology A V U hlc i)
      ⇑(ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) i hi).hom := by
  by_cases h0 : i = 0
  · subst h0
    have h := interLayerTopology_continuous_deflationTateZero (A := A) V hlc U
    rw [ContinuousCohomology.deflation_apply_zero]
    exact h
  · by_cases h1 : i = -1
    · subst h1
      exact interLayerTopology_continuous_deflationNegOne A V U hlc
    · exact interLayerTopology_continuous_deflationNeg A V U hlc i hi (by omega)

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the profinite Tate deflation transition on the level-compact
layers** (`class-formations-6-5-5-5-2-4`, blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`).  For `V ≤ U` open normal in `G` and `i ≤ 0`,
the categorical deflation transition
`tateProfiniteTransition A hVU i hi : Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)` is continuous
for the compact-Hausdorff layer topologies `wholeLayerTopology hlc V i` and
`wholeLayerTopology hlc U i` (`class-formations-6-5-5-5-1`).

Route: `tateProfiniteTransition_eq` factors the map as `deflation ≫ transport`;
compose the deflation-factor continuity `interLayerTopology_continuous_deflation`
(into the intermediate layer topology) with the transport-factor continuity
`transportLayer_continuous_hom` (out of it). -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateProfiniteTransition_continuous (hlc : IsLevelCompact A) (i : ℤ) (hi : i ≤ 0) :
    @Continuous _ _ (wholeLayerTopology hlc V i) (wholeLayerTopology hlc U i)
      ⇑(ContinuousCohomology.tateProfiniteTransition A hVU i hi).hom := by
  let tV : TopologicalSpace
      ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerTopology hlc V i
  let tInt : TopologicalSpace ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)) :=
    interLayerTopology A V U hlc i
  let tU : TopologicalSpace
      ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U i
  have hdefl : @Continuous _ _ tV tInt
      ⇑(ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) i hi).hom :=
    interLayerTopology_continuous_deflation A V U hlc i hi
  have htrans : @Continuous _ _ tInt tU
      ⇑(transportTateCohomIso A V U hVU i).hom.hom :=
    transportLayer_continuous_hom A V U hVU hlc i
  have hcomp := htrans.comp hdefl
  rw [ContinuousCohomology.tateProfiniteTransition_eq]
  refine hcomp.congr (fun x => ?_)
  rfl

end ClassFieldTheory
