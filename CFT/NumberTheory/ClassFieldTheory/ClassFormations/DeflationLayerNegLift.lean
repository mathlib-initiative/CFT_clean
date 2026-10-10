/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationTermCompactNeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationChainsTerm

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationNeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityLayerCompact


/-!
# Part: degree `i = -(n+1) ≤ -2` term-level lift of the plain-coefficient deflation
(`cf:universal-norms-lc`)

This module is the plain-coefficient analogue of the flexibility file's
`flexTransitionLiftComp` / `flexTransitionLift` (FlexibilityLayerCompact.lean),
specialised to the *deflation-only* factor (there is no third-iso transport
factor here) for the degrees `i = -(n+1) ≤ -2` clause.

Setting: `A : Rep k G` level-compact, `V U : OpenNormalSubgroup G`, `n : ℕ`,
`i = -(n+1) = Int.negSucc n`.  Write `A' := Rep.quotientToInvariants A V`,
`Q := (quotOfQuotONS V U).toSubgroup`, `interB := Rep.quotientToInvariants A' Q`.

## Main definition

* `deflationTateNegLift n : (tateComplex A').X (Int.negSucc n) ⟶
    (tateComplex interB).X (Int.negSucc n)` — the 5-factor `ModuleCat` composite
    (mirror of `flexTransitionLiftComp`, dropping the transport factor):
    `restrictionXIso(A').inv ≫ tateNegTermHom A' n ≫ deflationChainsTerm A' Q n
      ≫ tateNegTermInv interB n ≫ restrictionXIso(interB).hom`.

The cocycle preservation (`deflationTateNegLift_cycles`, this file) and descent
identity (`deflationTateNeg_desc`, this file) are proved here; the continuity
(`deflationTateNegLift_continuous`) deliverable is handled by the sibling proof
task `class-formations-6-5-5-5-2-4-2-2-1`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: the definition bodies and Mathlib APIs used here bind
`[Fintype _]`, while this module binds `[Finite _]` (`port-source`'s signatures; replaces its
file-level `attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteDeflationLayerNegLift (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A : Rep k G} (V U : OpenNormalSubgroup G) [Finite (G ⧸ V.toSubgroup)]

/-- **The explicit degree-`Int.negSucc n` term-level lift of the plain-coefficient
deflation** (`cf:universal-norms-lc`, blueprint.tex 7268–7302, degrees
`i = -(n+1) ≤ -2`).  It is the composite (as `ModuleCat` morphisms, then `.hom`)
of the five degree-matched term maps of the three homology factors of
`deflationTateNeg` on the level-compact layers, with `i = Int.negSucc n`:
`restrictionXIso(A').inv ≫ tateNegTermHom A' n ≫ deflationChainsTerm A' Q n
  ≫ tateNegTermInv interB n ≫ restrictionXIso(interB).hom`.

Plain-coefficient analogue of `flexTransitionLiftComp`
(FlexibilityLayerCompact.lean), dropping the final `restrictedInfTransTateTerm`
transport factor.  `deflationTateNeg_desc` (task `…-2-4-2-2-3`) pins it to the
actual `deflationTateNeg` on the concrete `Zⁱ/Bⁱ` homology models. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i = -(n+1) ≤ -2
@[implicit_reducible]
noncomputable def deflationTateNegLift (n : ℕ) :
    (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X (Int.negSucc n) ⟶
      (tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)).X (Int.negSucc n) :=
  ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) n
      ≫ deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup n
      ≫ tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup) n
      ≫ ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom

/-- **Continuity of the term-level plain-coefficient deflation lift**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302, degrees `i = -(n+1) ≤ -2`).
The underlying function of `deflationTateNegLift n` is, by `ModuleCat.hom_comp`,
the composition of the five factor functions; continuity assembles from the four
structural reindexing factors (threading `tateNegRestrictionTopology`) and the
deflation chains factor `wholeTermTopology_continuous_deflationChainsTerm`.
Plain-coefficient analogue of `flexTransitionLift_continuous`
(FlexibilityLayerCompact.lean), dropping the sixth (transport) factor. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i = -(n+1) ≤ -2
lemma deflationTateNegLift_continuous (hlc : IsLevelCompact A) (n : ℕ) :
    @Continuous _ _ (wholeTermTopology hlc V (Int.negSucc n))
      (interTermTopology A V U hlc (Int.negSucc n))
      ⇑(deflationTateNegLift V U n).hom := by
  set A' : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA'
  set interB : Rep k ((G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup) :=
    Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuotONS V U).toSubgroup with hinterB
  -- register endpoint + intermediate term topologies
  let := wholeTermTopology hlc V (Int.negSucc n)
  let := interTermTopology A V U hlc (Int.negSucc n)
  let := tateNegRestrictionTopology A' n (wholeTermTopology hlc V (Int.negSucc n))
  let := tateNegRestrictionTopology interB n
    (interTermTopology A V U hlc (Int.negSucc n))
  -- the five factor continuities
  have f1 := tateNegRestrictionTopology_continuous_reindex_inv A' n
    (wholeTermTopology hlc V (Int.negSucc n))
  have f2 := tateNegRestrictionTopology_continuous_tateNegTermHom A' n
    (wholeTermTopology hlc V (Int.negSucc n))
  have f3 : @Continuous _ _ (wholeTermTopology hlc V (Int.negSucc n))
      (interTermTopology A V U hlc (Int.negSucc n))
      ⇑(deflationChainsTerm A' (quotOfQuotONS V U).toSubgroup n).hom := by
    simp only [Int.negSucc_eq]
    exact wholeTermTopology_continuous_deflationChainsTerm V U hlc n
  have f4 := tateNegRestrictionTopology_continuous_tateNegTermInv interB n
    (interTermTopology A V U hlc (Int.negSucc n))
  have f5 := tateNegRestrictionTopology_continuous_reindex_hom interB n
    (interTermTopology A V U hlc (Int.negSucc n))
  -- `ModuleCat.hom_comp` turns the composite into the composition of the factors
  simp only [deflationTateNegLift, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact f5.comp (f4.comp (f3.comp (f2.comp f1)))

/-- **A chain map's degree-`n` component carries chains cocycles to chains
cocycles.**  Local re-derivation of the private helper `chainsMap_f_mem_ker_sc_g`
of `FlexibilityLayerCompact.lean`: for a morphism `φ` of homological complexes
over `ComplexShape.down ℕ`, `(K.sc n).g = K.d n (c.next n)` and `φ` commutes with
the boundary (`HomologicalComplex.Hom.comm`), so if `z ∈ ker (X.sc n).g` then
`(Y.sc n).g (φ.f n z) = φ.f (next n) ((X.sc n).g z) = 0`. -/
private lemma chainsMap_f_mem_ker_sc_g
    {X Y : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.down ℕ)}
    (φ : X ⟶ Y) (n : ℕ) (z : X.X n)
    (hz : ((X.sc n).g).hom z = 0) :
    ((Y.sc n).g).hom ((φ.f n).hom z) = 0 := by
  have hzd : (X.d n ((ComplexShape.down ℕ).next n)).hom z = 0 := by
    have := hz; simp only [HomologicalComplex.shortComplexFunctor_obj_g] at this; exact this
  have hcomm := φ.comm n ((ComplexShape.down ℕ).next n)
  have h2 := congrArg (fun m : X.X n ⟶ Y.X ((ComplexShape.down ℕ).next n) => m.hom z) hcomm
  simp only [ModuleCat.comp_apply] at h2
  have hgoal : (Y.d n ((ComplexShape.down ℕ).next n)).hom ((φ.f n).hom z) = 0 := by
    rw [h2, hzd, map_zero]
  simp only [HomologicalComplex.shortComplexFunctor_obj_g]
  exact hgoal

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Cocycle preservation of `deflationTateNegLift`** (`cf:universal-norms-lc`,
degrees `i = -(n+1) ≤ -2`): the term-level lift carries the whole-layer cocycles
`Zⁱ = ker g` of `Rep.quotientToInvariants A V.toSubgroup` into the intermediate whole-layer
cocycles of `Rep.quotientToInvariants A V.toSubgroup` at `quotOfQuotONS V U`.  Each of the five
factors is a component of an actual chain map / cocycle-preserving map, threaded
factor by factor exactly as `flexTransitionLift_cycles_le_two`
(FlexibilityLayerCompact.lean), dropping the sixth transport factor:
`restrictionXIso.inv` then `tateNegTermHom` by `tateNegTermHom_mem_ker`; the
middle `deflationChainsTerm` by `chainsMap_f_mem_ker_sc_g` applied to
`chainsMap (mk' Q) (deflCoeff A' Q)`; `tateNegTermInv` then `restrictionXIso.hom`
by `tateNegTermInv_restrictionXIso_mem_cycles`.

The domain/codomain cocycle-submodule shapes are fixed against
`WholeLayerCompact.lean:401`: `wholeLayerCycles A' W i = ker ((tateComplex
(Rep.quotientToInvariants A' W.toSubgroup)).sc i).g`, so the domain is `wholeLayerCycles A V …`
(since `Rep.quotientToInvariants A V.toSubgroup` is `A'`) and the codomain is
`wholeLayerCycles (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U) …`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i = -(n+1) ≤ -2
lemma deflationTateNegLift_cycles (n : ℕ) [NeZero n] :
    ∀ z ∈ wholeLayerCycles A V (Int.negSucc n),
      (deflationTateNegLift V U n).hom z ∈
        wholeLayerCycles (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U)
          (Int.negSucc n) := by
  intro z hz
  -- Factors 1+2: `restrictionXIso.inv` then `tateNegTermHom` land in the chains
  -- cocycles `ker ((inhomogeneousChains A').sc n).g`.
  have h1 := tateNegTermHom_mem_ker (Rep.quotientToInvariants A V.toSubgroup) n ⟨z, hz⟩
  -- Factor 3: `deflationChainsTerm A' Q n = (chainsMap (mk' Q) (deflCoeff A' Q)).f n`
  -- is a chain-map component, so it preserves chains cocycles.
  have h2 := chainsMap_f_mem_ker_sc_g
    (groupHomology.chainsMap (QuotientGroup.mk' (quotOfQuotONS V U).toSubgroup)
      (deflCoeff (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U).toSubgroup)) n
    _ (LinearMap.mem_ker.mp h1)
  -- Factors 4+5: `tateNegTermInv` then `restrictionXIso.hom` land back in the Tate
  -- cocycles at `Int.negSucc n`.
  have h3 := tateNegTermInv_restrictionXIso_mem_cycles
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuotONS V U).toSubgroup) n
    ⟨_, LinearMap.mem_ker.mpr h2⟩
  -- Unfold `deflationTateNegLift` into the five-factor composite acting on `z`.
  simpa only [deflationTateNegLift, deflationChainsTerm, wholeLayerCycles, wholeLayerSc,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h3

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent identity pinning `deflationTateNeg` to `deflationTateNegLift`**
(`cf:universal-norms-lc`, degrees `i = -(n+1) ≤ -2`): on the concrete `Zⁱ/Bⁱ`
homology models, the cocycle map induced by the term-level lift
`deflationTateNegLift V U n` descends to the conjugate of the plain-coefficient
deflation `deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) (Int.negSucc n) hi`
(equivalently `deflationTateNeg`, via `deflation_apply_neg`/`deflationTateNeg_eq`)
by the two `wholeLayerHomologyEquiv` model equivalences.

Plain-coefficient, deflation-only analogue of `wholeTransitionLift_desc`
(WholeLayerHomologyCompact.lean) and `flexTransitionLift_desc`
(FlexibilityLayerCompact.lean): unfold `deflation` into the *three* homology
factors `tateNegIsoHomology.hom ≫ deflationHomology ≫ tateNegIsoHomology.inv`
(there is no fourth transport factor here) and rewrite factor-by-factor with the
three induced-homology `mkQ` identities `tateNegIsoHomology_hom_mkQ`,
`deflationHomology_mkQ`, `tateNegIsoHomology_inv_mkQ`.  Feeds the assembly
`interLayerTopology_continuous_deflationNeg` (`class-formations-6-5-5-5-2-4-2`). -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i = -(n+1) ≤ -2
-- Long proof (≈81 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly statement bulk: the proof peels the three homology
--   factors of `deflationTateNeg` (`tateNegIsoHomology.hom`, `deflationHomology`,
--   `tateNegIsoHomology.inv`) one `mkQ` lemma at a time, and each step must state its cocycle
--   witness in full over the nested `Rep.quotientToInvariants` coefficients.
-- * General lemma to extract, or a construction to fix?  The mathematical steps are already
--   extracted (`tateNegIsoHomology_hom_mkQ`, `deflationHomology_mkQ`,
--   `tateNegIsoHomology_inv_mkQ`, `chainsMap_f_mem_ker_sc_g`).  What remains is a
--   construction gap: `wholeLayerHomologyEquiv` has no `mkQ` API of its own, so the goal is
--   first restated (`change`) in the raw `moduleCatHomologyIso` spelling; such a lemma in
--   `WholeLayerCompact` would delete that restatement (recorded in the annotation).
-- * Strategy suboptimal or circular?  Neither: it uses `deflationTateNegLift_cycles`, never
--   this lemma, and mirrors `flexTransitionLift_desc`.
lemma deflationTateNeg_desc (n : ℕ) [NeZero n] (hi : (Int.negSucc n : ℤ) ≤ 0)
    (z : ↥(wholeLayerCycles A V (Int.negSucc n))) :
    wholeLayerHomologyEquiv (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U)
        (Int.negSucc n)
        ((ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi).hom
          ((wholeLayerHomologyEquiv A V (Int.negSucc n)).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(deflationTateNegLift V U n).hom z.val,
              deflationTateNegLift_cycles V U n z.val z.property⟩ :
            ↥(wholeLayerCycles (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U)
              (Int.negSucc n))) := by
  have hres : (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  -- peel helper: `e.hom x = y → x = e.inv y` for a `ModuleCat` iso.
  have peel : ∀ {W₁ W₂ : ModuleCat.{u} k} (e : W₁ ≅ W₂) (x : W₁) (y : W₂),
      e.hom.hom x = y → x = e.inv.hom y := by
    intro W₁ W₂ e x y hxy
    rw [← hxy, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- Restate the goal in the raw `moduleCatHomologyIso` spelling (defeq to
  -- `wholeLayerHomologyEquiv`) so the three `mkQ` lemmas match syntactically.
  change ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))).sc (Int.negSucc n)).moduleCatHomologyIso.hom.hom
        ((ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi).hom
          (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).sc
              (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(deflationTateNegLift V U n).hom z.val,
              deflationTateNegLift_cycles V U n z.val z.property⟩ :
            ↥(wholeLayerCycles (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U)
              (Int.negSucc n)))
  -- Unfold the deflation into the three homology factors.
  rw [ContinuousCohomology.deflation_apply_neg (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) hi n (Int.negSucc_eq n ▸ rfl),
    ContinuousCohomology.deflationTateNeg_eq (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Factor 1+2 (`restrictionXIso.inv ≫ tateNegTermHom`): chains cocycle.
  have hz1 : (tateNegTermHom (Rep.quotientToInvariants A V.toSubgroup) n).hom
      (((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n) hres).inv.hom z.val)
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants A V.toSubgroup)).sc n).g.hom :=
    tateNegTermHom_mem_ker (Rep.quotientToInvariants A V.toSubgroup) n z
  have h1 :=
      peel _ _ _ (tateNegIsoHomology_hom_mkQ (Rep.quotientToInvariants A V.toSubgroup) n z hz1)
  set t1 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (Rep.quotientToInvariants A V.toSubgroup)).sc n).g.hom := ⟨_, hz1⟩ with ht1
  -- Factor 3 (`deflationChainsTerm`): chains cocycle (component of a chain map).
  have hz2 : (deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup) n).hom t1.val
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).sc n).g.hom := by
    exact chainsMap_f_mem_ker_sc_g
      (groupHomology.chainsMap
        (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      n t1.val (LinearMap.mem_ker.mp t1.2)
  have h2 := peel _ _ _ (deflationHomology_mkQ (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuot V.toSubgroup U.toSubgroup) n t1 hz2)
  set t2 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))).sc n).g.hom := ⟨_, hz2⟩ with ht2
  -- Factor 4+5 (`tateNegTermInv ≫ restrictionXIso.hom`): Tate cocycle.
  have hz3 : ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n) hres).hom.hom
        ((tateNegTermInv (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)) n).hom t2.val)
      ∈ LinearMap.ker ((tateComplex
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))).sc (Int.negSucc n)).g.hom :=
    tateNegTermInv_restrictionXIso_mem_cycles
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) n t2
  have h3 := peel _ _ _ (tateNegIsoHomology_inv_mkQ
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) n t2 hz3)
  set t3 : LinearMap.ker ((tateComplex
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))).sc (Int.negSucc n)).g.hom := ⟨_, hz3⟩ with ht3
  rw [h1, h2, h3, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  -- Close by the underlying-vector equality: the five-factor composite
  -- `deflationTateNegLift.hom z.val` is defeq to `t3.val`.
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [ht3]
  simp only [deflationTateNegLift, deflationChainsTerm, ModuleCat.hom_comp,
    LinearMap.comp_apply, ht2, ht1]
  rfl

end ClassFieldTheory
