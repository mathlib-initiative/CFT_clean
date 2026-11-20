/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerColumnDelta

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityNegOneCompatSquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityEpiFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroDeflationProjBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroSnakeTargetProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetProjection


/-!
# The `π`-form of the first-factor snake map (bridge to `tateProfiniteπ`)
(`prop:profinite-cup-compat-divisible-neg`, LAYER route)

Building block `profinite-cup-10-5-1` for the negative branch of
`prop:profinite-cup-compat` (`profiniteCup_compat_evalDelta_divisible_neg`,
`CFT/ProfiniteCup/Compat.lean`), blueprint.tex ~6790–6826.

Block `profinite-cup-10-4` (`tateδLES_comp_flexibilityLimitπ`,
`LayerColumnDelta.lean`) identifies the first-factor snake map `tateδLES` through
the **`cf:flexibility`** limit projections `flexibilityLimitπ` (the
`A(U) ⊆ A^U` universal-norm inverse system).  The final assembly
(`profinite-cup-10-5`), however, reads the negative/Tate cup factor through the
**deflation** limit projection `tateProfiniteπ` (`Tate.lean`, the `A^U` inverse
system).  These are two limit descriptions of the *same* profinite Tate group,
identified by the flexibility comparison isomorphism (`cf:flexibility`).

This module bridges the two.  The reusable core is
`FlexibleFamily.flexibility_hom_comp_flexibilityLimitπ_inclusion`: for `i ≤ -1`
the deflation projection `tateProfiniteπ A i U` factors as the flexibility iso
followed by the flexibility projection and the layerwise inclusion
`A(U) ⊆ A^U`.  Precomposing block `10-4` with the (residual) inclusion then
re-expresses the target of the snake identity through `tateProfiniteπ`, giving
the **`π`-form**
`tateδLES_comp_tateProfiniteπ` (strict branch `m ≤ -2`):

  `tateδLES … n hn ≫ tateProfiniteπ A' (n+1) U`
    `= flexSrc.hom ≫ (unUnivNormFamily A'').flexibilityLimitπ n U`
      `≫ unSurjColumnδFlex' … U ≫ (tateCohomologyFunctor (n+1)).map (inclusion U)`,

i.e. the deflation-`U`-projection of `δα̂` is the finite-layer universal-norm
column boundary of the flexibility-`U`-reading of `α̂`, included up to the full
invariants `A'^U`.  This is exactly the form the final assembly consumes for the
first (`Hom(-,C)`) factor at degrees `m ≤ -2`; the `m = -1` endpoint
(target degree `m + 1 = 0`) uses `tateδLES_neg_one` and is handled separately.

## Main results

* `ClassFieldTheory.FlexibleFamily.flexibility_hom_comp_flexibilityLimitπ_inclusion`
  — the reusable `cf:flexibility`↔`tateProfiniteπ` bridge.
  -- blueprint.tex cf:flexibility
* `ClassFieldTheory.tateδLES_comp_tateProfiniteπ` — the `π`-form of block
  `10-4` for the strict negative branch `n + 1 ≤ -1`.
  -- blueprint.tex cf:tate-les-lc(i), cf:flexibility

## Reuse

`FlexibleFamily.flexibilityLimitπ_comp_inclusion`,
`FlexibleFamily.flexibilityComparison_isIso_negOne`,
`FlexibleFamily.flexibilityComparison_isIso_le_negTwo`, `flexibility`,
`tateProfiniteπ`, `tateδLES_comp_flexibilityLimitπ` (block `10-4`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace FlexibleFamily

variable {A : Rep k G}

/-- **The `cf:flexibility`↔`tateProfiniteπ` bridge.**  For a level-compact `A`, a
`FlexibleFamily A`, `i ≤ -1`, and `U` open normal, the deflation limit projection
`tateProfiniteπ A i U` (reading the layer `Θⁱ(G/U, A^U)`) equals the flexibility
isomorphism `flexibility` followed by the flexibility-limit projection
`flexibilityLimitπ` (reading `Θⁱ(G/U, A(U))`) and the layerwise inclusion
`A(U) ⊆ A^U`.  This is the cone-leg identity `flexibilityLimitπ_comp_inclusion`
transported across the flexibility comparison iso `flexibility.hom = inv comp`. -/
-- blueprint.tex cf:flexibility (identifying the flexibility and deflation limit projections)
theorem flexibility_hom_comp_flexibilityLimitπ_inclusion (hlc : IsLevelCompact A)
    (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (U : OpenNormalSubgroup G) :
    (flexibility hlc F hcl hi).hom ≫ F.flexibilityLimitπ i hi U
        ≫ (tateCohomologyFunctor i).map (F.inclusion U)
      = tateProfiniteπ A i (by omega) U := by
  have : IsIso (F.flexibilityComparison i hi) := by
    rcases eq_or_lt_of_le hi with h | h
    · subst h; exact F.flexibilityComparison_isIso_negOne hlc hcl hi
    · exact F.flexibilityComparison_isIso_le_negTwo hlc hcl hi (by omega)
  -- `flexibility` is `(asIso comparison).symm`, so its `.inv` is the comparison.
  rw [F.flexibilityLimitπ_comp_inclusion i hi U, ← Category.assoc,
    ← flexibility_inv hlc F hcl hi, Iso.hom_inv_id, Category.id_comp]

end FlexibleFamily

/-- **The `π`-form of block `10-4` (strict negative branch `n + 1 ≤ -1`)**
(blueprint `cf:tate-les-lc`(i), `cf:flexibility`).  The deflation-`U`-projection
`tateProfiniteπ A' (n+1) U` of the first-factor snake map `tateδLES` equals the
finite-layer universal-norm column boundary `unSurjColumnδFlex'` of the
flexibility-`U`-reading of the source, included up to the full invariants
`A'^U` via the layerwise inclusion `A'(U) ⊆ A'^U`.  This is block
`10-4` (`tateδLES_comp_flexibilityLimitπ`) transported across the
`cf:flexibility`↔`tateProfiniteπ` bridge
`flexibility_hom_comp_flexibilityLimitπ_inclusion` on the target.  It is the form
the final assembly (`profinite-cup-10-5`) consumes for the first (`Hom(-,C)`)
factor at degrees `m ≤ -2`; the `m = -1` endpoint (target degree `m + 1 = 0`)
uses `tateδLES_neg_one` and is handled separately. -/
-- blueprint.tex cf:tate-les-lc(i) (tateδLES = lim_U of layer column δ's, m ≤ -2)
-- blueprint.tex cf:flexibility (deflation limit projection tateProfiniteπ of the target)
theorem tateδLES_comp_tateProfiniteπ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
        ≫ tateProfiniteπ A' (n + 1) (by omega) U.obj
      = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U.obj) := by
  -- Block `10-4`: the flexibility-limit-π form of the snake identity.
  have h104 := tateδLES_comp_flexibilityLimitπ A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj h n hn hn1 U
  -- The `cf:flexibility`↔`tateProfiniteπ` bridge on the residual family for `A'`.
  have hbridge := FlexibleFamily.flexibility_hom_comp_flexibilityLimitπ_inclusion hA'
      (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1 U.obj
  -- Replace the deflation projection on the target by its flexibility form.
  rw [← hbridge]
  -- Postcompose block `10-4` with the layerwise inclusion `A'(U) ⊆ A'^U` and
  -- normalise associativity; the `flexibilityLimitπ (flexibleFamilyResidual)`
  -- and `limit.π (unResidualFamily.flexibilityDiagram)` legs are defeq, absorbed
  -- by `exact`.
  have key : (tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
        ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
            (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).hom
        ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U.obj)
      ≫ (tateCohomologyFunctor (n + 1)).map
          ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U.obj)
      = ((flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n)
      ≫ (tateCohomologyFunctor (n + 1)).map
          ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U.obj) :=
    congrArg (· ≫ (tateCohomologyFunctor (n + 1)).map
      ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U.obj)) h104
  simp only [Category.assoc] at key ⊢
  exact key

/-! ## The endpoint `n = -1` (target degree `0`)

At the endpoint `n = m = -1` the target degree is `m + 1 = 0`, and `cf:flexibility`
(which only applies to degrees `≤ -1`) no longer identifies the target.  Instead the
connecting map is the terminal snake map `tateδZero` (`tateδLES_neg_one`), whose
target is reconciled with `tateProfinite A' 0` through the sorry-free degree-`0`
presentation `tateδZeroSnakeTargetIso`.  The deflation projection `tateProfiniteπ A' 0`
is bridged to the isoQuot layer projection `projA_U A'` by the degree-`0` bridge
`tateProfiniteπ_zero_eq_projA_U` (block `profinite-cup-10-5-1-1`).  Combining these
two target identifications, the deflation-`U`-projection of `tateδZero` reads (through
the per-layer Tate identification `profiniteLayerTateZeroIso A' U`) as the finite-layer
column boundary `unSnakeδFactored_U` of the flexibility-`U`-reading of the source,
pushed to `layerTateZero A' U = A'^G / N_{G/U}A'^U` by the residual-to-full further
quotient `residualToLayerTate`. -/

-- `hA'` is unused in the body but is part of `port-source`'s signature (consumers pass it).
set_option linter.unusedVariables false in
/-- **The residual-to-full degree-`0` further quotient.**  The honest snake target
`unSnakeTarget A' … U = cokernel(unResidualNorm … U) = A'^G / N_{G/U}A'(U)_res`
further-quotients onto the full layer Tate group
`layerTateZero A' U = A'^G / N_{G/U}A'^U`, because the residual universal norms
`A'(U)_res = i⁻¹(A(U)) ⊆ A'^U` (`unResidualNorm_mem_normImage`).  This is the
degree-`0` endpoint analogue of the layerwise inclusion `A'(U) ⊆ A'^U` used in the
strict branch. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^G/N_{G/U}A'(U) ↠ A'^G/N_{G/U}A'^U`, endpoint)
noncomputable def residualToLayerTate (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    unSnakeTarget A' A A'' i j hij hexact hmono U ⟶ ModuleCat.of k (layerTateZero A' U) :=
  (ModuleCat.cokernelIsoRangeQuotient
      (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))).hom
    ≫ ModuleCat.ofHom (Submodule.mapQ
        (LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U))
        ((normImage A' U).comap (invariants A'.ρ).subtype) LinearMap.id (by
          rw [Submodule.comap_id]
          rintro y hy
          obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
          rw [Submodule.mem_comap, Submodule.subtype_apply]
          exact unResidualNorm_mem_normImage A' A A'' i j hij hexact hmono U x))

-- 400000 heartbeats: the final quotient `ext` composes `tateProfiniteπ`, the two
-- universal-norm presentation isos, and the layer cokernel projections over the heavy
-- `invariants`/`unResidualNorm` carriers (a measured `whnf` offender, ELABORATION.md);
-- no transport-API case applies (bespoke `isoQuot`/cokernel cancellation, not a
-- shift/seam transport).  Measured: times out at the default 200000; `port-source`
-- needed 800000 before the `projA_U_quot_mk`/`deflationLayerFurtherQuot_mk` API rewrites.
set_option maxHeartbeats 400000 in -- the `whnf`-heavy quotient `ext` (comment above)
omit [TotallyDisconnectedSpace G] in
/-- **Target-side degree-`0` reconciliation.**  Post-composing the snake-target
presentation `tateδZeroSnakeTargetIso` with the deflation projection
`tateProfiniteπ A' 0 U` (read through `profiniteLayerTateZeroIso A' U`) equals the
honest per-layer projection `unSnakeTargetProj … U` followed by the residual-to-full
further quotient `residualToLayerTate`.  Both sides send a limit element (through the
reconcile iso) to the layer class `[c]` in `layerTateZero A' U` of a representative
invariant `c ∈ A'^G`. -/
-- blueprint.tex cf:tate-les-lc(i), profinite-cohom:topology(ii) (deg-0 target reconcile, A'-side)
theorem tateδZeroSnakeTargetIso_hom_comp_tateProfiniteπ_zero
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteπ A' 0 (le_refl 0) U.obj
        ≫ (profiniteLayerTateZeroIso A' U.obj).hom
      = unSnakeTargetProj A' A A'' i j hij hexact hmono h U
        ≫ residualToLayerTate A' A A'' i j hij hexact hmono hA' U.obj := by
  -- Bridge the deflation projection to the isoQuot layer projection (block 10-5-1-1).
  rw [tateProfiniteπ_zero_eq_projA_U A' hA' U.obj]
  -- F2: the reconcile iso followed by the layer quotient map is the honest projection.
  rw [← unSnakeTargetReconcileIso_hom_comp_layerQuotMap
    A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h U]
  -- Unfold `tateδZeroSnakeTargetIso = reconcile ≪≫ (isoQuot A').symm` and `projA_U`.
  rw [tateδZeroSnakeTargetIso, Iso.trans_hom, Iso.symm_hom, projA_U, residualToLayerTate]
  -- Cancel `(isoQuot A').inv ≫ (isoQuot A').hom = 𝟙` and `cokIsoRQ.inv ≫ cokIsoRQ.hom = 𝟙`
  -- inside the composite (both sit under the shared leading `unSnakeTargetReconcileIso.hom`).
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Cancel the shared leading `unSnakeTargetReconcileIso.hom`.
  congr 1
  -- Both sides are morphisms out of `A'^G/N_G A'`; check on a representative `[c]`.
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  -- LHS through the two identity `mapQ`s reduces to the layer class `[c]`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [projA_U_quot_mk, deflationLayerFurtherQuot_mk]
  -- RHS: `layerQuotMap [c] = cokernel.π c`, `cokIsoRQ.hom (cokernel.π c) = mkQ c`, then
  -- the identity `mapQ` of `mkQ c` is again the layer class `[c]`.
  rw [unSnakeTargetLayerQuotMap_mk, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply]
  simp only [Submodule.mapQ_apply, LinearMap.id_apply]

/-- Abstract cancellation combinator for the target cofinality iso, analogous to
`legTargetZero` (`TateLESCompositeZero.lean`) but for an equality: given
`cIso ≫ pInv = 𝟙` and the peeled core `a ≫ b ≫ pi = rhs`, conclude
`(a ≫ b ≫ cIso) ≫ pInv ≫ pi = rhs`.  (Kept from `port-source`; the endpoint peel
`unSnakeδFactoredLimit_comp_unSnakeTargetProj` now rewrites with the definitions'
equation lemmas instead of matching them by defeq through this combinator.) -/
private theorem legTargetEq {C : Type*} [Category C]
    {P0 M0 L0 R0 S0 : C}
    (a : P0 ⟶ M0) (b : M0 ⟶ L0) (cIso : L0 ⟶ R0) (pInv : R0 ⟶ L0)
    (pi : L0 ⟶ S0) (rhs : P0 ⟶ S0)
    (hc : cIso ≫ pInv = 𝟙 L0)
    (hcore : a ≫ b ≫ pi = rhs) :
    (a ≫ b ≫ cIso) ≫ pInv ≫ pi = rhs := by
  have e : (a ≫ b ≫ cIso) ≫ pInv ≫ pi = a ≫ b ≫ (cIso ≫ pInv) ≫ pi := by
    simp only [Category.assoc]
  rw [e, hc, Category.id_comp, hcore]

omit [TotallyDisconnectedSpace G] in
/-- **Source-side degree-`0` `limMap`-projection.**  The factored limit-level
connecting map `unSnakeδFactoredLimit` post-composed with the honest per-layer
projection `unSnakeTargetProj … U` is the flexibility-limit source projection
`(univNormFamily A'').flexibilityLimitπ (-1) U` followed by the finite-layer factored
column boundary `unSnakeδFactored_U … U`.  This is the `n = -1` analogue of the
strict-branch `limMap`/cofinality peel and is the degree-`(-1)` reading of `α̂`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U δ̄_U` per-layer projection, endpoint)
theorem unSnakeδFactoredLimit_comp_unSnakeTargetProj
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ unSnakeTargetProj A' A A'' i j hij hexact hmono h U
      = (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U.obj U.property := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- Source cofinality iso against the full-poset source projection (`limit.pre_π`,
  -- since `Functor.Initial.limitIso.inv = limit.pre`).
  have hsrc : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
      ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))) U
      = (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj := by
    rw [FlexibleFamily.flexibilityLimitπ, Functor.Initial.limitIso_inv, limit.pre_π]
    rfl
  -- Unfold both limit-level maps through their equation lemmas, cancel the target
  -- cofinality iso `cofIso_tgt.hom ≫ cofIso_tgt.inv = 𝟙`, then peel `limMap_π` + `hsrc`.
  rw [unSnakeδFactoredLimit, unSnakeTargetProj]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [limMap_π, ← Category.assoc, hsrc, unSnakeδFactoredNatTrans]

/-- **The `π`-form of block `10-4`, endpoint `n = -1` (`tateδZero` core)**
(blueprint `cf:tate-les-lc`(i)).  The deflation-`U`-projection `tateProfiniteπ A' 0 U`
of the terminal snake connecting map `tateδZero` (read through
`profiniteLayerTateZeroIso A' U`) equals the flexibility-`U`-reading of the source in
degree `-1` (through `tateδZeroSnakeSourceIso` and the flexibility-limit source
projection), followed by the finite-layer factored column boundary
`unSnakeδFactored_U` and the residual-to-full further quotient `residualToLayerTate`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal segment δ⁻¹, target degree 0)
-- blueprint.tex cf:flexibility (source flexibility reading of α̂ in degree -1)
theorem tateδZero_comp_tateProfiniteπ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        ≫ tateProfiniteπ A' 0 (le_refl 0) U.obj
        ≫ (profiniteLayerTateZeroIso A' U.obj).hom
      = (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U.obj U.property
        ≫ residualToLayerTate A' A A'' i j hij hexact hmono hA' U.obj := by
  -- Unfold `tateδZero = tateδZeroSnake = sourceIso.hom ≫ δ̄-limit ≫ targetIso.hom`.
  rw [tateδZero, tateδZeroSnake]
  simp only [Category.assoc]
  -- Reconcile the target through the deg-0 A'-side bridge.
  rw [tateδZeroSnakeTargetIso_hom_comp_tateProfiniteπ_zero
    A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h U]
  -- Peel the source limit projection into the per-layer factored column boundary.
  rw [← Category.assoc (unSnakeδFactoredLimit _ _ _ _ _ _ _ _ _),
    unSnakeδFactoredLimit_comp_unSnakeTargetProj A' A A'' i j hij hexact hmono h U]
  simp only [Category.assoc]

/-- **The `π`-form of block `10-4`, endpoint `n = m = -1` (`tateδLES` form).**
Consumer-facing endpoint mirroring `tateδLES_comp_tateProfiniteπ` (strict branch) at
`n = -1`, where the target degree `n + 1 = 0` places the codomain outside the range
of `cf:flexibility`.  Obtained from the `tateδZero` core `tateδZero_comp_tateProfiniteπ`
via `tateδLES_neg_one` (which identifies `tateδLES … (-1)` with `tateδZero` up to the
degree bridge `(-1) + 1 = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (terminal segment δ⁻¹, target degree 0)
-- blueprint.tex cf:flexibility (source flexibility reading of α̂ in degree -1)
theorem tateδLES_comp_tateProfiniteπ_neg_one (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (le_refl _)
        ≫ eqToHom (by norm_num)
        ≫ tateProfiniteπ A' 0 (le_refl 0) U.obj
        ≫ (profiniteLayerTateZeroIso A' U.obj).hom
      = (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U.obj U.property
        ≫ residualToLayerTate A' A A'' i j hij hexact hmono hA' U.obj := by
  rw [tateδLES_neg_one]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [tateδZero_comp_tateProfiniteπ]

end ClassFieldTheory
