/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESUNNormQuotZeroLimit
import CFT.ClassFormations.TateLESUNNormQuotZeroTermIso
import CFT.ClassFormations.TateLESBoundaryZeroSnake
import CFT.ClassFormations.UNSnakeTermMapContinuity
import CFT.ClassFormations.NormImageTrivialTermCompact
import CFT.ClassFormations.TateLESExactA'Limit

/-!
# Part 9: middle exactness of the degree-`0` UN-norm-quotient `J`-limit complex

Task `class-formations-6-2-2-2-2-2-1-3-2`.  This module discharges the middle
exactness of the degree-`0` **UN-norm-quotient** `J`-limit short complex
`unNormQuotZeroLimitComplex` (`TateLESUNNormQuotZeroLimit.lean`) by a single
application of the compact cofiltered-limit exactness engine
`CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`), structurally identical to
`unTateMiddleZeroLimitExactCompact` (`TateLESAMiddleZeroLimitCompact.lean`).

## The layer model

Unlike the `\UN`-residual and single-layer refuted models, the UN-norm-quotient
per-layer objects are quotients of the **compact whole-group invariants** by the
**closed norm-image submodules**:

* middle `F₂.obj V = A^G / N_{G/V}\UN_V(A)
    = invariants A.ρ ⧸ unNormDenom A V` (`unNormDenom = range (unLayerNorm A V)`);
* left/residual `F₁.obj V = A'^G / N_{G/V}A'(V)
    = invariants A'.ρ ⧸ unResidualDenom …V` (`= range (unResidualNorm …V)`).

Each layer therefore carries the **quotient (coinduced) topology**
`QuotientModule.Quotient.topologicalSpace` of the compact Hausdorff invariants
`invariantsTopology` (`InvariantsCompact.lean`).  The layer is:

* **compact** — continuous surjective image of the compact `A^G`/`A'^G`
  (`Submodule.mkQ` surjective + continuous);
* **Hausdorff** — quotient of a topological additive group by a *closed*
  submodule (`Submodule.t3_quotient_of_isClosed`); the denominators are closed by
  `unResidualNorm_range_isClosed` (residual, `TateLESBoundaryZeroSnake.lean`) and
  `unNormDenom_isClosed` below (middle: `range (unLayerNorm A V)` is the continuous
  image of the compact `\UN_V(A)`, `unLayerNorm_continuous`).

## Engine inputs

* per-layer middle exactness — `unNormQuotShortComplex_exact`
  (`TateLESUNNormQuotZeroInput.lean`, from `-3-1-2`);
* composite-zero — `unNormQuotα_comp_β_zero`;
* cofilteredness of `J` — `unNormImageSurjProperty_isCofiltered` (needs `UNSurjHyp`);
* transition continuity of `F₁` — `unNormQuotResidualTransition_continuous` (the
  identity-numerator quotient map, via the coinduced universal property);
* continuity of `α.app V` — `unNormQuotαApp_continuous` (the map `unResidualCoeffMap`
  induced by the continuous whole-group invariants map `coeffInvariantsMapG i`,
  `invariantsCoeffMap_continuous`).

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient snake J-limit middle exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Closedness of the middle UN-norm denominator

`unNormDenom_isClosed` is reused from `TateLESUNNormQuotZeroTermIso.lean` (landed
on `main`); it is no longer defined locally to avoid a duplicate declaration. -/

/-! ## The per-layer quotient topologies -/

section Model

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

/-- **The residual (left) layer topology** on `A'^G / N_{G/V}A'(V)`: the quotient
topology of the compact Hausdorff invariants `A'^G` (`invariantsTopology hA'`). -/
-- blueprint.tex cf:tate-les-lc(i) (quotient topology on `A'^G/N_{G/V}A'(V)`)
@[reducible] noncomputable def unNormQuotResidualLayerTopology (hA' : IsLevelCompact A')
    (V : OpenNormalSubgroup G) :
    TopologicalSpace (unResidualTateZero A' A A'' i j hij hexact hmono V) :=
  letI := invariantsTopology hA'
  QuotientModule.Quotient.topologicalSpace
    (unResidualDenom A' A A'' i j hij hexact hmono V)

/-- **The middle layer topology** on `A^G / N_{G/V}\UN_V(A)`: the quotient
topology of the compact Hausdorff invariants `A^G` (`invariantsTopology hA`). -/
-- blueprint.tex cf:tate-les-lc(i) (quotient topology on `A^G/N_{G/V}\UN_V(A)`)
@[reducible] noncomputable def unNormQuotMiddleLayerTopology (hA : IsLevelCompact A)
    (V : OpenNormalSubgroup G) :
    TopologicalSpace (unNormTateZero A V) :=
  letI := invariantsTopology hA
  QuotientModule.Quotient.topologicalSpace (unNormDenom A V)

omit [TotallyDisconnectedSpace G] in
/-- **The residual layer is compact**: continuous surjective image of `A'^G`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer compact)
theorem unNormQuotResidualLayerTopology_compactSpace (hA' : IsLevelCompact A')
    (V : OpenNormalSubgroup G) :
    @CompactSpace _ (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V) := by
  let tA' := invariantsTopology hA'
  have : @CompactSpace _ tA' := invariants_compactSpace hA'
  exact Function.Surjective.compactSpace (Submodule.continuous_mkQ _) (Submodule.mkQ_surjective _)

omit [TotallyDisconnectedSpace G] in
/-- **The residual layer is Hausdorff**: quotient of the topological additive group
`A'^G` by the closed submodule `range (unResidualNorm …V)`
(`unResidualNorm_range_isClosed`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer Hausdorff)
theorem unNormQuotResidualLayerTopology_t2Space (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (V : OpenNormalSubgroup G) :
    @T2Space _ (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V) := by
  let tA' := invariantsTopology hA'
  have := invariants_topologicalAddGroup hA'
  have hcl : IsClosed
      ((unResidualDenom A' A A'' i j hij hexact hmono V :
        Submodule k (invariants A'.ρ)) : Set (invariants A'.ρ)) :=
    unResidualNorm_range_isClosed A' A A'' i j hij hexact hmono hA' hA hA'' hi hj V
  have hT3 : @T3Space _
      (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V) :=
    Submodule.t3_quotient_of_isClosed
      (unResidualDenom A' A A'' i j hij hexact hmono V)
  exact inferInstance

omit [TotallyDisconnectedSpace G] in
/-- **The middle layer is Hausdorff**: quotient of the topological additive group
`A^G` by the closed submodule `range (unLayerNorm A V)` (`unNormDenom_isClosed`). -/
-- blueprint.tex cf:tate-les-lc(i) (middle layer Hausdorff)
theorem unNormQuotMiddleLayerTopology_t2Space (hA : IsLevelCompact A)
    (V : OpenNormalSubgroup G) :
    @T2Space _ (unNormQuotMiddleLayerTopology A hA V) := by
  let tA := invariantsTopology hA
  have := invariants_topologicalAddGroup hA
  have hcl : IsClosed ((unNormDenom A V : Submodule k (invariants A.ρ)) : Set (invariants A.ρ)) :=
    unNormDenom_isClosed A hA V
  have hT3 : @T3Space _ (unNormQuotMiddleLayerTopology A hA V) :=
    Submodule.t3_quotient_of_isClosed (unNormDenom A V)
  exact inferInstance

omit [TotallyDisconnectedSpace G] in
/-- **Transition continuity of `F₁`**: the identity-numerator residual transition
`A'^G/N_{G/V}A'(V) → A'^G/N_{G/W}A'(W)` (for `V ≤ W`) is continuous for the layer
topologies.  Via the coinduced universal property (`isQuotientMap_mkQ`) it reduces
to `unResidualTateTransition h ∘ mkQ_V = mkQ_W`, which is continuous. -/
-- blueprint.tex cf:tate-les-lc(i) (residual transition continuous)
theorem unNormQuotResidualTransition_continuous (hA' : IsLevelCompact A')
    {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    @Continuous _ _
      (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V)
      (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' W)
      ⇑(ModuleCat.ofHom (unResidualTateTransition A' A A'' i j hij hexact hmono h)) := by
  let tA' := invariantsTopology hA'
  refine (Submodule.isQuotientMap_mkQ
    (unResidualDenom A' A A'' i j hij hexact hmono V)).continuous_iff.mpr ?_
  have hcomp : ⇑(ModuleCat.ofHom (unResidualTateTransition A' A A'' i j hij hexact hmono h))
        ∘ ⇑(unResidualDenom A' A A'' i j hij hexact hmono V).mkQ
      = ⇑(unResidualDenom A' A A'' i j hij hexact hmono W).mkQ := by
    funext x
    change (unResidualTateTransition A' A A'' i j hij hexact hmono h)
        ((unResidualDenom A' A A'' i j hij hexact hmono V).mkQ x)
      = (unResidualDenom A' A A'' i j hij hexact hmono W).mkQ x
    rw [unResidualTateTransition, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
      Submodule.mkQ_apply]
  rw [hcomp]
  exact Submodule.continuous_mkQ _

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of `α.app V`**: the residual coefficient map
`A'^G/N_{G/V}A'(V) → A^G/N_{G/V}\UN_V(A)` induced by `coeffInvariantsMapG i`.  Via
`isQuotientMap_mkQ` it reduces to `unResidualCoeffMap V ∘ mkQ_{A',V} = mkQ_{A,V} ∘
coeffInvariantsMapG i`, continuous because `coeffInvariantsMapG i` is continuous
(`invariantsCoeffMap_continuous`, the "continuous maps" datum `hi`). -/
-- blueprint.tex cf:tate-les-lc(i) (α layer continuity at degree 0)
theorem unNormQuotαApp_continuous (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) (V : OpenNormalSubgroup G) :
    @Continuous _ _
      (unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V)
      (unNormQuotMiddleLayerTopology A hA V)
      ⇑(ModuleCat.ofHom (unResidualCoeffMap A' A A'' i j hij hexact hmono V)) := by
  let tA' := invariantsTopology hA'
  let tA := invariantsTopology hA
  have hcoeffMap : @Continuous _ _ tA' tA ⇑(coeffInvariantsMapG A' A i) := by
    refine (invariantsCoeffMap_continuous hA' hA i hi).congr (fun x => ?_)
    apply Subtype.ext
    rw [invariantsCoeffMap_coe, coeffInvariantsMapG_coe]
  refine (Submodule.isQuotientMap_mkQ
    (unResidualDenom A' A A'' i j hij hexact hmono V)).continuous_iff.mpr ?_
  have hcomp : ⇑(ModuleCat.ofHom (unResidualCoeffMap A' A A'' i j hij hexact hmono V))
        ∘ ⇑(unResidualDenom A' A A'' i j hij hexact hmono V).mkQ
      = ⇑(unNormDenom A V).mkQ ∘ ⇑(coeffInvariantsMapG A' A i) := by
    funext x
    change (unResidualCoeffMap A' A A'' i j hij hexact hmono V)
        ((unResidualDenom A' A A'' i j hij hexact hmono V).mkQ x)
      = (unNormDenom A V).mkQ (coeffInvariantsMapG A' A i x)
    rw [unResidualCoeffMap, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]
  rw [hcomp]
  exact (Submodule.continuous_mkQ _).comp hcoeffMap

end Model

/-! ## Middle exactness of the `J`-limit complex -/

omit [TotallyDisconnectedSpace G] in
/-- **Middle exactness of the degree-`0` UN-norm-quotient `J`-limit short complex**
(`cf:tate-les-lc`(i), terminal `Θ⁰` segment).  Single application of the compact
cofiltered-limit exactness engine
`CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact` to the degree-`0`
UN-norm-quotient middle input, structurally identical to
`unTateMiddleZeroLimitExactCompact`.  Per-object middle exactness
`unNormQuotShortComplex_exact` is available because the SES
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0` is genuinely short exact. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient snake J-limit middle exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
theorem unNormQuotZeroLimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    (unNormQuotZeroLimitComplex A' A A'' i j hij hexact hmono).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    unNormImageSurjProperty_isCofiltered A A'' j h
  exact CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact
    (unNormQuotα A' A A'' i j hij hexact hmono)
    (unNormQuotβ A A'' j)
    (fun V => unNormQuotResidualLayerTopology A' A A'' i j hij hexact hmono hA' V.obj)
    (fun V => unNormQuotMiddleLayerTopology A hA V.obj)
    (fun V => unNormQuotResidualLayerTopology_compactSpace A' A A'' i j hij hexact hmono hA' V.obj)
    (fun V => unNormQuotResidualLayerTopology_t2Space A' A A'' i j hij hexact hmono
      hA' hA hA'' hi hj V.obj)
    (fun V => unNormQuotMiddleLayerTopology_t2Space A hA V.obj)
    (fun {V W} f => unNormQuotResidualTransition_continuous A' A A'' i j hij hexact hmono hA'
      (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)))
    (fun V => unNormQuotαApp_continuous A' A A'' i j hij hexact hmono hA' hA hi V.obj)
    (unNormQuotα_comp_β_zero A' A A'' i j hij hexact hmono)
    (unNormQuotShortComplex_exact A' A A'' i j hij hexact hmono)

end CFT.ClassFormations
