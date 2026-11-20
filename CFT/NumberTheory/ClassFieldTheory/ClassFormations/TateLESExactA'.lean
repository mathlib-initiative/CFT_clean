/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Limit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityConeLegProjection


/-!
# Part 9: profinite ↔ finite-layer-limit identification for the `A'` node (`n ≤ -2`)

Task `class-formations-6-2-4-2`.  This module builds the explicit `ShortComplex`
isomorphism identifying the profinite `A'`-node short complex `tateLESComplexA'`
of the level-compact Tate LES (`\label{cf:tate-les-lc}`(i)) with the cofiltered
finite-layer limit short complex whose exactness was established in
`class-formations-6-2-4-1` (`tateLESA'LimitExact`), and transports exactness back
to the profinite complex via `ShortComplex.exact_of_iso`, for `n ≤ -2`
(`hn : n ≤ -1`, `hn1 : n + 1 ≤ -1`).

## The identification iso `tateLESA'Iso`

The three term isomorphisms are `flexibility` composed with the cofinality
`Functor.Initial.limitIso` (from `unNormImageSurjProperty_ι_initial`):

* source  `tateProfinite A'' n ≅ limit_J (unTateMiddleF₃ A A'' j n hn)`
  — `flexibility hA'' (univNormFamily A'') … hn` then cofinality `limitIso.symm`;
* middle  `tateProfinite A' (n+1) ≅ limit_J (unTateMiddleF₁ … (n+1) hn1)`
  — `flexibility hA' (flexibleFamilyResidual …) … hn1` then cofinality;
* target  `tateProfinite A (n+1) ≅ limit_J (unTateMiddleF₂ … (n+1) hn1)`
  — `flexibility hA (univNormFamily A) … hn1` then cofinality.

The two square commutations identify the profinite maps with the limit maps:

* `tateδLES … n hn ~ limMap (unTateδLeg …)` — unfold via `tateδLES_of_lt` /
  `tateδLESNeg_eq` to `flexA''.hom ≫ limit.lift (unSurjColumnδCone) ≫ limitIso.hom
  ≫ flexA'.inv`; the cone legs `(unSurjColumnδCone …).π.app U` are precisely
  `flexibilityLimitπ ≫ unSurjColumnδFlex' = flexibilityLimitπ ≫ unTateδLeg.app U`,
  so `limit.lift`/`limMap` agree by `limit.hom_ext` + `limit.lift_π` / `limMap_π`
  + the cofinality relation `limit.pre_π`;
* `tateLESMapι A' A i (n+1) ~ limMap (unTateMiddleι … (n+1))` — the `i`-side
  coefficient natural transformation; the projection-naturality bridge
  `tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual`
  (`FlexibilityConeLegProjection.lean`) supplies the leg identity, exactly as
  `TateLESCompositeZero.lean` does for the composite-zero facts.

Then `tateLES_exact_at_A'_neg := ShortComplex.exact_of_iso iso.symm
tateLESA'LimitExact`, discharging the negative-range half of `tateLES_exact_at_A'`
(the `n = -1` terminal branch is handled separately by `class-formations-6-2-4-3`).

-- blueprint.tex cf:tate-les-lc (i) (profinite/limit identification at the `A'` node)
-- blueprint.tex cf:flexibility (the flexibility isos identifying profinite Tate with limits)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Abstract `δ`-side leg combinator.**  Reduces the `L₃.inv ≫ limMap δLeg`
vs boundary-cone `limit.lift` per-object identity to the cofinality projection
relation (`hb`), the `limMap`/`δLeg`-leg identity (`ha`) and the `limit.lift`
leg (`hc`).  Abstract objects discharge the family defeqs at `exact` elaboration. -/
theorem squareδ_aux {C : Type*} [Category C] {L3 Lim3 Lim1 R3 R1 : C}
    (lirinv : L3 ⟶ Lim3) (limδ : Lim3 ⟶ Lim1) (π₁ : Lim1 ⟶ R1)
    (π₃ : Lim3 ⟶ R3) (δleg : R3 ⟶ R1) (qA'' : L3 ⟶ R3) (lift : L3 ⟶ Lim1)
    (ha : limδ ≫ π₁ = π₃ ≫ δleg)
    (hb : lirinv ≫ π₃ = qA'')
    (hc : lift ≫ π₁ = qA'' ≫ δleg) :
    (lirinv ≫ limδ) ≫ π₁ = lift ≫ π₁ := by
  rw [Category.assoc, ha, ← Category.assoc, hb, hc]

/-- **Abstract `δ`-side square combinator.**  Cancels the flanking flexibility /
cofinality isos in the `δ`-square so that both sides collapse to `f3 ≫ lift`
(using the `L₃.inv ≫ limMap δLeg = lift` identity `hkey`). -/
theorem squareδcomm_aux {C : Type*} [Category C] {X Y Z V M P : C}
    (f3 : X ⟶ Y) (l3inv : Y ⟶ Z) (limδ : Z ⟶ V) (lift : Y ⟶ V)
    (l1h : V ⟶ M) (f1inv : M ⟶ P) (f1h : P ⟶ M) (l1inv : M ⟶ V)
    (hkey : l3inv ≫ limδ = lift)
    (hf1 : f1inv ≫ f1h = 𝟙 M)
    (hl1 : l1h ≫ l1inv = 𝟙 V) :
    (f3 ≫ l3inv) ≫ limδ = (f3 ≫ lift ≫ l1h ≫ f1inv) ≫ f1h ≫ l1inv := by
  simp only [Category.assoc, hkey]
  rw [← Category.assoc f1inv f1h l1inv, hf1, Category.id_comp, hl1, Category.comp_id]

/-- **Abstract `i`-side square combinator.**  Reduces the profinite/limit square
commutation at the `A'` node to the residual projection-naturality bridge (`hd`),
the two cofinality projection relations (`hb`, `hc`) and the `limMap`/coefficient
leg identity (`ha`).  Stated over abstract objects so that the `flexibility`
(`flexibleFamilyResidual`/`univNormFamily`) ↔ cofinality (`unResidualFamily`/
`unUnivNormFamily`) family defeqs are discharged once, at `exact` elaboration,
rather than inside a `rw` motive (which works only at `instances` transparency). -/
theorem squareι_aux {C : Type*} [Category C]
    {TA' Mres Lres L2 R1 RAU TA MA : C}
    (fa'h : TA' ⟶ Mres) (lirinv : Mres ⟶ Lres) (limι : Lres ⟶ L2) (π₂ : L2 ⟶ RAU)
    (π₁ : Lres ⟶ R1) (coeff : R1 ⟶ RAU) (qResU : Mres ⟶ R1)
    (tp : TA' ⟶ TA) (fah : TA ⟶ MA) (riinv : MA ⟶ L2) (qAU : MA ⟶ RAU)
    (ha : limι ≫ π₂ = π₁ ≫ coeff)
    (hb : lirinv ≫ π₁ = qResU)
    (hc : riinv ≫ π₂ = qAU)
    (hd : tp ≫ fah ≫ qAU = fa'h ≫ qResU ≫ coeff) :
    ((fa'h ≫ lirinv) ≫ limι) ≫ π₂ = (tp ≫ fah ≫ riinv) ≫ π₂ := by
  simp only [Category.assoc, ha, hc]
  rw [← Category.assoc lirinv π₁ coeff, hb]
  exact hd.symm

/-- **Profinite ↔ finite-layer-limit identification for the `A'` node**
(blueprint `\label{cf:tate-les-lc}`(i), `n ≤ -2`).  The profinite short complex
`tateLESComplexA'` (`Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)`) is isomorphic to the
cofiltered finite-layer limit short complex of `tateLESA'LimitExact`. -/
-- blueprint.tex cf:tate-les-lc (i) (profinite/limit identification at the `A'` node, n ≤ -2)
-- Long proof (≈80 lines, PORT_STANDARD rule 7).  Necessary? Yes in content: three
-- flexibility isos, three cofinality isos and two commuting squares.  The square algebra
-- is already extracted (`squareδ_aux`, `squareδcomm_aux`, `squareι_aux` above); the bulk of the
-- remaining length is the explicit argument lists of the `unTate*` diagrams.  Strategy: the
-- blueprint's identification of the profinite complex with the finite-layer limit complex;
-- not circular (`tateLESA'LimitExact` is proved independently in `TateLESExactA'Limit`).
noncomputable def tateLESA'Iso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    tateLESComplexA' i j hij hexact hmono hA' hA hA'' hi hj h n hn ≅
      ShortComplex.mk
        (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
        (limMap (unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1))
        (ContinuousCohomology.limMap_comp_eq_zero' _ _
          (unTateRes_comp_zero A' A A'' i j hij hexact hmono n hn hn1)) := by
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  -- The three flexibility isos.
  set flexA'' := flexibility hA'' (univNormFamily A'')
      (fun V => layerUniversalNorms_isClosed hA'' V) hn with hflexA''
  set flexAn := flexibility hA (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hA V) hn1 with hflexAn
  set flexA' := flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1 with hflexA'
  -- The three cofinality isos.
  set L₃ := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unUnivNormFamily A'').flexibilityDiagram n hn) with hL₃
  set L₁ := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) with hL₁
  set L₂ := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1) with hL₂
  -- Cofinality projection relations (`limit.pre_π`).
  have hpre₃ : ∀ U, L₃.inv ≫ limit.π (unTateMiddleF₃ A A'' j n hn) U
      = (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj := fun U =>
    limit.pre_π ((unUnivNormFamily A'').flexibilityDiagram n hn)
      (unNormImageSurjProperty A A'' j).ι U
  have hpre₁ : ∀ U, L₁.inv ≫ limit.π (unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1) U
      = (unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n + 1) hn1 U.obj := fun U =>
    limit.pre_π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
      (unNormImageSurjProperty A A'' j).ι U
  have hpre₂ : ∀ U, L₂.inv ≫ limit.π (unTateMiddleF₂ A A'' j (n + 1) hn1) U
      = (unUnivNormFamily A).flexibilityLimitπ (n + 1) hn1 U.obj := fun U =>
    limit.pre_π ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)
      (unNormImageSurjProperty A A'' j).ι U
  -- Left square: the δ leg.  Reduce to the identity of `L₃.inv ≫ limMap δLeg` with
  -- the boundary-cone `limit.lift`.
  have key₁ : L₃.inv ≫ limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1)
      = limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) := by
    apply limit.hom_ext
    intro U
    exact squareδ_aux L₃.inv
      (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
      (limit.π (unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1) U)
      (limit.π (unTateMiddleF₃ A A'' j n hn) U)
      (unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n)
      ((unUnivNormFamily A'').flexibilityLimitπ n hn U.obj)
      (limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))
      (by rw [limMap_π, unTateδLeg_app]; rfl) (hpre₃ U)
      (limit.lift_π (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) U)
  refine ShortComplex.isoMk
    (flexA'' ≪≫ L₃.symm : tateProfinite A'' n ≅ limit (unTateMiddleF₃ A A'' j n hn))
    (flexA' ≪≫ L₁.symm :
      tateProfinite A' (n + 1) ≅ limit (unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1))
    (flexAn ≪≫ L₂.symm :
      tateProfinite A (n + 1) ≅ limit (unTateMiddleF₂ A A'' j (n + 1) hn1)) ?_ ?_
  · -- `τ₀.hom ≫ limMap δLeg = tateδLES ≫ τ₁.hom`.
    change (flexA'' ≪≫ L₃.symm).hom
          ≫ limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1)
        = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
          ≫ (flexA' ≪≫ L₁.symm).hom
    rw [tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1,
      tateδLESNeg_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
    exact squareδcomm_aux flexA''.hom L₃.inv
      (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
      (limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))
      L₁.hom flexA'.inv flexA'.hom L₁.inv key₁ (Iso.inv_hom_id flexA') (Iso.hom_inv_id L₁)
  · -- `τ₁.hom ≫ limMap ι = tateLESMapι ≫ τ₂.hom`.
    change (flexA' ≪≫ L₁.symm).hom
          ≫ limMap (unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1)
        = tateLESMapι A' A i (n + 1) ≫ (flexAn ≪≫ L₂.symm).hom
    rw [tateLESMapι]
    apply limit.hom_ext
    intro U
    have hbridge := tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual
      A' A A'' i j hij hexact hmono hA' hA
      (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) (n + 1) hn1 U.obj
    rw [← hflexAn, ← hflexA'] at hbridge
    exact squareι_aux flexA'.hom L₁.inv
      (limMap (unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1))
      (limit.π (unTateMiddleF₂ A A'' j (n + 1) hn1) U)
      (limit.π (unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1) U)
      (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U.obj (n + 1))
      ((unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n + 1) hn1 U.obj)
      (tateProfiniteMap A' A i (n + 1)) flexAn.hom L₂.inv
      ((unUnivNormFamily A).flexibilityLimitπ (n + 1) hn1 U.obj)
      (by rw [limMap_π, unTateMiddleι_app]; rfl) (hpre₁ U) (hpre₂ U) hbridge

/-- **Level-compact Tate LES, exactness at `Θⁿ⁺¹(G,A')`, generic branch `n ≤ -2`**
(blueprint `\label{cf:tate-les-lc}`(i)).  For `n ≤ -2` (so both `n ≤ -1` and
`n + 1 ≤ -1`), the sequence `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` is exact.

This is the flexibility-limit branch: the profinite complex `tateLESComplexA'` is
identified (`tateLESA'Iso`) with the cofiltered finite-layer limit complex whose
exactness is `tateLESA'LimitExact` (`class-formations-6-2-4-1`), and exactness
transports back via `ShortComplex.exact_of_iso`. -/
-- blueprint.tex cf:tate-les-lc (Prop.): exactness at Θⁿ⁺¹(A'), negative range n ≤ -2
theorem tateLES_exact_at_A'_neg (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (tateLESComplexA' i j hij hexact hmono hA' hA hA'' hi hj h n hn).Exact :=
  ShortComplex.exact_of_iso
    (tateLESA'Iso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1).symm
    (tateLESA'LimitExact A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1)

end ClassFieldTheory
