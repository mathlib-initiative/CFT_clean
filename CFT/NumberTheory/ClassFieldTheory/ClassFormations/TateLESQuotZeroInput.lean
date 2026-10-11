/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the degree-`0` `layerTateZero`-model middle-node input over `J`

Task `class-formations-6-2-2-2-2-1` (degree-`0` per-layer input child of the
level-compact Tate LES middle exactness `class-formations-6-2-2-2-2`).

This module builds the degree-`0` **`layerTateZero`-model** `J`-indexed middle
short-complex system feeding the cofiltered-limit exactness engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact`, over the cofinal
index category `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
(`UNSurjectivityColumnBoundaryCone.lean`).

Unlike the `\UN`-flexibility model of `TateLESLimitExactInputZero.lean` (whose
limit is the FALSE `flexibilityLimitZero`, see the parent ROUTE WARNING), the
`layerTateZero A U = A^G / N_{G/U}A^U` model has numerator the FULL `A^G`,
transitions the identity-numerator quotient map `tateZeroTransition`, and limit
`tateZeroLimitSub A = tateProfinite A 0` (via `tateZeroLimitConeIsLimit`,
`TateProfiniteZeroIsoQuot.lean`).

## What this delivers

* `layerTateZeroDiagram A : OpenNormalSubgroup G ⥤ ModuleCat.{u} k` — the
  degree-`0` inverse system `U ↦ A^G / N_{G/U}A^U` with transitions
  `tateZeroTransition` (the same transition already used by `tateZeroLimitCone`).
* `layerTateZeroCoeffNatTrans A' A f : layerTateZeroDiagram A' ⟶ layerTateZeroDiagram A`
  — the coefficient natural transformation induced by `f` on the whole-group
  invariants (`layerTateZeroCoeffMap`).
* `layerTateZeroCoeffNatTrans_comp_zero` — `α ≫ β = 0` from `i ≫ j = 0`.
* `tateLESQuotZeroF₁/F₂/F₃`, `tateLESQuotZeroα/β` — the `J`-restricted diagrams
  and natural transformations (whiskered with `(unNormImageSurjProperty …).ι`).
* `tateLESQuotZero_limMap_comp_zero` — the `limMap`-level composite-zero.

NOTE (`class-formations-6-2-2-2-2-1-1-1`).  The per-layer middle exactness in the
`layerTateZero` model is **false** (machine-checked counterexample over `𝔽₂`,
`C₂×C₂`), so the former `tateLESQuotZeroLayerExact` has been REMOVED.  The
`layerTateZero` `J`-system nonetheless has the correct LIMIT `A^G/N_G A`; the
degree-`0` J-limit middle exactness `tateLESQuotZeroLimitExact`
(`TateLESStatement.lean`) is proven via the blueprint snake-lemma-on-`\UN`-residual
route in the engine child `class-formations-6-2-2-2-2-2-1`, not per-layer here.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 layerTateZero middle-node input over J)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Functoriality of the degree-`0` Tate transition `tateZeroTransition` -/

section Diagram

variable (A : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- `tateZeroTransition (le_refl U)` is the identity (identity-numerator quotient
map with `U ≤ U`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 deflation, identity)
theorem tateZeroTransition_self (U : OpenNormalSubgroup G) :
    tateZeroTransition (A := A) (le_refl U) = LinearMap.id := by
  refine Submodule.linearMap_qext _ ?_
  rw [tateZeroTransition, Submodule.mapQ_mkQ, LinearMap.comp_id, LinearMap.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- Composition law for `tateZeroTransition`: `V ≤ U ≤ W` composes to `V ≤ W`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 deflation, composition)
theorem tateZeroTransition_comp {V U W : OpenNormalSubgroup G} (h₁ : V ≤ U) (h₂ : U ≤ W) :
    (tateZeroTransition (A := A) h₂).comp (tateZeroTransition (A := A) h₁)
      = tateZeroTransition (A := A) (h₁.trans h₂) := by
  rw [tateZeroTransition, tateZeroTransition, tateZeroTransition, ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp]

/-- **The degree-`0` `layerTateZero` inverse system** `U ↦ A^G / N_{G/U}A^U`, with
transition maps the identity-numerator quotient maps `tateZeroTransition`.  Its
limit is `tateZeroLimitSub A = tateProfinite A 0` (unlike the `\UN`-flexibility
model). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 layerTateZero inverse system)
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are
-- known terms (`ModuleCat.of`, `ModuleCat.ofHom` of a named map) and whose laws are Prop fields.
@[implicit_reducible]
noncomputable def layerTateZeroDiagram : OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (layerTateZero A U)
  map {_V _U} f := ModuleCat.ofHom (tateZeroTransition (A := A) (leOfHom f))
  map_id U := by
    rw [tateZeroTransition_self]
    rfl
  map_comp {_V _U _W} f g := by
    rw [← ModuleCat.ofHom_comp, tateZeroTransition_comp]

end Diagram

/-! ## The coefficient natural transformation -/

section Coeff

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')

omit [TotallyDisconnectedSpace G] in
/-- Naturality square of `layerTateZeroCoeffMap` against `tateZeroTransition`: the
identity-numerator transitions commute with `coeffInvariantsMapG f` (both numerator
composites equal `coeffInvariantsMapG f`). -/
-- blueprint.tex cf:universal-norms-lc (coefficient naturality of the degree-0 layer maps)
theorem layerTateZeroCoeffMap_naturality {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (layerTateZeroCoeffMap A' A i U).comp (tateZeroTransition (A := A') h)
      = (tateZeroTransition (A := A) h).comp (layerTateZeroCoeffMap A' A i V) := by
  rw [layerTateZeroCoeffMap, layerTateZeroCoeffMap, tateZeroTransition, tateZeroTransition,
    ← Submodule.mapQ_comp, ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp, LinearMap.comp_id]

/-- **The degree-`0` coefficient natural transformation** `layerTateZeroDiagram A' ⟶
layerTateZeroDiagram A` induced by `f` on the whole-group invariants
(`layerTateZeroCoeffMap`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 layerTateZero coefficient nat-trans)
-- `@[implicit_reducible]`: a transparent wrapper — a `NatTrans` literal whose components are the
-- known maps `ModuleCat.ofHom (layerTateZeroCoeffMap …)`.
@[implicit_reducible]
noncomputable def layerTateZeroCoeffNatTrans :
    layerTateZeroDiagram A' ⟶ layerTateZeroDiagram A where
  app U := ModuleCat.ofHom (layerTateZeroCoeffMap A' A i U)
  naturality {V U} f := by
    simp only [layerTateZeroDiagram, ← ModuleCat.ofHom_comp]
    rw [layerTateZeroCoeffMap_naturality]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- The composite `coeffInvariantsMapG j ∘ coeffInvariantsMapG i` is
`coeffInvariantsMapG (i ≫ j)` (functoriality of the invariants functor). -/
theorem coeffInvariantsMapG_comp_apply (x : invariants A'.ρ) :
    coeffInvariantsMapG A A'' j (coeffInvariantsMapG A' A i x)
      = coeffInvariantsMapG A' A'' (i ≫ j) x := by
  apply Subtype.ext
  rw [coeffInvariantsMapG_coe, coeffInvariantsMapG_coe, coeffInvariantsMapG_coe,
    Rep.hom_comp]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Composite-zero of the degree-`0` coefficient natural transformations.**  From
`i ≫ j = 0` and functoriality of `coeffInvariantsMapG`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 α ≫ β = 0)
theorem layerTateZeroCoeffMap_comp_zero (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    (layerTateZeroCoeffMap A A'' j U).comp (layerTateZeroCoeffMap A' A i U) = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, layerTateZeroCoeffMap,
    Submodule.mapQ_apply, LinearMap.zero_comp, LinearMap.zero_apply]
  rw [coeffInvariantsMapG_comp_apply, hij]
  have hz : coeffInvariantsMapG A' A'' (0 : A' ⟶ A'') x = 0 := by
    apply Subtype.ext
    rw [coeffInvariantsMapG_coe]
    simp
  rw [hz]
  rfl

omit [TotallyDisconnectedSpace G] in
theorem layerTateZeroCoeffNatTrans_comp_zero (hij : i ≫ j = 0) :
    layerTateZeroCoeffNatTrans A' A i ≫ layerTateZeroCoeffNatTrans A A'' j = 0 := by
  refine NatTrans.ext (funext fun U => ?_)
  rw [NatTrans.comp_app, Limits.zero_app]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun q => ?_
  have hc := congrArg (fun m : layerTateZero A' U →ₗ[k] layerTateZero A'' U => m q)
    (layerTateZeroCoeffMap_comp_zero A' A A'' i j hij U)
  exact hc

end Coeff

/-! ## The `J`-indexed restricted system and per-layer exactness -/

section JSystem

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')

/-- The cofinal index category `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
where the faithful `\UN`-map `N_U(j)` is surjective. -/
-- blueprint.tex cf:tate-les-lc-surj (cofinal UNNormImageSurjAt index)
abbrev tateLESQuotZeroJ (A A'' : Rep k G) (j : A ⟶ A'') : Type u :=
  (unNormImageSurjProperty A A'' j).FullSubcategory

/-- `F₁ = layerTateZero A'` restricted to `J`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite `ι ⋙
-- layerTateZeroDiagram A'`.
@[implicit_reducible]
noncomputable def tateLESQuotZeroF₁ (A' A A'' : Rep k G) (j : A ⟶ A'') :
    tateLESQuotZeroJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram A'

/-- `F₂ = layerTateZero A` restricted to `J`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite `ι ⋙
-- layerTateZeroDiagram A`.
@[implicit_reducible]
noncomputable def tateLESQuotZeroF₂ (A A'' : Rep k G) (j : A ⟶ A'') :
    tateLESQuotZeroJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram A

/-- `F₃ = layerTateZero A''` restricted to `J`. -/
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite `ι ⋙
-- layerTateZeroDiagram A''`.
@[implicit_reducible]
noncomputable def tateLESQuotZeroF₃ (A A'' : Rep k G) (j : A ⟶ A'') :
    tateLESQuotZeroJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram A''

/-- `α : F₁ ⟶ F₂`, the `J`-restricted degree-`0` coefficient nat-trans for `i`. -/
-- `@[implicit_reducible]`: a transparent wrapper — `Functor.whiskerLeft ι` of a known nat-trans.
@[implicit_reducible]
noncomputable def tateLESQuotZeroα (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'') :
    tateLESQuotZeroF₁ A' A A'' j ⟶ tateLESQuotZeroF₂ A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (layerTateZeroCoeffNatTrans A' A i)

/-- `β : F₂ ⟶ F₃`, the `J`-restricted degree-`0` coefficient nat-trans for `j`. -/
-- `@[implicit_reducible]`: a transparent wrapper — `Functor.whiskerLeft ι` of a known nat-trans.
@[implicit_reducible]
noncomputable def tateLESQuotZeroβ (A A'' : Rep k G) (j : A ⟶ A'') :
    tateLESQuotZeroF₂ A A'' j ⟶ tateLESQuotZeroF₃ A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (layerTateZeroCoeffNatTrans A A'' j)

omit [TotallyDisconnectedSpace G] in
/-- **Composite-zero over `J`**: `α ≫ β = 0`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 α ≫ β = 0 over J)
theorem tateLESQuotZero_comp_zero (hij : i ≫ j = 0) :
    tateLESQuotZeroα A' A A'' i j ≫ tateLESQuotZeroβ A A'' j = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app]
  exact NatTrans.congr_app (layerTateZeroCoeffNatTrans_comp_zero A' A A'' i j hij) V.obj

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateLESQuotZeroα_app (V : tateLESQuotZeroJ A A'' j) :
    (tateLESQuotZeroα A' A A'' i j).app V
      = ModuleCat.ofHom (layerTateZeroCoeffMap A' A i V.obj) := rfl

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateLESQuotZeroβ_app (V : tateLESQuotZeroJ A A'' j) :
    (tateLESQuotZeroβ A A'' j).app V
      = ModuleCat.ofHom (layerTateZeroCoeffMap A A'' j V.obj) := rfl

-- REMOVED (`class-formations-6-2-2-2-2-1-1-1`): the per-layer middle exactness
-- `tateLESQuotZeroLayerExact` in the `layerTateZero` model is FALSE.  A
-- machine-checked counterexample (over `k = 𝔽₂`, `G = C₂×C₂`, `U = ⟨a⟩`;
-- see `class-formations-6-2-2-2-2-1-1` notes) satisfies every hypothesis
-- (`i` injective, `im i = ker j`, `i ≫ j = 0`, `UNNormImageSurjAt A A'' j U`)
-- yet has `ker β̄ ⊋ im ᾱ` in the `layerTateZero` short complex.  Root cause:
-- taking `U`-invariants of `0 → A' → A → A'' → 0` is only LEFT exact, so the
-- single-layer denominator `N_{G/U}A^U` gives the wrong per-layer exactness.
-- The `layerTateZero` J-system still has the CORRECT LIMIT (`A^G/N_G A`); the
-- level-compact Tate LES `cf:tate-les-lc`(i) proves degree-`0` middle exactness
-- via the blueprint SNAKE LEMMA on the `\UN`-residual rows
-- `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` (per-layer exact there), passing to
-- the cofiltered limit — the route now carried by the re-scoped engine child
-- `class-formations-6-2-2-2-2-2-1` for `tateLESQuotZeroLimitExact`.

omit [TotallyDisconnectedSpace G] in
/-- **The `limMap`-level composite-zero** of the `J`-restricted degree-`0`
coefficient natural transformations, ready to feed the cofiltered-limit engine. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 limMap composite-zero)
theorem tateLESQuotZero_limMap_comp_zero (hij : i ≫ j = 0) :
    limMap (tateLESQuotZeroα A' A A'' i j) ≫ limMap (tateLESQuotZeroβ A A'' j) = 0 :=
  limMap_comp_eq_zero' _ _ (tateLESQuotZero_comp_zero A' A A'' i j hij)

end JSystem

end ClassFieldTheory
