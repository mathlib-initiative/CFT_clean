/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroThetaStdPresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCore

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroStdChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroRestrictedHomConnectData

public import CFT.RepresentationTheory.Homological.TateCohomology.ExtResolutionComparison


/-!
# Foundations: the std-side reshape identity for the `HS` residual obligation

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:shapiro`
(Prop. 1.13).

This module discharges the **reshape identity** that lands the std side of the
`have HS` obligation in `CFT/Foundations/ShapiroStdBarMatch.lean` (parent task
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1-5`) onto the common projective-resolution
pair `P = barResolution k ↥H`, `Q = shRes H`.

The main declaration `homologyMap_stdSide_reshape_eq` proves, on ℕ-homology,

```
homologyMap (restrictedStdLinearYonedaIsoNaturalityEndpoint B).inv n
  ≫ homologyMap (barCmpLiftStd H B) n
  ≫ homologyMap (linYonedaObjMapIso (barComplex.isoStandardComplex k ↥H) B).hom n
= homologyMap Hvrestr n
  ≫ homologyMap (linYonedaPrecomp (barResolution k ↥H) (shRes H)
      (stdChangeOfGroupChainMap H) B) n
```

where `Hvrestr = ((resFunctor.op ⋙ linearYoneda B).mapHomologicalComplex
(down ℕ).symm).map barStdComparisonOpMap`.

## Route

The identity already holds at the **chain level** as an equality of
precomposition chain maps `restrictedStandardComplex.lyo ⟶ (barResolution k ↥H).lyo`
(`stdSide_reshape_chain_eq`): reading contravariantly, both composites are
precomposition by the same underlying `Rep k ↥H` chain map `bar(↥H) → Res(std G)`.
The LHS underlying map is `(isoStandardComplex k ↥H).hom ≫ barCmp H` (via
`barCmpLift = barCmp` on the non-negative part); the RHS underlying map is
`stdChangeOfGroupChainMap H ≫ Res((isoStandardComplex k G).hom)`, and by the
definition of `stdChangeOfGroupChainMap` its trailing `Res((isoStandardComplex k
G).inv) ≫ Res((isoStandardComplex k G).hom)` cancels to the identity, leaving the
same `(isoStandardComplex k ↥H).hom ≫ barCmp H`.  Applying `homologyMap`
(functoriality) descends the chain equality to ℕ-homology; the composed-`homologyMap`
bookkeeping is threaded in term mode to avoid the cross-shape
`homologyMap_comp` elaboration wall on the RHS op boundary.
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype _]->[Finite _];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

omit [Finite G] [DecidableEq G] in
/-- Degreewise `.hom`-component of `linYonedaObjMapIso e B`: precomposition by
`e.hom.f n`.  Companion to `linYonedaObjMapIso_symm_hom_f`. -/
lemma linYonedaObjMapIso_hom_f {X Y : ChainComplex (Rep k G) ℕ}
    (e : X ≅ Y) (B : Rep k G) (n : ℕ) :
    ((linYonedaObjMapIso e B).hom.f n)
      = ModuleCat.ofHom (Linear.leftComp k B (e.hom.f n)) := rfl

omit [Finite G] [DecidableEq G] in
/-- Elementwise form of `linYonedaObjMapIso_hom_f`: precomposition by `e.hom.f n`. -/
lemma linYonedaObjMapIso_hom_f_hom_apply {X Y : ChainComplex (Rep k G) ℕ}
    (e : X ≅ Y) (B : Rep k G) (n : ℕ) (x : Y.X n ⟶ B) :
    ((linYonedaObjMapIso e B).hom.f n).hom x = e.hom.f n ≫ x := rfl

variable (H : Subgroup G) [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H)

omit [Finite G] [DecidableEq G] [Finite ↥H] [DecidableEq ↥H] in
attribute [local implicit_reducible]
  CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution in
/-- **Chain-level cancellation of the two G-level comparison isos.**  Postcomposing
`stdChangeOfGroupChainMap H` (whose last leg is `Res((isoStandardComplex k G).inv)`)
with `Res((isoStandardComplex k G).hom)` cancels that leg, leaving the ↥H-side
comparison `(isoStandardComplex k ↥H).hom` followed by `barCmp H`. Pure
category-level reasoning in `Rep k ↥H` (no reshape/op boundary). -/
lemma stdChange_comp_res_isoStd_hom :
    stdChangeOfGroupChainMap H
        ≫ ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map
            (Rep.barComplex.isoStandardComplex k G).hom
      = (Rep.barComplex.isoStandardComplex k ↥H).hom ≫ barCmp H := by
  rw [stdChangeOfGroupChainMap, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  -- goal: `A ≫ barCmp H ≫ 𝟙 = A ≫ barCmp H`; finish in term mode to dodge the
  -- `barComplex`/`barResolution.complex` projection mismatch under `instances`.
  exact congrArg (fun z => (Rep.barComplex.isoStandardComplex k ↥H).hom ≫ z)
    (Category.comp_id (barCmp H))

set_option backward.isDefEq.respectTransparency false in
/-- **The std-side reshape identity, at the chain level.**  Both composites are
precomposition by `(isoStandardComplex k ↥H).hom ≫ barCmp H`.  The flag marks the
statement-level seam between the `(up ℕ)` and `(down ℕ).symm` spellings of the endpoints
and between `barComplex` and `(barResolution _ _).complex` (Mathlib definitions only). -/
lemma stdSide_reshape_chain_eq :
    (restrictedStdLinearYonedaIsoNaturalityEndpoint (H := H) B).inv
      ≫ barCmpLiftStd H B
      ≫ (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom
    = (((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).map barStdComparisonOpMap
        ≫ linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
            (stdChangeOfGroupChainMap H) B := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  have hn := congrArg (fun φ => HomologicalComplex.Hom.f φ n)
    (stdChange_comp_res_isoStd_hom (k := k) H)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f] at hn
  -- Both sides are precomposition by the same underlying `Rep k ↥H` chain map
  -- `bar(↥H) → Res(std G)`: read each factor's action off its component API lemma, then
  -- cancel the two G-level comparison isos with `hn`.
  refine ModuleCat.hom_ext (LinearMap.ext (fun g => ?_))
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,
    restrictedStdLinearYonedaIsoNaturalityEndpoint_inv_f_hom_apply, barCmpLiftStd_f_hom_apply,
    linYonedaObjMapIso_hom_f_hom_apply,
    resLinearYoneda_map_barStdComparisonOpMap_f_hom_apply]
  exact ((reassoc_of% hn) g).symm.trans (linYonedaPrecomp_f_hom_apply _ _ _ _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- **The std-side reshape identity, on ℕ-homology** (task
`foundations-10-2-5-1-1-2-1-3-1-5-2`).  Descends `stdSide_reshape_chain_eq` to
ℕ-homology by `homologyMap` functoriality: the std-side transport
`endR.inv ≫ barCmpLiftStd ≫ cmpH` (which lands on `restrictedStandardComplex.lyo`
via the degreewise-`rfl` reshape `restrictedStdLinearYonedaIsoNaturalityEndpoint`)
factors, on homology, through the G-level bar↔std reshape `Hvrestr` followed by
`linYonedaPrecomp` of the std-side change-of-group chain map
`stdChangeOfGroupChainMap H`.  This lands the std side of the `have HS` obligation
in `ShapiroStdBarMatch.lean` onto the common projective-resolution pair
`P = barResolution k ↥H`, `Q = shRes H`, reducing the parent's residual glue to a
covers-engine swap.

The composed-`homologyMap` bookkeeping is threaded through `homologyMap_comp` on
explicitly-formed composites (so no cross-shape `homologyMap_comp` collapse is
asked to unify `.f`s across the `(down ℕ).symm` op boundary — the documented
elaboration wall). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
lemma homologyMap_stdSide_reshape_eq (n : ℕ) :
    HomologicalComplex.homologyMap
        (restrictedStdLinearYonedaIsoNaturalityEndpoint (H := H) B).inv n
      ≫ HomologicalComplex.homologyMap (barCmpLiftStd H B) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
      = HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
              (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
              (stdChangeOfGroupChainMap H) B) n := by
  have hL : HomologicalComplex.homologyMap
        (restrictedStdLinearYonedaIsoNaturalityEndpoint (H := H) B).inv n
        ≫ HomologicalComplex.homologyMap (barCmpLiftStd H B) n
          ≫ HomologicalComplex.homologyMap
              (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
      = HomologicalComplex.homologyMap
          ((restrictedStdLinearYonedaIsoNaturalityEndpoint (H := H) B).inv
            ≫ barCmpLiftStd H B
            ≫ (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom) n := by
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  have hR : HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
              (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
              (stdChangeOfGroupChainMap H) B) n
      = HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
              (ComplexShape.down ℕ).symm).map barStdComparisonOpMap
            ≫ linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
                (stdChangeOfGroupChainMap H) B) n := by
    rw [HomologicalComplex.homologyMap_comp]
  rw [hL, hR]
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) (stdSide_reshape_chain_eq H B)

end TateCohomology
