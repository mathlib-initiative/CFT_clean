/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroCoindMatch


/-!
# Foundations: CRUX2 cross-resolution naturality core for Shapiro

blueprint.tex `foundations:restr-complete` (Lemma 1.19),
`foundations:shapiro` (Prop. 1.13).

This module isolates the **Tate-free naturality core** (content (iii) of the
session-2 reconnaissance recorded in task
`foundations-10-2-5-1-1-2-1-3-1-5-2`) that the bar-level residual
`homologyMap_Theta_comp_barComparison_residual` rests on.

## What is (and is not) here

The coefficient natural isomorphism

  `resCoindYonedaIso B :`
  `    (Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B`
  `      ≅ (linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)`

(`CompleteResolutionTateBridgeCoind.lean`) is, by construction, natural **in the
resolution object `P : (Rep k G)ᵒᵖ`** — it is a `NatIso.ofComponents`.  Lifting
it to homological complexes via `NatIso.mapHomologicalComplex` and evaluating the
resulting natural transformation on the identity-covering bar↔standard comparison
chain map `Rep.barComplex.isoStandardComplex k G` gives the commuting square

```
Hom_H(Res std(G), B) ← RCY_std ─ Hom_G(std(G), coind B)
        │                                │  linYonedaObjMapIso cmp_G (coind B)
        │ Res-transport of cmp           ↓
Hom_H(Res bar(G), B) ← RCY_bar ─ Hom_G(bar(G), coind B)
```

where the horizontals are the chain-level components of `resCoindYonedaIso B`
transported through `NatIso.mapHomologicalComplex`, the right vertical is exactly
the `linYonedaObjMapIso (barComplex.isoStandardComplex k G) (coind B)` used by the
residual (they are *definitionally equal*, see
`linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso`), and the
left vertical is the `resFunctor.op ⋙ linearYoneda B` image of the same comparison
map (i.e. the comparison map restricted along `Res`).

This square is **purely the cross-resolution naturality of `resCoindYonedaIso`**.
It is Tate-free: there is NO `csHomComplexHomologyIsoPos`, NO `groupCohomologyIso`,
NO Tate complex, NO `completeStandardHomComplexIsoGroupCohomology`, and it is
stated at the chain / complex-morphism level, not on homology.  The residual's
remaining content — the `csHomComplexHomologyIsoPos` reindex, the
`groupCohomologyIso` bar-resolution comparisons, and the change of resolution on
the `H` side (`barResolution k ↥H` vs `shRes H`) — is exactly what is *not* here;
that homology reindex assembly is deferred to the parent residual.

Consumed by `foundations-10-2-5-1-1-2-1-3-1-5-2` (the residual assembly).
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype G]->[Finite G];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

/-- **The op-lifted bar↔standard comparison chain map over `G`.**  The
identity-covering comparison `Rep.barComplex.isoStandardComplex k G : barComplex ≅
standardComplex` (a chain iso in `Rep k G`), transported into the opposite
homological-complex category `HomologicalComplex (Rep k G)ᵒᵖ (down ℕ).symm` so
that the coefficient functors `Fᵒᵖ ⋙ linearYoneda …` (which act on `(Rep k G)ᵒᵖ`
complexes) can be applied to it.  This is the single morphism at which the
`resCoindYonedaIso`-naturality square is evaluated. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — bar↔standard comparison as an op-complex map
noncomputable def barStdComparisonOpMap :
    (Rep.standardComplex k G).op ⟶ (Rep.barComplex k G).op :=
  (HomologicalComplex.opFunctor (Rep k G) (ComplexShape.down ℕ)).map
    (Rep.barComplex.isoStandardComplex k G).hom.op

omit [Finite G] [DecidableEq G] in
/-- **The coind-side vertical is `linYonedaObjMapIso` of the comparison.**  The
`(linearYoneda (coind B))`-image of the op-lifted comparison `barStdComparisonOpMap`
is, on the nose, the comparison map `linYonedaObjMapIso (barComplex.isoStandardComplex
k G) (coind B)` used by the bar-level residual.  This is the definitional bridge
that lets the residual assembly consume the naturality square below directly. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coind-side comparison identification
lemma linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) :
    (((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
        (ComplexShape.down ℕ).symm).map barStdComparisonOpMap
      = (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
          (Rep.coind H.subtype B)).hom :=
  rfl

omit [Finite G] [DecidableEq G] in
/-- Degreewise action of the `(Res.op ⋙ linearYoneda B)`-image of `barStdComparisonOpMap`:
on a degree-`n` element `x : Res((standardComplex k G).X n) ⟶ B` it is precomposition with
`Res((barComplex.isoStandardComplex k G).hom.f n)`. -/
lemma resLinearYoneda_map_barStdComparisonOpMap_f_hom_apply {H : Subgroup G}
    (B : Rep.{u, u, u} k ↥H) (n : ℕ)
    (x : (Rep.resFunctor H.subtype).obj ((Rep.standardComplex k G).X n) ⟶ B) :
    (((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).map barStdComparisonOpMap).f n).hom x
      = (Rep.resFunctor H.subtype).map ((Rep.barComplex.isoStandardComplex k G).hom.f n) ≫ x :=
  rfl

omit [Finite G] [DecidableEq G] in
/-- **CRUX2 cross-resolution naturality core (Tate-free, chain level).**  The
naturality square of the coefficient natural isomorphism `resCoindYonedaIso B`,
lifted to homological complexes and evaluated at the identity-covering
bar↔standard comparison chain map over `G`.

Reading the square: transporting a `Hom_G(std(G), coind B)` cochain down to
`Hom_G(bar(G), coind B)` via the comparison (right vertical,
`linYonedaObjMapIso (barComplex.isoStandardComplex k G) (coind B)`) and then across
to `Hom_H(Res bar(G), B)` via `resCoindYonedaIso` (bottom horizontal) equals first
crossing to `Hom_H(Res std(G), B)` (top horizontal) and then transporting down via
the `Res`-restricted comparison (left vertical).

The identity is precisely the naturality of the natural transformation
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm).hom` at
`barStdComparisonOpMap`, i.e. content (iii) of the residual recon.  It carries the
cross-resolution matching content only — all `csHomComplexHomologyIsoPos` /
`groupCohomologyIso` homology bookkeeping is deferred to the parent residual. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCoindYonedaIso_barStdComparison_naturality
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) :
    (((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).map barStdComparisonOpMap
        ≫ (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.app
            ((Rep.barComplex k G).op)
      = (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.app
            ((Rep.standardComplex k G).op)
          ≫ (((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
              (ComplexShape.down ℕ).symm).map barStdComparisonOpMap :=
  (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.naturality
    barStdComparisonOpMap

omit [Finite G] [DecidableEq G] in
/-- **CRUX2 cross-resolution naturality core, coind-side in `linYonedaObjMapIso`
form.**  Same square as `resCoindYonedaIso_barStdComparison_naturality`, with the
coind-side (right) vertical rewritten as the residual's
`linYonedaObjMapIso (barComplex.isoStandardComplex k G) (coind B)` via the
definitional bridge `linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso`.
This is the form the bar-level residual assembly consumes directly. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCoindYonedaIso_barStdComparison_naturality_linYoneda
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) :
    (((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).map barStdComparisonOpMap
        ≫ (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.app
            ((Rep.barComplex k G).op)
      = (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.app
            ((Rep.standardComplex k G).op)
          ≫ (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
              (Rep.coind H.subtype B)).hom := by
  rw [← linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso B]
  exact resCoindYonedaIso_barStdComparison_naturality B

omit [Finite G] [DecidableEq G] in
/-- **CRUX2 cross-resolution naturality core, at the ℕ-homology level.**  The
homology-functor image (in degree `n`) of the chain-level naturality square
`resCoindYonedaIso_barStdComparison_naturality_linYoneda`.

This is the honest, `groupCohomologyIso`-free / Tate-free lift of the naturality
core onto `HomologicalComplex.homologyMap`, obtained by pure functoriality
(`homologyMap_comp`) from the chain identity.  It is the homology-level form that
the bar-level residual assembly
(`homologyMap_ThetaStd_transport_naturality_residual`,
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1`) consumes for the coind-side / left
square; the remaining bookkeeping (the reshape/unop bridge to the target's
`ChainComplex ℕ` shapes, the H-side change-of-resolution homology square, and the
`ThetaStd` ℤ/complete-standard presentation bridge) is deferred to that
assembly.

Both sides are kept over the op-complex shape `(down ℕ).symm` (all factors are
`mapHomologicalComplex`/`NatIso.mapHomologicalComplex` images), so the two
`homologyMap_comp` collapses used in the proof are *syntactic*, avoiding the
shape mismatch triggered by the `linYonedaObjMapIso` (`ChainComplex ℕ`) form
(cf. the elaboration-wall note in `ShapiroStdBarMatch.lean`).  The coind-side
vertical is bridged to `linYonedaObjMapIso` degreewise by
`linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCoindYonedaIso_barStdComparison_naturality_homologyMap
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
            (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
        ≫ HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
                (ComplexShape.down ℕ).symm).hom.app
              ((Rep.barComplex k G).op)) n
      = HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
                (ComplexShape.down ℕ).symm).hom.app
              ((Rep.standardComplex k G).op)) n
          ≫ HomologicalComplex.homologyMap
              ((((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
                (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    resCoindYonedaIso_barStdComparison_naturality B]

/-! ## ℕ-homology reshape/unop bridges to the residual's `ChainComplex ℕ` factors

These single-morphism (degreewise/one-factor) homology-level identities bridge the
two op-shape verticals of the naturality core to the residual's
`ChainComplex (ModuleCat k) ℕ` target factors, so the parent residual assembly
(`homologyMap_ThetaStd_transport_naturality_residual`,
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1`) can rewrite one for the other via
single-morphism `rw`/`erw`.  Each is a `homologyMap` image of a *definitional*
(`rfl`) morphism identity, so it fires under `instances` transparency where the
composed `← homologyMap_comp` collapse across the `ChainComplex ℕ`/op boundary
does NOT (see the parent notes' error trail).

The key defeq that makes these type-correct is `(ComplexShape.down ℕ).symm =
ComplexShape.up ℕ` on the nose (`down' 1` has `Rel i j := j + 1 = i`, so
`(down ℕ).symm.Rel i j = (i + 1 = j) = (up ℕ).Rel i j`), together with
`(barResolution k G).complex = barComplex k G` definitionally. -/

omit [Finite G] [DecidableEq G] in
/-- **(b1) Coind-side reshape bridge, at homology.**  The homology-functor image
in degree `n` of the coind-side vertical of the naturality core equals the
homology-functor image of the residual's coind-side comparison factor
`(linYonedaObjMapIso (barComplex.isoStandardComplex k G) (coind B)).hom`.  This is
the `homologyMap` image of the *definitional* chain-map identity
`linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso`, packaged as a
named single-morphism homology lemma so the residual assembly can consume it at
the composed-morphism level. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coind-side reshape bridge on homology
lemma homologyMap_coindVertical_eq_linYonedaObjMapIso
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
            (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
      = HomologicalComplex.homologyMap
          (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
            (Rep.coind H.subtype B)).hom n :=
  congrArg (fun f => HomologicalComplex.homologyMap f n)
    (linearYoneda_coind_mapHomologicalComplex_map_eq_linYonedaObjMapIso B)

omit [Finite G] [DecidableEq G] in
/-- **The op-lifted `resCoindYonedaIso` transport at the bar resolution equals the
Shapiro iso-builder over `G`.**  The forward (`.hom`) component of
`NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm` evaluated at
`(barComplex k G).op` is, degreewise, the `Res ⊣ Coind` Hom-adjunction
equivalence — the same component as Mathlib's Shapiro iso-builder
`linearYonedaObjResProjectiveResolutionIso (barResolution k G) B`.  This packages
the degreewise `rfl` bridge
`linearYonedaObjResProjectiveResolutionIso_hom_f_eq_resCoindYonedaIso` at the
chain-map level, over the (definitionally equal) `(down ℕ).symm = up ℕ` shape and
`(barResolution k G).complex = barComplex k G`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — bar proj-side factor identification
lemma resCoindYonedaIso_barTransport_eq_shapiroBuilder
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) :
    (NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℕ).symm).hom.app
          ((Rep.barComplex k G).op)
      = (groupCohomology.linearYonedaObjResProjectiveResolutionIso
          (barResolution k G) B).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

omit [Finite G] [DecidableEq G] in
/-- **(b2) bar-resolution proj-side reshape bridge, at homology (forward).**  The
homology-functor image in degree `n` of the op-shape transport
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm).hom.app
(barComplex k G).op` equals the homology-functor image of the residual's
bar-resolution proj-side factor
`(linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).hom`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — bar proj-side factor, homology
lemma homologyMap_barTransport_eq_shapiroBuilder
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).hom.app
            ((Rep.barComplex k G).op)) n
      = HomologicalComplex.homologyMap
          (groupCohomology.linearYonedaObjResProjectiveResolutionIso
            (barResolution k G) B).hom n :=
  congrArg (fun f => HomologicalComplex.homologyMap f n)
    (resCoindYonedaIso_barTransport_eq_shapiroBuilder B)

omit [Finite G] [DecidableEq G] in
/-- **(b2, inverse form) bar-resolution proj-side reshape bridge, at homology.**
The `.inv`-direction version required by the residual: the homology-functor image
in degree `n` of the *inverse* op-shape transport
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm).inv.app
(barComplex k G).op` equals the homology-functor image of the residual's actual
target factor `(linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).inv`.
This is the directly-usable form: both sides are the `.inv` of the same iso, so
the residual assembly can rewrite one for the other by a single-morphism `rw`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — bar proj-side factor (inv), homology
lemma homologyMap_barTransport_inv_eq_shapiroBuilder
    {H : Subgroup G} (B : Rep.{u, u, u} k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).inv.app
            ((Rep.barComplex k G).op)) n
      = HomologicalComplex.homologyMap
          (groupCohomology.linearYonedaObjResProjectiveResolutionIso
            (barResolution k G) B).inv n :=
  congrArg (fun f => HomologicalComplex.homologyMap f n)
    (by apply HomologicalComplex.hom_ext; intro m; rfl)

end TateCohomology
