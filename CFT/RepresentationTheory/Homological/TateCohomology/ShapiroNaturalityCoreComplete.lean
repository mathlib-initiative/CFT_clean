/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroCoindMatch

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparisonExplicit

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancel


/-!
# Foundations: ℤ/complete-standard cross-resolution naturality core for Shapiro

blueprint.tex `foundations:restr-complete` (Lemma 1.19),
`foundations:shapiro` (Prop. 1.13).

This module is the **ℤ/complete-standard analog** of the ℕ-graded core in
`CFT/Foundations/ShapiroNaturalityCore.lean`.  It isolates the Tate-free naturality
of the coefficient natural isomorphism

  `resCoindYonedaIso C :`
  `    (Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj C`
  `      ≅ (linearYoneda k (Rep k G)).obj (Rep.coind H.subtype C)`

(`CompleteResolutionTateBridgeCoind.lean`) after lifting it to homological complexes
over the `ℤ`-graded op-shape `(ComplexShape.down ℤ).symm` via
`NatIso.mapHomologicalComplex`, together with the concrete `ℤ`-graded comparison
chain maps and their de-opacified homology handles the parent residual consumes.

## Scope (mirrors the ℕ core)

`resCoindYonedaIso C` is by construction a `NatIso.ofComponents` in the resolution
object `P : (Rep k G)ᵒᵖ`, so its lift `NatIso.mapHomologicalComplex (resCoindYonedaIso
C) (down ℤ).symm` is a genuine natural transformation of functors on
`HomologicalComplex (Rep k G)ᵒᵖ (down ℤ).symm`.  Its naturality square at **any**
comparison chain map `φ` between two op-lifted `ℤ`-graded `G`-resolutions is therefore
available for free (`resCoindYonedaIso_completeStd_naturality`); its homology-level
lift via `HomologicalComplex.homologyMap_comp`
(`resCoindYonedaIso_completeStd_naturality_homologyMap`) is pure functoriality.  Both
are stated at the chain / homology level and are Tate-free — there is NO
`tateCohomologyIsoGroupHomology`, NO `tateComplexCoindHomIso`, and NO
`completeStandardHomComplexIsoGroupHomology` seam factor here (those belong to the
parent assembly, and the `C`-side Tate seam is forbidden as circular).

## The `ℤ`-graded shape/restriction seam

Unlike the ℕ core (a bar↔standard comparison **over `G`**), the parent residual's
`H`-side comparison is between the **restricted** complete standard resolution
`completeStandardResolutionRestricted K` and the full `completeStandardResolution k ↥K`.
The linchpin that lets `resCoindYonedaIso`'s *source* functor land on the restricted
resolution is that restriction of scalars is **definitional**:

  `completeStandardComplexRestricted H`
  `  = ((resFunctor H.subtype).mapHomologicalComplex _).obj (completeStandardComplex k G)`

(`CompleteResolutionInstancesRestricted.lean`), and
`(completeStandardResolution k G).complex = completeStandardComplex k G`.  Hence
`(resFunctor H.subtype).op` applied to `(completeStandardResolution k G).complex.op`
**is** `(completeStandardResolutionRestricted H).complex.op` on the nose, so the coind
Hom-duality transport `resCompletionRcyInvG C` (below) — the value of
`(NatIso.mapHomologicalComplex (resCoindYonedaIso C) (down ℤ).symm).inv` at
`(completeStandardResolution k G).complex.op` — composes directly with the `H`-side
comparison transport `gTransport C`.

The `H`-side comparison is the landed forward `f`
(`CompleteResolutionComparisonExplicit.lean`, with `covers_id`,
`homologyIsoOp_inv_eq_f_general`) and reverse `g` (`ShapiroHomologyIsoOpCancel.lean`,
with `covers_id_rev`, `homologyIsoOp_hom_eq_g_general`).  This module packages their
op-lifted, coefficient-functor images (`completeStdComparisonOpMap` /
`completeStdComparisonOpMapRev`) and re-exposes the de-opacified homology handles at
the naturality-core interface, so the parent assembly can rewrite the opaque
`homologyIsoOp` transport against the explicit `f`/`g` `homologyMap`.

Consumed by the parent residual assembly
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-2-1-1-1-1`.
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

section Naturality

variable {H : Subgroup G} (C : Rep.{u, u, u} k ↥H)

omit [Finite G] [DecidableEq G] in
/-- **The `ℤ`-graded cross-resolution naturality square of `resCoindYonedaIso C`.**
The naturality of the coefficient natural isomorphism `resCoindYonedaIso C`, lifted
to homological complexes over the op-shape `(down ℤ).symm` and evaluated at an
arbitrary comparison chain map `φ` between two op-lifted `ℤ`-graded `G`-resolutions.

Reading the square: transporting a `Hom_G(Q₂, coind C)` cochain via the coind-side
image of `φ` and then across `resCoindYonedaIso` equals first crossing via
`resCoindYonedaIso` at `Q₂` and then transporting down the `Res`-restricted image of
`φ`.  This is precisely `NatIso.mapHomologicalComplex (resCoindYonedaIso C) (down
ℤ).symm .hom.naturality φ`; the content is entirely in the seam matching the parent
plugs `φ` into, not the naturality itself.  It is the `ℤ`/complete-standard analog of
`resCoindYonedaIso_barStdComparison_naturality`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCoindYonedaIso_completeStd_naturality
    {Q₁ Q₂ : HomologicalComplex (Rep k G)ᵒᵖ (ComplexShape.down ℤ).symm} (φ : Q₁ ⟶ Q₂) :
    (((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex
          (ComplexShape.down ℤ).symm).map φ
        ≫ (NatIso.mapHomologicalComplex (resCoindYonedaIso C) (ComplexShape.down ℤ).symm).hom.app Q₂
      = (NatIso.mapHomologicalComplex (resCoindYonedaIso C) (ComplexShape.down ℤ).symm).hom.app Q₁
          ≫ (((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype C)).mapHomologicalComplex
              (ComplexShape.down ℤ).symm).map φ :=
  (NatIso.mapHomologicalComplex (resCoindYonedaIso C) (ComplexShape.down ℤ).symm).hom.naturality φ

omit [Finite G] [DecidableEq G] in
/-- **The `ℤ`-graded cross-resolution naturality square, at the homology level.**  The
homology-functor image (in degree `n`) of the chain-level naturality square
`resCoindYonedaIso_completeStd_naturality`, obtained by pure functoriality
(`homologyMap_comp`).  This is the honest, Tate-free lift of the naturality core onto
`HomologicalComplex.homologyMap`; it is the `ℤ`/complete-standard analog of
`resCoindYonedaIso_barStdComparison_naturality_homologyMap`.

Both sides stay over the op-complex shape `(down ℤ).symm` (all factors are
`mapHomologicalComplex`/`NatIso.mapHomologicalComplex` images), so the two
`homologyMap_comp` collapses are syntactic. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCoindYonedaIso_completeStd_naturality_homologyMap
    {Q₁ Q₂ : HomologicalComplex (Rep k G)ᵒᵖ (ComplexShape.down ℤ).symm} (φ : Q₁ ⟶ Q₂) (n : ℤ) :
    HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex
            (ComplexShape.down ℤ).symm).map φ) n
        ≫ HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso C)
                (ComplexShape.down ℤ).symm).hom.app Q₂) n
      = HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso C)
                (ComplexShape.down ℤ).symm).hom.app Q₁) n
          ≫ HomologicalComplex.homologyMap
              ((((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype C)).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).map φ) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    resCoindYonedaIso_completeStd_naturality C φ]

end Naturality

section Comparison

variable {H : Subgroup G}

/-- **The op-lifted forward `H`-side complete-standard comparison chain map.**  The
explicit identity-covering comparison `f : completeStandardResolutionRestricted H →
completeStandardResolution k ↥H` (`CompleteResolutionComparisonExplicit.lean`),
transported into the opposite homological-complex category
`HomologicalComplex (Rep k ↥H)ᵒᵖ (down ℤ).symm` so that the coefficient functor
`(linearYoneda k (Rep k ↥H)).obj C` (which acts on `(Rep k ↥H)ᵒᵖ` complexes) can be
applied to it.  This is the `ℤ`/complete-standard analog of `barStdComparisonOpMap`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — forward complete-standard
-- comparison, op-lifted
noncomputable def completeStdComparisonOpMap :
    (completeStandardResolution k ↥H).complex.op ⟶
      (completeStandardResolutionRestricted (k := k) H).complex.op :=
  (HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map (f (k := k) H).op

/-- **The op-lifted reverse `H`-side complete-standard comparison chain map.**  The
explicit identity-covering reverse comparison `g : completeStandardResolution k ↥H →
completeStandardResolutionRestricted H` (`ShapiroHomologyIsoOpCancel.lean`,
`= barCmpLift`), op-lifted analogously to `completeStdComparisonOpMap`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — reverse complete-standard
-- comparison, op-lifted
noncomputable def completeStdComparisonOpMapRev :
    (completeStandardResolutionRestricted (k := k) H).complex.op ⟶
      (completeStandardResolution k ↥H).complex.op :=
  (HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map (g (k := k) H).op

-- PORT_STANDARD.md §3 rule 2 / §5 (task port-foundations-p15-seamtags): transparent wrapper — the
-- functor image (`opFunctor.map`) of the known comparison chain map `g`, no data of its own.
-- Written as a separate `attribute` command rather than `@[...]` on the declaration, because
-- `sig_set` in scripts/port_gate_check.py folds an attribute prefix into the signature (rule 5).
attribute [implicit_reducible] completeStdComparisonOpMapRev

/-- **De-opacified homology handle for the forward comparison transport.**  The
homology-functor image (in degree `n`) of the coefficient-functor image of
`completeStdComparisonOpMap` equals the inverse of the abstract `homologyIsoOp`
transport between the restricted and full complete standard resolutions.  This is the
naturality-core re-export of the landed `homologyIsoOp_inv_eq_f_general`
(`CompleteResolutionComparisonExplicit.lean`); it removes the `.choose` opacity of the
`.inv` direction of the transport. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem homologyMap_completeStdComparisonOpMap_eq_homologyIsoOp_inv (C : Rep k ↥H) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex (ComplexShape.down ℤ).symm).map
          (completeStdComparisonOpMap (k := k) (H := H))) n
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) n).inv :=
  homologyIsoOp_inv_eq_f_general (k := k) (H := H) C n

omit [DecidableEq G] in
/-- **De-opacified homology handle for the reverse comparison transport.**  Dual to
`homologyMap_completeStdComparisonOpMap_eq_homologyIsoOp_inv`: the homology-functor
image (in degree `n`) of the coefficient-functor image of `completeStdComparisonOpMapRev`
equals the `.hom` direction of the abstract `homologyIsoOp` transport.  This is the
naturality-core re-export of the landed `homologyIsoOp_hom_eq_g_general`
(`ShapiroHomologyIsoOpCancel.lean`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom (C : Rep k ↥H) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex (ComplexShape.down ℤ).symm).map
          (completeStdComparisonOpMapRev (k := k) (H := H))) n
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) n).hom :=
  homologyIsoOp_hom_eq_g_general (k := k) (H := H) C n

end Comparison

section CrossResolution

variable {H : Subgroup G} (C : Rep.{u, u, u} k ↥H)

/-- **The coind Hom-duality transport at the complete standard `G`-resolution.**  The
value of `(NatIso.mapHomologicalComplex (resCoindYonedaIso C) (down ℤ).symm).inv` at
`(completeStandardResolution k G).complex.op`.  Its codomain is, on the nose (via the
definitional restriction `Res(completeStandardResolution k G) =
completeStandardResolutionRestricted H`), the `H`-Hom complex over
`completeStandardResolutionRestricted H`, so it composes directly with the reverse
comparison transport `completeStdComparisonOpMapRev` (`crossResolutionBridge`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
noncomputable def resCompletionRcyInvG :=
  (NatIso.mapHomologicalComplex (resCoindYonedaIso C) (ComplexShape.down ℤ).symm).inv.app
    ((completeStandardResolution k G).complex.op)

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — the value at one object of the inverse of
-- a known natural iso (`resCoindYonedaIso` transported by `mapHomologicalComplex`).
attribute [implicit_reducible] resCompletionRcyInvG

/-- **The cross-resolution coind Hom-duality bridge chain map.**  The composite of the
coind Hom-duality transport `resCompletionRcyInvG` (from the coind `Hom`-complex over
`completeStandardResolution k G` to the `H`-Hom complex over
`completeStandardResolutionRestricted H`) with the reverse comparison transport
(the coefficient image of `completeStdComparisonOpMapRev`, from
`completeStandardResolutionRestricted H` to `completeStandardResolution k ↥H`).  This
is the chain-level cross-resolution bridge relating the coind side over `G` to the
`H`-side complete standard Hom complex; its homology in degree `n` is the transport the
parent residual assembly matches against the bar/coefficient data.  Type-checks by the
definitional restriction seam described in the module docstring. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
noncomputable def crossResolutionBridge :=
  resCompletionRcyInvG C
    ≫ (((linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex (ComplexShape.down ℤ).symm).map
        (completeStdComparisonOpMapRev (k := k) (H := H))

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — the composite of the two known maps
-- `resCompletionRcyInvG` and the coefficient-functor image of `completeStdComparisonOpMapRev`.
attribute [implicit_reducible] crossResolutionBridge

omit [DecidableEq G] in
/-- **Homology-level `homologyMap_comp` split of the cross-resolution bridge.**  The
homology-functor image (degree `n`) of `crossResolutionBridge` factors as the
composite of the homology maps of its two factors.  Combined with
`homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom`, this exposes the
`H`-side factor as the explicit `homologyIsoOp` `.hom`, leaving the coind factor
`homologyMap (resCompletionRcyInvG C) n` as the sole `resCoindYonedaIso`-transport
input to the parent assembly. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem homologyMap_crossResolutionBridge (n : ℤ) :
    HomologicalComplex.homologyMap (crossResolutionBridge C) n
      = HomologicalComplex.homologyMap (resCompletionRcyInvG C) n
          ≫ HomologicalComplex.homologyMap
              ((((linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).map
                (completeStdComparisonOpMapRev (k := k) (H := H))) n := by
  rw [crossResolutionBridge]
  exact HomologicalComplex.homologyMap_comp _ _ n

end CrossResolution

end TateCohomology
