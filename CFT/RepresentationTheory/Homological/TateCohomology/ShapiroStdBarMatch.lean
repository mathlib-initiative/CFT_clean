/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroThetaStdReindex

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroThetaStdPresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCore

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroCoindMatch

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroUnitBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancelUp

public import CFT.RepresentationTheory.Homological.TateCohomology.GroupCohomologyIsoComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroStdBarReshape


/-!
# Foundations: CRUX2 ℕ-graded standard/bar homology matching (part (B.2) of the -5-2 residual)

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:shapiro`
(Prop. 1.13).

This module establishes the **ℕ-graded standard/bar homology matching** that is the
second half of the bar-level residual `homologyMap_Theta_comp_barComparison_residual`
(`CFT/Foundations/Shapiro.lean`, task `foundations-10-2-5-1-1-2-1-3-1-5-2`), AFTER the
ℤ→ℕ reindex of sibling `-5-2-2` (`ShapiroThetaStdReindex.lean`) has stripped
`csHomComplexHomologyIsoPos` off `homologyMap (Theta)`, exposing the positive-degree
standard-complex cross-group transport `ThetaStd H B`.

## Main declaration

* `homologyMap_ThetaStd_comp_barComparison_matching` — the ℕ-graded matching consumed by
  the parent residual `-5-2`.  Concretely (`n ≥ 1`):

  ```
  homologyMap (ThetaStd H B) n
      ≫ homologyMap (linYonedaObjMapIso (barComplex.isoStandardComplex k ↥H) B).hom n
        ≫ (groupCohomologyIso B n (barResolution k ↥H)).inv
    = homologyMap (linYonedaObjMapIso (barComplex.isoStandardComplex k G) (coind B)).hom n
        ≫ (groupCohomologyIso (coind B) n (barResolution k G)).inv
        ≫ homologyMap (shPhi H B) n ≫ (groupCohomologyIso B n (shRes H)).inv
  ```

## Proof route (machine-checked reduction)

The `groupCohomologyIso` / `inhomogeneousCochainsIso` bookkeeping is discharged here,
reducing the matching to a pure ℕ-homology cross-resolution naturality identity of
transport chain maps (`homologyMap_ThetaStd_transport_naturality_residual`, deferred to
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1`):

* `gci_barRes_inv` — over the bar resolution, `groupCohomologyIso` is the homology of
  `inhomogeneousCochainsIso` (`groupCohomologyIso_barResolution_hom`, `ShapiroGlue.lean`);
  the inverse is taken via `homologyMapIso`.
* `hshRes_inv` — the **H-side change of resolution** (`barResolution k ↥H` vs
  `shRes H = Res(barResolution k G)`): `(groupCohomologyIso B n (shRes H)).inv` is
  reconciled with `(groupCohomologyIso B n (barResolution k ↥H)).inv` through
  `homologyMap (linYonedaPrecomp …)` of the identity-covering comparison
  `barChangeOfGroupChainMap H`, via
  `groupCohomologyIso_comparison_eq_homologyMap` (`GroupCohomologyIsoComparison.lean`).
* `gci_coind_comp_shPhi` — the coind-side `inhomogeneousCochainsIso (coind B)` round-trip
  between `(groupCohomologyIso (coind B) n (barResolution k G)).inv` and `shPhi` cancels
  (`coindIso_hom_eq_shPhi` / `shPhi` unfolds to `inhomogeneousCochainsIso (coind B) ≫
  linearYonedaObjResProjectiveResolutionIso.inv`).

What remains — the genuine cross-group, Tate-free, ℕ-homology content connecting
`homologyMap (ThetaStd)` (transport of `resCoindYonedaIso` along `standardComplex k G`
restricted to `H`) to `homologyMap (shPhi)` (transport of the SAME `resCoindYonedaIso`
along `barResolution k G` restricted to `H`) through the two bar↔standard comparisons
`linYonedaObjMapIso (barComplex.isoStandardComplex …)` and the `linYonedaPrecomp`
change of resolution — is the residual consumed via the landed naturality core
`resCoindYonedaIso_barStdComparison_naturality[_linYoneda]` (`ShapiroNaturalityCore.lean`).
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype _]->[Finite _];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- Inverse form of `groupCohomologyIso` over the bar resolution:
`groupCohomologyIso` there is the `homologyMapIso` of `inhomogeneousCochainsIso`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
lemma gci_barRes_inv {G : Type u} [Group G] (B : Rep k G) (n : ℕ) :
    (groupCohomologyIso B n (Rep.barResolution k G)).inv
      = HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso B).inv n := by
  have : groupCohomologyIso B n (Rep.barResolution k G)
      = HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso B) n := by
    apply Iso.ext
    rw [groupCohomologyIso_barResolution_hom, HomologicalComplex.homologyMapIso_hom]
  rw [this, HomologicalComplex.homologyMapIso_inv]

omit [Finite G] in
/-- `homologyMap` of `shPhi`, factored through `inhomogeneousCochainsIso (coind B)` and
the Shapiro coefficient iso `linearYonedaObjResProjectiveResolutionIso`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
lemma homologyMap_shPhi_expand (H : Subgroup G) (B : Rep k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap (shPhi H B) n
      = HomologicalComplex.homologyMap
          (groupCohomology.inhomogeneousCochainsIso (Rep.coind H.subtype B)).hom n
        ≫ HomologicalComplex.homologyMap
            (groupCohomology.linearYonedaObjResProjectiveResolutionIso
              (Rep.barResolution k G) B).inv n :=
  HomologicalComplex.homologyMap_comp _ _ n

omit [Finite G] in
/-- The coind-side `groupCohomologyIso` inverse followed by `homologyMap (shPhi)`
collapses to `homologyMap` of the Shapiro coefficient iso inverse: the
`inhomogeneousCochainsIso (coind B)` round-trip cancels. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
lemma gci_coind_comp_shPhi (H : Subgroup G) (B : Rep k ↥H) (n : ℕ) :
    (groupCohomologyIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) n
        (Rep.barResolution k G)).inv
      ≫ HomologicalComplex.homologyMap (shPhi H B) n
      = HomologicalComplex.homologyMap
          (groupCohomology.linearYonedaObjResProjectiveResolutionIso
            (Rep.barResolution k G) B).inv n := by
  rw [gci_barRes_inv, homologyMap_shPhi_expand,
    ← HomologicalComplex.homologyMapIso_inv, ← HomologicalComplex.homologyMapIso_hom]
  exact Iso.inv_hom_id_assoc _ _

omit [Finite G] in
/-- Reassociated form of `gci_coind_comp_shPhi`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
lemma gci_coind_comp_shPhi_assoc (H : Subgroup G) (B : Rep k ↥H) (n : ℕ)
    {Z : ModuleCat k}
    (h : HomologicalComplex.homology ((shRes H).complex.linearYonedaObj k B) n ⟶ Z) :
    (groupCohomologyIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) n
        (Rep.barResolution k G)).inv
      ≫ HomologicalComplex.homologyMap (shPhi H B) n ≫ h
      = HomologicalComplex.homologyMap
          (groupCohomology.linearYonedaObjResProjectiveResolutionIso
            (Rep.barResolution k G) B).inv n ≫ h := by
  rw [← gci_coind_comp_shPhi H B n]
  exact (Category.assoc _ _ _).symm

/-- **CRUX2 ℕ-homology cross-resolution transport naturality residual.**  The genuine
cross-group, Tate-free content of the standard/bar matching, after all
`groupCohomologyIso` / `inhomogeneousCochainsIso` bookkeeping has been discharged.

`ThetaStd H B` transports `resCoindYonedaIso B` along `standardComplex k G` restricted to
`H`; `linearYonedaObjResProjectiveResolutionIso (barResolution k G) B` transports the SAME
`resCoindYonedaIso B` along `barResolution k G` restricted to `H`; the two bar↔standard
comparisons `linYonedaObjMapIso (barComplex.isoStandardComplex …)` and the `linYonedaPrecomp`
change of resolution reconcile them on homology.  Consumed via the naturality core
`resCoindYonedaIso_barStdComparison_naturality[_linYoneda]` (`ShapiroNaturalityCore.lean`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_ThetaStd_transport_naturality_residual
    (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaStd H B) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
          ≫ HomologicalComplex.homologyMap
              (groupCohomology.inhomogeneousCochainsIso B).inv n
      = HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom n
          ≫ HomologicalComplex.homologyMap
              (groupCohomology.linearYonedaObjResProjectiveResolutionIso
                (Rep.barResolution k G) B).inv n
            ≫ HomologicalComplex.homologyMap
                (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
                  (barChangeOfGroupChainMap H) B) n
              ≫ HomologicalComplex.homologyMap
                  (groupCohomology.inhomogeneousCochainsIso B).inv n := by
  suffices key : HomologicalComplex.homologyMap (ThetaStd H B) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
      = HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom n
          ≫ HomologicalComplex.homologyMap
              (groupCohomology.linearYonedaObjResProjectiveResolutionIso
                (Rep.barResolution k G) B).inv n
            ≫ HomologicalComplex.homologyMap
                (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
                  (barChangeOfGroupChainMap H) B) n by
    have hr := reassoc_of% key
    refine (hr _).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  -- `resCoindYonedaIso` is a natural iso, so its transports cancel at each
  -- resolution object (single-morphism collapse, within one op-shape world).
  have cancelStd : HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
            (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n
        ≫ HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).hom.app ((Rep.standardComplex k G).op)) n
      = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_app,
      HomologicalComplex.homologyMap_id]
  have cancelBar : HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
            (ComplexShape.down ℕ).symm).hom.app ((Rep.barComplex k G).op)) n
        ≫ HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).inv.app ((Rep.barComplex k G).op)) n
      = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id_app,
      HomologicalComplex.homologyMap_id]
  have core := resCoindYonedaIso_barStdComparison_naturality_homologyMap B n
  -- The coind-side transport equals the `resCoindYonedaIso`-conjugate of `Hvert`.
  have key2 : HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
            (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
      = HomologicalComplex.homologyMap
            ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n
          ≫ HomologicalComplex.homologyMap
              ((((Rep.resFunctor H.subtype).op ⋙
                (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
                (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
            ≫ HomologicalComplex.homologyMap
                ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
                  (ComplexShape.down ℕ).symm).hom.app ((Rep.barComplex k G).op)) n := by
    rw [← Category.id_comp (HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n),
      ← cancelStd, Category.assoc, ← core]
  -- **Coefficient square** (from the landed naturality core, Tate-free).
  have CS : HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
            (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n
        ≫ HomologicalComplex.homologyMap
            ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
              (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n
      = HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom n
          ≫ HomologicalComplex.homologyMap
              (groupCohomology.linearYonedaObjResProjectiveResolutionIso
                (Rep.barResolution k G) B).inv n := by
    rw [← homologyMap_coindVertical_eq_linYonedaObjMapIso,
      ← homologyMap_barTransport_inv_eq_shapiroBuilder, key2]
    refine Eq.symm (Eq.trans (Category.assoc _ _ _) ?_)
    refine congrArg (fun x => HomologicalComplex.homologyMap
        ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
          (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n ≫ x) ?_
    -- `(Hvrestr ≫ RCYhomBar) ≫ RCYinvBar = Hvrestr`, closed by term-mode
    -- associativity + `cancelBar` (rw fails here: `RCY.hom.app`/`.inv.app` do not
    -- reduce under `instances` transparency — the documented elaboration wall).
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun x => HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
            (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
            (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n ≫ x) cancelBar).trans
        (Category.comp_id _))
  -- **H-side change-of-resolution square** (genuine cross-resolution content):
  -- the std-side comparison lift and the bar-side lift `barChangeOfGroupChainMap H`
  -- cover the same identity augmentation over `↥H`, hence agree on homology.
  have HS : HomologicalComplex.homologyMap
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
                (barChangeOfGroupChainMap H) B) n := by
    -- Land the std side on the common ↥H projective-resolution pair
    -- `P = barResolution k ↥H`, `Q = shRes H` via the reshape identity (`-5-2`),
    -- then swap the identity-covering comparison lift `stdChangeOfGroupChainMap`
    -- for `barChangeOfGroupChainMap` under the shared `Hvrestr` prefactor using the
    -- `-2` covers engine (any two identity-covering lifts agree on homology).
    rw [homologyMap_stdSide_reshape_eq]
    exact congrArg
      (fun x => HomologicalComplex.homologyMap
          ((((Rep.resFunctor H.subtype).op ⋙
              (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
            (ComplexShape.down ℕ).symm).map barStdComparisonOpMap) n ≫ x)
      (groupCohomologyIso_homologyMap_linYonedaPrecomp_eq_of_covers
        (G := ↥H) B (Rep.barResolution k ↥H) (shRes H)
        (stdChangeOfGroupChainMap H) (barChangeOfGroupChainMap H)
        (stdChangeOfGroupChainMap_lifts_id H) (barChangeOfGroupChainMap_lifts_id H) n)
  -- **`endC` reshape bridge is the identity on homology** (refl-components iso
  -- between definitionally-equal complexes).
  have EC : HomologicalComplex.homologyMap
        (stdLinearYonedaIsoNaturalityEndpointCoind H B).hom n = 𝟙 _ := by
    rw [stdLinearYonedaIsoNaturalityEndpointCoind_hom]
    exact HomologicalComplex.homologyMap_id _ _
  -- Assemble: expand `ThetaStd`, discharge the `endC` bridge, then thread the
  -- coefficient square `CS` and the H-side square `HS`.
  rw [homologyMap_ThetaStd_eq_coef_comp_barCmpLiftStd,
      homologyMap_ThetaStdCoef_eq_naturalityEndpoint_inv, EC]
  -- goal: ((𝟙 ≫ RCYinvStd ≫ endR.inv) ≫ barCmpLiftStd) ≫ cmpH = cmpG.hom ≫ bt.inv ≫ lyp;
  -- the `𝟙` sits at the `linearYonedaObj`/`mapHomologicalComplex` junction (Mathlib
  -- `ChainComplex.linearYonedaObj`), so it is absorbed in term mode.
  refine ((congrArg (fun x => (x ≫ _) ≫ _) (Category.id_comp _)).trans
    (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
    (congrArg (fun x => HomologicalComplex.homologyMap
        ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
          (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n ≫ x) HS))).trans ?_
  have hCS := reassoc_of% CS
  exact hCS _

/-- **CRUX2 ℕ-graded standard/bar homology matching** (part (B.2) of the `-5-2` residual).
Connects the positive-part transport `ThetaStd H B` (`-5-2-2`) to `homologyMap (shPhi H B)`
through the bar↔standard comparisons, the `groupCohomologyIso` bar-resolution comparisons,
and the H-side change of resolution.  This is the lemma the parent bar-level residual
`homologyMap_Theta_comp_barComparison_residual` consumes after the `-5-2-2` reindex.

The `groupCohomologyIso` / `inhomogeneousCochainsIso` bookkeeping (including the H-side
change of resolution via `groupCohomologyIso_comparison_eq_homologyMap` and the coind-side
`inhomogeneousCochainsIso` round-trip cancellation) is discharged here; the residual
cross-resolution transport naturality is `homologyMap_ThetaStd_transport_naturality_residual`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem homologyMap_ThetaStd_comp_barComparison_matching
    (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaStd H B) n
        ≫ HomologicalComplex.homologyMap
            (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
          ≫ (groupCohomologyIso B n (Rep.barResolution k ↥H)).inv
      = HomologicalComplex.homologyMap
              (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
                (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom n
          ≫ (groupCohomologyIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) n
              (Rep.barResolution k G)).inv
            ≫ HomologicalComplex.homologyMap (shPhi H B) n
              ≫ (groupCohomologyIso B n (shRes H)).inv := by
  -- H-side change of resolution: convert `(gci B n (shRes H)).inv`.
  have hcmp := groupCohomologyIso_comparison_eq_homologyMap B
    (Rep.barResolution k ↥H) (shRes H) (barChangeOfGroupChainMap H)
    (barChangeOfGroupChainMap_lifts_id H) n
  have hshRes_inv : (groupCohomologyIso B n (shRes H)).inv
      = HomologicalComplex.homologyMap
          (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
            (barChangeOfGroupChainMap H) B) n
        ≫ (groupCohomologyIso B n (Rep.barResolution k ↥H)).inv := by
    rw [← hcmp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Discharge the `groupCohomologyIso` / `inhomogeneousCochainsIso` bookkeeping, then
  -- close with the cross-resolution transport naturality residual.
  rw [gci_barRes_inv B n, hshRes_inv, gci_barRes_inv B n]
  exact (homologyMap_ThetaStd_transport_naturality_residual H B n).trans
    (congrArg (_ ≫ ·) (gci_coind_comp_shPhi_assoc H B n _).symm)

end TateCohomology
