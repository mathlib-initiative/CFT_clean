/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreement

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation


/-!
# Per-layer coprojection = continuous inflation (positive degree)

Task `dual-4-4-les-packaging-1-2-3-1-1-2` (HelperA of the two-δ reconciliation
`dual-4-4-les-packaging-1-2-3-1-1`).

For a discrete `A : Rep k G` (`G` profinite), `n ≥ 1`, and open normal
`U ⊴ G`, the inflation-colimit coprojection into the forgotten-continuous
cohomology endpoint,

  `tateProfiniteι A n hn0 U ≫ (tateProfiniteForgottenContIso A hA n hn).hom`,

is exactly the Mathlib continuous inflation `continuousInf (discreteModel A) n.toNat U`
(forgotten into `ModuleCat k`), conjugated by the finite-layer agreement iso
`layerContAgreementIso` on the source and the whole-group forgotten-cohomology
bridge `forgottenContCohomologyObjIso` on the target — the *same* iso vocabulary
that `continuousInf_comm_δ_gen`
(`CFT/ProfiniteCohomology/ContinuousInflationDelta.lean`) uses, so that the
assembly parent can close the δ-square directly.

## Proof route (all ingredients already exist)

* `tateProfiniteι` peels into the finite-layer homology cocone leg
  `homologyMap (contCochainInflation U)` via
  `colimit.comp_coconePointUniqueUpToIso_hom` (the `leg` pattern from
  `tateProfiniteContCohomologyIso_naturality`), after cancelling the pair of
  apex `eqToHom` casts of `tateProfiniteι` / `tateProfiniteContCohomologyIso`.
* `bridgeU_comp_contCochainInflation` (`ColimitBridge.lean`) is the leg square
  relating `bridgeU` (= `layerContAgreementIso`), `contCochainInflation`,
  `continuousInf`, and `bridgeG`.
* The residual `bridgeG ≫ contCohomologyForgottenIso⁻¹ = forgottenContCohomologyObjIso⁻¹`
  is pure iso bookkeeping: both sides collapse to the `forgetHomologyNatIso`
  component at `homogeneousCochains (discreteModel A)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation ContinuousCohomology groupCohomology
  TopRep
open ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Iso reconciliation.** The whole-group homology bridge `bridgeG` followed by
the inverse homogeneous↔inhomogeneous model iso `contCohomologyForgottenIso⁻¹`
is exactly the whole-group forgotten-cohomology bridge
`forgottenContCohomologyObjIso⁻¹`. Both collapse to the `forgetHomologyNatIso`
component at `homogeneousCochains (discreteModel A)`. -/
theorem bridgeG_comp_contCohomologyForgottenIso_inv (A : Rep.{u} k G) (hA : IsDiscrete A)
    (m : ℕ) :
    (bridgeG A hA m).hom ≫ (contCohomologyForgottenIso A hA m).inv
      = (forgottenContCohomologyObjIso m A).inv := by
  -- `bridgeG.hom = α.inv ≫ e.hom` with `e` the mapped model iso
  -- `homologyFunctor.mapIso (homogInhomogCochainIso A hA)`, and
  -- `contCohomologyForgottenIso.inv = e.inv`: the `e.hom ≫ e.inv` tail cancels, leaving
  -- the `forgetHomologyNatIso` component, which is `forgottenContCohomologyObjIso.inv`.
  rw [Iso.comp_inv_eq, bridgeG_hom]
  rfl

-- Upstream seam (the `simp only [Iso.trans_hom, eqToIso.hom, …]` cast cancellation across
-- Mathlib's `groupCohomology` ≡ `homologyFunctor.obj`); see dashboard/annotations.json key
-- `ContinuousCohomology.TatePosLayerCoproj::backward.isDefEq.respectTransparency.types=false::`
-- `tateProfiniteι_comp_forgottenContIso`.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Layer coprojection = continuous inflation.** For a discrete `A : Rep k G`,
`n ≥ 1`, and open normal `U ⊴ G`, the inflation-colimit coprojection into the
forgotten-continuous cohomology endpoint equals the continuous inflation
`continuousInf (discreteModel A) n.toNat U` conjugated by `layerContAgreementIso` on the source
and `forgottenContCohomologyObjIso` on the target. -/
-- blueprint.tex profinite-cohom:colim (per-layer coprojection = continuous inflation)
theorem tateProfiniteι_comp_forgottenContIso (A : Rep.{u} k G) (hA : IsDiscrete A)
    (n : ℤ) (hn : 1 ≤ n) (hn0 : ¬ n ≤ 0) (U : OpenNormalSubgroup G) :
    tateProfiniteι A n hn0 U ≫ (tateProfiniteForgottenContIso A hA n hn).hom
      = (layerContAgreementIso A U n.toNat).inv ≫
          (forgetTopModuleCat k).map (continuousInf (discreteModel A) n.toNat (U : Subgroup G)) ≫
          (forgottenContCohomologyObjIso n.toNat A).inv := by
  -- Step 1: peel the coprojection into the finite-layer homology cocone leg.
  have hcoproj : tateProfiniteι A n hn0 U ≫ (tateProfiniteContCohomologyIso A hA n hn).hom
      = (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n.toNat).map
          (contCochainInflation (M := A) U) := by
    rw [tateProfiniteι, tateProfiniteContCohomologyIso]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    -- The colimit leg law, stated explicitly (defeq bridge: `finiteLayerSystem` vs the
    -- composite cochain-system ⋙ homology underlying the cocone).
    have leg : colimit.ι (finiteLayerSystem A n.toNat) (Opposite.op U) ≫
        ((colimit.isColimit (finiteLayerSystem A n.toNat)).coconePointUniqueUpToIso
          (isColimit_homology_finiteLayerCochainCocone A hA n.toNat).some).hom
        = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n.toNat).mapCocone
            (finiteLayerCochainCocone A)).ι.app (Opposite.op U) :=
      colimit.comp_coconePointUniqueUpToIso_hom _ (Opposite.op U)
    -- `erw`: `rw [leg]` fails, target not type-correct at `.implicit` (cocone over
    -- `finiteLayerCochainSystem ⋙ homologyFunctor` vs `finiteLayerSystem`; upstream
    -- `groupCohomology`). Annotation key `…::erw=::tateProfiniteι_comp_forgottenContIso`.
    erw [leg]
    simp only [Functor.mapCocone_ι_app, finiteLayerCochainCocone_ι_app, Opposite.unop_op]
  -- Step 2: rewrite the endpoint iso and plug in the coprojection peel.
  rw [tateProfiniteForgottenContIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hcoproj]
  -- Step 3: the leg square `bridgeU_comp_contCochainInflation`, stated in the
  -- `layerContAgreementIso` vocabulary (defeq: `layerContAgreementIso A U m = bridgeU A U m`).
  have hleg : (layerContAgreementIso A U n.toNat).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n.toNat).map
          (contCochainInflation (M := A) U)
      = (forgetTopModuleCat k).map (continuousInf (discreteModel A) n.toNat (U : Subgroup G)) ≫
          (bridgeG A hA n.toNat).hom :=
    bridgeU_comp_contCochainInflation A hA U n.toNat
  -- Move the source agreement iso to the left via `Iso.eq_inv_comp`, then fire the leg square
  -- and the whole-group iso reconciliation.
  rw [Iso.eq_inv_comp, ← Category.assoc]
  -- `erw`: `rw [hleg]` fails, middle objects `contCohomology`/`groupCohomology` vs
  -- `homologyFunctor.obj` (upstream). Annotation key `…::erw=::…forgottenContIso::1`.
  erw [hleg]
  rw [Category.assoc, bridgeG_comp_contCohomologyForgottenIso_inv]

end ContinuousCohomology
