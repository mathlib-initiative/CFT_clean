/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeLayerModel

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeInf


/-!
# Model bridge (a): descend ↔ continuousInf cochain-representative comparison
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-2-2-2-1`)

Reusable **cochain-representative comparison** underlying the class-level bridge
`tateProfiniteι_deflLayerClass_descendContCochain`
(`CFT/ProfiniteCup/CompatPosLayerModelBridge.lean`).  It is the thin assembly of
the two independent comparison lemmas proved in the two sibling files:

* `tateCohomologyIsoGroupCohomology_deflLayerClass_descendContCochain`
  (`CompatPosLayerModelBridgeLayerModel.lean`, task `…-1-1`) — the **layer-model
  comparison** over the fixed finite quotient `G ⧸ W`: transporting
  `deflLayerClass … (descendContCochainMorphism A W n x …)` through
  `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A W) n` yields the ordinary
  inhomogeneous-cochain class `groupCohomology.π (cocyclesMk (descendContCochainValueFn …))`.
* `bridgeG_continuousInf_descendLayerClass`
  (`CompatPosLayerModelBridgeInf.lean`, task `…-1-2`) — the **inflation
  comparison** (layer ↔ whole group): `continuousInf` of the layer class of the
  descended cochain, re-identified on source/target by `bridgeU`/`bridgeG`,
  equals the whole-group continuous class `contClass A n (n+1) rfl x hxv`.

## Content

For a discrete `A : Rep ℤ G` (`G` profinite, universe 0), a native degree `n ≥ 1`
(`NeZero n`), an open normal `W`, and a `W`-continuous cocycle
`x : contCochainSubmodule A n`, the layer group-cohomology class of the descended
cochain `descendContCochainMorphism A W n x` — transported from the `tateCohomology`
model of `deflLayerClass` to the `groupCohomology` model via
`tateCohomologyIsoGroupCohomology`, moved to the honest continuous-cohomology model
by `bridgeU⁻¹` (`= layerContAgreementIso⁻¹`), pushed under continuous inflation
`(forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))`, and
re-identified on the target
by `bridgeG` — equals the whole-group continuous class `contClass A n (n+1) rfl x hxv`.

`bridgeU`/`bridgeG` are exactly the isos that `tateProfiniteι_comp_forgottenContIso`
(`TatePosLayerCoproj.lean`) presents as `layerContAgreementIso`/
`forgottenContCohomologyObjIso`, so this is the shape child (b) `…-2-2-2-2`
consumes to discharge the class-level bridge.

`[T2Space G]` is required (inherited from `bridgeU`/`layerContAgreementIso`);
profinite `= compact + T2 + totally disconnected`.

Faithful to blueprint `profinite-cohom:colim` / `profinite-cup:cts-delta`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ContinuousCohomology groupCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] in
/-- **Model bridge (a): descend ↔ continuousInf cochain-representative comparison.**

Thin assembly of the layer-model comparison (`…-1-1`) and the inflation comparison
(`…-1-2`): for a discrete `A : Rep ℤ G`, native degree `n ≥ 1`, open normal `W`, and
a `W`-continuous cocycle `x`, applying `bridgeG` to the continuous-inflation image
(`(forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))`) of the
`bridgeU⁻¹`-transport of
the `groupCohomology`-model layer class of `descendContCochainMorphism A W n x` yields
the whole-group continuous class `contClass A n (n+1) rfl x hxv`.

Reusable comparison lemma (not a restatement of the parent goal): the whole-group
coprojection `tateProfiniteι` is NOT mentioned here; the endpoint isos are the
`bridgeU`/`bridgeG` pair that child (b) reconciles with
`layerContAgreementIso`/`forgottenContCohomologyObjIso` via
`tateProfiniteι_comp_forgottenContIso`. -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta
--   (descend ↔ continuousInf cochain-representative comparison)
theorem bridgeG_continuousInf_bridgeU_inv_deflLayerClass_descendContCochain
    (A : Rep ℤ G) (hA : IsDiscrete A) (n : ℕ) [NeZero n]
    (W : OpenNormalSubgroup G) (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex A).d n (n + 1)) x = 0)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d (n : ℤ)
          ((n : ℤ) + 1))
        (descendContCochainMorphism A W n x hconst hfix) = 0) :
    (bridgeG A hA n).hom.hom
        ((forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))
          ((bridgeU A W n).inv.hom
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G))
                n).hom.hom
              (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
                (descendContCochainMorphism A W n x hconst hfix) hca))))
      = contClass A n (n + 1) rfl x hxv := by
  -- `descendContCochainValueFn` is an inhomogeneous cocycle at the finite layer.
  have hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
      (descendContCochainValueFn A W n x hfix) = 0 := by
    have h := descendContCochainValueFn_cocycle A W n x hconst hfix hxv
    have hd : ((groupCohomology.inhomogeneousCochains
          (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1)).hom
        (descendContCochainValueFn A W n x hfix) = 0 := h
    rw [groupCohomology.inhomogeneousCochains.d_def] at hd
    exact hd
  -- (a-i): rewrite the transported layer class as the ordinary cocycle class.
  rw [tateCohomologyIsoGroupCohomology_deflLayerClass_descendContCochain
    A n W x hconst hfix hca hcoc]
  -- (a-ii): the continuous-inflation image of that class is `contClass x`.
  exact bridgeG_continuousInf_descendLayerClass A hA n W x hconst hfix hxv

end ContinuousCohomology
