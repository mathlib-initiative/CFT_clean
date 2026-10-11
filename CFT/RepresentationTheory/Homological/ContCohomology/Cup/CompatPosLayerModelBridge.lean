/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeComparison

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CtsDeltaWholeGroup

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosLayerCoproj


/-!
# Reusable model bridge: descended-cochain layer class ↔ whole continuous class
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-2-2-2`)

This module states the **class-level bridge** between the
`completeStandardComplex`/`homCochainComplex` layer model (in which the
connecting cochain `a_conn` of the route-(1) assembly lives) and the
inhomogeneous continuous-cochain model (in which the whole-group class of a
`W`-continuous cocycle `x` lives).  It is standalone — it depends only on a
`W`-continuous cocycle `x` of a discrete `A`, **not** on the stage-1/stage-2
assembly.

## The bridge

For a discrete `A : Rep ℤ G` (`G` profinite, universe 0), a native degree `n ≥ 1`
(`NeZero n`), an open normal `W`, and a `W`-continuous cochain
`x : contCochainSubmodule A n` that is a continuous cocycle (`hxv`), the positive
coprojection `tateProfiniteι` of the **layer group-cohomology class of the
descended cochain** `descendContCochainMorphism A W n x` equals the **whole-group
continuous cohomology class** of `x`.

The LHS is spelled in the well-typed direction flagged in the stage-2b notes:
`deflLayerClass` produces a `tateCohomology`-model class, which is transported to
the `groupCohomology`-model expected by `tateProfiniteι` via
`tateCohomologyIsoGroupCohomology`.

## Proof route (`profinite-cohom:colim` / `profinite-cup:cts-delta`)

* `tateProfiniteι_comp_forgottenContIso` (`TatePosLayerCoproj.lean`) identifies
  the positive coprojection with Mathlib continuous inflation `continuousInf`.
* The residual **descend ↔ continuousInf cochain-model comparison**: the layer
  homology class of `descendContCochainMorphism A W n x` corresponds, under the
  bar↔standard / `inhomogeneousCochainsStandardHomIso` model isos and
  `layerContAgreementIso`/`forgottenContCohomologyObjIso`, to `continuousInf`
  applied to the layer class of `x`, and the whole-group class of `x` is
  `continuousInf` of that layer class because `x` is `W`-continuous.

The proof (task `…-2-2-2-2`) rewrites the coprojection through
`tateProfiniteι_comp_forgottenContIso` (`TatePosLayerCoproj.lean`) and the
composite model iso `tateProfiniteForgottenContIso = tateProfiniteContCohomologyIso
≪≫ (contCohomologyForgottenIso).symm`, cancels `contCohomologyForgottenIso` off
the endpoint via `bridgeG_comp_contCohomologyForgottenIso_inv` to obtain the
morphism identity
`tateProfiniteι ≫ tateProfiniteContCohomologyIso.hom = bridgeU⁻¹ ≫ continuousInf ≫
bridgeG`, then feeds in bridge (a)
(`bridgeG_continuousInf_bridgeU_inv_deflLayerClass_descendContCochain`, task
`…-2-2-2-1`) and cancels the whole-group endpoint iso.  `[T2Space G]` is not
added to the parent: for a compact totally-disconnected topological group it is
an available instance (`profinite = compact + T2 + totally disconnected`), so the
`[T2Space G]` helpers apply via `have : T2Space G := inferInstance` without
touching downstream consumers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ContinuousCohomology groupCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`
-- GOTCHA; the finite-group instances on `H = G ⧸ W` come from
-- `W : OpenNormalSubgroup G` over compact totally-disconnected `G`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Reusable model bridge** (`profinite-cohom:colim` / `profinite-cup:cts-delta`).
For a discrete `A : Rep ℤ G`, a native degree `n ≥ 1`, an open normal `W`, and a
`W`-continuous cocycle `x : contCochainSubmodule A n`, the positive coprojection
`tateProfiniteι` of the layer group-cohomology class of the descended cochain
`descendContCochainMorphism A W n x` (transported from the `tateCohomology` model
of `deflLayerClass` to the `groupCohomology` model via
`tateCohomologyIsoGroupCohomology`) equals the whole-group continuous cohomology
class of `x` (transported by `tateProfiniteContCohomologyIso.inv`). -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta
-- (descended layer class ↔ whole continuous class)
theorem tateProfiniteι_deflLayerClass_descendContCochain
    (A : Rep ℤ G) (hd : ContinuousCohomology.IsDiscrete A)
    (n : ℕ) [NeZero n] (hpos : ¬ ((n : ℤ) ≤ 0))
    (W : OpenNormalSubgroup G)
    (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex A).d n (n + 1)) x = 0)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d (n : ℤ)
          ((n : ℤ) + 1))
        (descendContCochainMorphism A W n x hconst hfix) = 0) :
    (tateProfiniteι A (n : ℤ) hpos W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) n).hom.hom
          (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
            (descendContCochainMorphism A W n x hconst hfix) hca))
      = (tateProfiniteContCohomologyIso A hd (n : ℤ) (by exact_mod_cast NeZero.pos n)).inv.hom
          (contClass A n (n + 1) rfl x hxv) := by
  -- Length (≈ 50 lines, half of it comments and spelled-out iso types): necessary — it is pure
  -- iso bookkeeping between three landed results (`tateProfiniteι_comp_forgottenContIso`,
  -- `bridgeG_comp_contCohomologyForgottenIso_inv`, bridge (a)); the reusable morphism identity
  -- (★) could be a lemma but has no second consumer. No construction is at fault; not circular.
  -- profinite `= compact + T2 + totally disconnected`; T2 is an available instance,
  -- so the `[T2Space G]` helpers (`tateProfiniteι_comp_forgottenContIso`, bridge (a))
  -- apply without adding a hypothesis to the parent (or its downstream consumers).
  have : T2Space G := inferInstance
  have hn : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast NeZero.pos n
  -- The layer coprojection ↔ continuous-inflation helper, unfolded through the
  -- composite model iso `tateProfiniteForgottenContIso = tateProfiniteContCohomologyIso ≪≫
  -- (contCohomologyForgottenIso).symm`.
  have hhelp := tateProfiniteι_comp_forgottenContIso A hd (n : ℤ) hn hpos W
  rw [tateProfiniteForgottenContIso, Iso.trans_hom, Iso.symm_hom] at hhelp
  -- `forgottenContCohomologyObjIso⁻¹ ≫ contCohomologyForgottenIso = bridgeG` (iso bookkeeping,
  -- the post-composed form of `bridgeG_comp_contCohomologyForgottenIso_inv`).
  have hBG : (forgottenContCohomologyObjIso (n : ℤ).toNat A).inv ≫
        (contCohomologyForgottenIso A hd (n : ℤ).toNat).hom
      = (bridgeG A hd (n : ℤ).toNat).hom := by
    rw [← bridgeG_comp_contCohomologyForgottenIso_inv A hd (n : ℤ).toNat,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- The morphism identity (★): cancelling `contCohomologyForgottenIso` off `hhelp`,
  -- `tateProfiniteι ≫ tateProfiniteContCohomologyIso.hom
  --    = bridgeU⁻¹ ≫ (forget) continuousInf ≫ bridgeG` (recall
  -- `layerContAgreementIso = bridgeU`).
  have hstar : tateProfiniteι A (n : ℤ) hpos W ≫
        (tateProfiniteContCohomologyIso A hd (n : ℤ) hn).hom
      = (layerContAgreementIso A W (n : ℤ).toNat).inv ≫
          (forgetTopModuleCat ℤ).map
            (continuousInf (discreteModel A) (n : ℤ).toNat (W : Subgroup G)) ≫
          (bridgeG A hd (n : ℤ).toNat).hom := by
    have h2 := congrArg (· ≫ (contCohomologyForgottenIso A hd (n : ℤ).toNat).hom) hhelp
    simp only [Category.assoc] at h2
    rw [Iso.inv_hom_id, Category.comp_id, hBG] at h2
    exact h2
  -- Apply (★) to the transported layer class and feed in bridge (a).
  have key : (tateProfiniteContCohomologyIso A hd (n : ℤ) hn).hom.hom
      ((tateProfiniteι A (n : ℤ) hpos W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) n).hom.hom
          (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
            (descendContCochainMorphism A W n x hconst hfix) hca)))
      = contClass A n (n + 1) rfl x hxv := by
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ
      ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) n).hom.hom
            (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
              (descendContCochainMorphism A W n x hconst hfix) hca))) hstar
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Int.toNat_natCast,
      layerContAgreementIso] at h
    exact h.trans (bridgeG_continuousInf_bridgeU_inv_deflLayerClass_descendContCochain
      A hd n W x hconst hfix hxv hca)
  -- Cancel the endpoint iso to reach the stated `tateProfiniteContCohomologyIso.inv` form.
  rw [← key]
  exact (ModuleCat.inv_hom_apply _ _).symm

end ContinuousCohomology
