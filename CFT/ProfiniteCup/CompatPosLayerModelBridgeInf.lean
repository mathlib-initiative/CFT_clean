/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatPosLayerDatumBridge
import CFT.ProfiniteCup.CtsDeltaWholeGroup
import CFT.ProfiniteCup.TatePosLayerCoproj
import CFT.ProfiniteCohomology.ColimitBridge

/-!
# Model bridge (a-ii): inflation comparison (layer ↔ whole group)
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-2-2-2-1-2`)

Second of the two independent comparison lemmas underlying the reusable model
bridge `tateProfiniteι_deflLayerClass_descendContCochain`
(`CFT/ProfiniteCup/CompatPosLayerModelBridge.lean`).

For a discrete `A : Rep ℤ G` (`G` profinite, universe 0), native degree `n ≥ 1`,
open normal `W`, and a `W`-continuous cocycle `x : contCochainSubmodule A n`, the
**layer continuous cohomology class** of the descended cochain
`descendContCochainValueFn A W n x hfix` — the class of that inhomogeneous cochain
in `(inhomogeneousCochains (Rep.quotientToInvariants A W)).homology n`, transported to the honest
continuous-cohomology model
`continuousCohomology n ((relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A))`
by `bridgeU⁻¹` (`= layerContAgreementIso⁻¹`) — maps under continuous inflation
`(forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))`,
re-identified on the target by the whole-group homology bridge `bridgeG`, to the
**whole-group continuous class**
`contClass A n (n+1) rfl x hxv`.

## Proof route (`profinite-cohom:colim` / `profinite-cup:cts-delta`)

* `contCochainInflation_f_descend` (`CompatPosLayerDatumBridge.lean`) — CHAIN-level
  `((contCochainInflation W).f n) (descendContCochainValueFn …) = x`.  Passed to
  homology via `homologyπ_naturality` + `cyclesMap_i` + `i_cyclesMk`, this sends
  the layer homology class of the descended cochain to the whole-group homology
  class `contClass x`.
* `bridgeU_comp_contCochainInflation A hA W n` (`ColimitBridge.lean`) — the leg
  square identifying `homologyMap (contCochainInflation W)` (conjugated by
  `bridgeU`/`bridgeG`) with
  `(forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))`.

On the `TopRep` API neither declaration uses `[T2Space G]` (`bridgeU` no longer needs it), so it
is omitted from both; the assembly parent may still carry it.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

namespace CFT.ProfiniteCup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The descent of a `W`-continuous **cocycle** `x` is a cocycle at the finite
layer: its inhomogeneous coboundary vanishes.  Reduces to
`descendContCochainValueFn_coboundary` with the zero cochain `dz = 0` (justified
by `hxv`, which says the continuous coboundary of `x` vanishes). -/
-- blueprint.tex profinite-cup:cts-delta (descent of a cocycle is a cocycle)
theorem descendContCochainValueFn_cocycle (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex A).d n (n + 1)) x = 0) :
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.inhomogeneousCochains
          (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1))
        (descendContCochainValueFn A W n x hfix) = 0 := by
  -- `∂x = 0` at the level of the underlying cochain values (`hxv` is defeq to this).
  have hdx : ((contCochainComplex A).d n (n + 1)).hom x = 0 := hxv
  have hval0 : (((contCochainComplex A).d n (n + 1)).hom x).val = 0 := by
    rw [hdx]; rfl
  -- Use `dz = 0`: its value is `∂x`'s value (both `0`), and its descent is `0`.
  have hcob := descendContCochainValueFn_coboundary A W n x hconst hfix
    (0 : contCochainSubmodule A (n + 1))
    (by intro σ u _; rfl) (by intro σ g _; simp) hval0.symm
  have hz : ((groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1)).hom
      (descendContCochainValueFn A W n x hfix) = 0 := by
    rw [hcob]
    -- `descendContCochainValueFn A W (n+1) 0 _ = 0`.
    funext c; apply Subtype.ext; rw [descendContCochainValueFn_val]; rfl
  exact hz

-- `simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ` does not fire across the
-- `homologyFunctor.obj` / `HomologicalComplex.homology` carrier seam of the leg square
-- (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
omit [T2Space G] in
/-- **Model bridge (a-ii): inflation comparison (layer ↔ whole group).**

For a discrete `A : Rep ℤ G`, native degree `n ≥ 1`, open normal `W`, and a
`W`-continuous cocycle `x`, the **layer continuous cohomology class** of the
descended cochain `descendContCochainValueFn A W n x hfix` — its class in
`continuousCohomology n ((relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A))`
(forgotten to `ModuleCat`),
obtained by transporting the inhomogeneous-cochain homology class of the descended
cochain along `bridgeU⁻¹` (`= layerContAgreementIso⁻¹`) — maps under continuous
inflation `(forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))`,
re-identified on the target by the whole-group homology bridge `bridgeG`, to the whole-group
continuous class `contClass A n (n+1) rfl x hxv`. -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta
-- (continuousInf of the descended layer class = whole-group continuous class)
theorem bridgeG_continuousInf_descendLayerClass
    (A : Rep ℤ G) (hA : IsDiscrete A)
    (n : ℕ) [NeZero n] (W : OpenNormalSubgroup G)
    (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex A).d n (n + 1)) x = 0) :
    (bridgeG A hA n).hom.hom
        ((forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))
          ((bridgeU A W n).inv.hom
            (((groupCohomology.inhomogeneousCochains
                (Rep.quotientToInvariants A (W : Subgroup G))).homologyπ n).hom
              ((groupCohomology.inhomogeneousCochains
                  (Rep.quotientToInvariants A (W : Subgroup G))).cyclesMk
                (descendContCochainValueFn A W n x hfix) (n + 1)
                ((ComplexShape.up ℕ).next_eq' rfl)
                (descendContCochainValueFn_cocycle A W n x hconst hfix hxv)))))
      = contClass A n (n + 1) rfl x hxv := by
  -- The leg square, converted to `homologyMap` vocabulary.
  have hleg := bridgeU_comp_contCochainInflation A hA W n
  simp only [HomologicalComplex.homologyFunctor_map] at hleg
  set Km := groupCohomology.inhomogeneousCochains
    (Rep.quotientToInvariants A (W : Subgroup G)) with hKm
  set Lm := contCochainComplex A with hLm
  set inf := contCochainInflation (M := A) W with hinf
  set dv := descendContCochainValueFn A W n x hfix with hdv
  set zcyc := Km.cyclesMk dv (n + 1) ((ComplexShape.up ℕ).next_eq' rfl)
    (descendContCochainValueFn_cocycle A W n x hconst hfix hxv) with hzcyc
  -- Step 1: the leg square identifies the LHS with `homologyMap inf (π zcyc)`.
  have hcancel : (bridgeU A W n).hom.hom ((bridgeU A W n).inv.hom ((Km.homologyπ n).hom zcyc))
      = (Km.homologyπ n).hom zcyc := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hLHS : (bridgeG A hA n).hom.hom
      ((forgetTopModuleCat ℤ).map (continuousInf (discreteModel A) n (W : Subgroup G))
        ((bridgeU A W n).inv.hom ((Km.homologyπ n).hom zcyc)))
      = (HomologicalComplex.homologyMap inf n).hom ((Km.homologyπ n).hom zcyc) := by
    have happ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hleg)
      ((bridgeU A W n).inv.hom ((Km.homologyπ n).hom zcyc))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
    rw [hcancel] at happ
    exact happ.symm
  rw [hLHS]
  -- Step 2: `homologyπ`-naturality + `cyclesMap` on `cyclesMk` gives `contClass x`.
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  rw [contClass, ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]
  congr 1
  -- `cyclesMap inf n` sends the layer cycle to the whole-group cycle of `x`.
  apply (ModuleCat.mono_iff_injective (Lm.iCycles n)).1 inferInstance
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  have hKi : (Km.iCycles n).hom zcyc = dv :=
    Km.i_cyclesMk dv (n + 1) ((ComplexShape.up ℕ).next_eq' rfl)
      (descendContCochainValueFn_cocycle A W n x hconst hfix hxv)
  have hLi : (Lm.iCycles n).hom
      (Lm.cyclesMk x (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) hxv) = x :=
    Lm.i_cyclesMk x (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) hxv
  rw [hKi, hLi]
  exact contCochainInflation_f_descend A W n x hconst hfix

end CFT.ProfiniteCup
