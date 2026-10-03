/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage2Pass
import CFT.ProfiniteCup.CompatPosLayerDatumBridge
import CFT.ProfiniteCohomology.LayerAgreement

/-!
# Model bridge (a-i): layer-model comparison over the fixed finite quotient `G ⧸ W`
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-2-2-2-1-1`)

First of the two independent comparison lemmas underlying the reusable model
bridge `tateProfiniteι_deflLayerClass_descendContCochain`
(`CompatPosLayerModelBridge.lean`).

## Content

For a discrete `A : Rep ℤ G`, a native degree `n ≥ 1` (`NeZero n`), an open
normal `W`, and a `W`-continuous cocycle `x`, this module identifies — over the
**fixed finite quotient** `H = G ⧸ W`, with no inflation to the whole group — the
`groupCohomology (Rep.quotientToInvariants A W) n` class produced by

  `(tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A W) n).hom.hom
     (deflLayerClass (Rep.quotientToInvariants A W) n (descendContCochainMorphism A W n x …) hca)`

with the **inhomogeneous-cochain cohomology class** of the descended value
function `descendContCochainValueFn A W n x hfix` — i.e. the class in
`groupCohomology (Rep.quotientToInvariants A W) n
  = (inhomogeneousCochains (Rep.quotientToInvariants A W)).homology n`
represented by that cochain as an inhomogeneous cocycle
(`groupCohomology.π ∘ groupCohomology.cocyclesMk`).

This is the "cleanest intermediate formulation" of the (a-i) layer-model
comparison requested by the task: the target `groupCohomology (Rep.quotientToInvariants A W) n`
is exactly the codomain of `layerContAgreementIso A W n` (which is definitionally
`(inhomogeneousCochains (Rep.quotientToInvariants A W)).homology n`), so the class produced here
is the value that `layerContAgreementIso A W n` transports the layer continuous
class of `descendContCochainValueFn` to.  Keeping the comparison in the
inhomogeneous-cochain model (rather than routing explicitly through
`continuousCohomology`) avoids the awkward construction of a continuous class
from an inhomogeneous cochain and isolates the genuine content — the
`deflLayerClass`/`tateCohomology` model ↔ inhomogeneous-cochain model
identification.

## Proof

Two clean steps, both purely over the finite quotient `H = G ⧸ W`:

1. `descendContCochainMorphism A W n x
   = (diagonalHomEquiv ℤ H n (Rep.quotientToInvariants A W)).symm
   (descendContCochainValueFn A W n x hfix)` — the descent morphism *is* the
   standard-resolution cochain representing the descended value function, because
   the bar↔standard transport `barComplex.isoStandardComplex` / `freeLiftLEquiv`
   used to build `descendContCochainMorphism` is exactly the nonnegative-degree
   comparison-chain component identified with `diagonalHomEquiv.symm`
   (`tateComplexIsoLinearYoneda_hom_f_ofNat`).

2. Feeding this into `tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateCocycleClass`
   turns `deflLayerClass …` into `tateCocycleClass (Rep.quotientToInvariants A W) n
   (descendContCochainValueFn …) hcoc`, whose definition unfolds — after applying
   `tateCohomologyIsoGroupCohomology _ n .hom` (cancelling the `.inv` inside
   `tateCocycleClass`) — to `groupCohomology.π ∘ groupCohomology.cocyclesMk`.

Faithful to blueprint `profinite-cohom:colim` / `profinite-cup:cts-delta`.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

namespace CFT.ProfiniteCup

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`
-- GOTCHA; the finite-group instances on `H = G ⧸ W` come from
-- `W : OpenNormalSubgroup G` over compact totally-disconnected `G`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The descent morphism is the standard-resolution cochain of the descended
value function.**  `descendContCochainMorphism A W n x` — built from the bar↔standard
transport `barComplex.isoStandardComplex` of the free-module lift of
`descendContCochainValueFn A W n x hfix` — equals
`(diagonalHomEquiv ℤ (G ⧸ W) n (Rep.quotientToInvariants A W)).symm
(descendContCochainValueFn …)`.

This is the degree-`n` action of the nonnegative-degree comparison chain
(`tateComplexIsoLinearYoneda_hom_f_ofNat`) matched with `Rep.diagonalHomEquiv`. -/
-- blueprint.tex profinite-cup:cts-delta (descent = standard-resolution cochain rep)
theorem descendContCochainMorphism_eq_diagonalHomEquiv_symm (A : Rep ℤ G)
    (W : OpenNormalSubgroup G) (n : ℕ) (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ) :
    descendContCochainMorphism A W n x hconst hfix
      = (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) n
          (Rep.quotientToInvariants A (W : Subgroup G))).symm
          (descendContCochainValueFn A W n x hfix) := by
  rw [descendContCochainMorphism_eq]
  -- The goal is `isoStandardComplex.inv.f n ≫ freeLiftLEquiv.symm v = diagonalHomEquiv.symm v`.
  -- Recognise the LHS as the degree-`n` action of the comparison chain, then match
  -- it with `diagonalHomEquiv.symm` via the (public) unfolding lemma.
  rw [← CFT.Cup.tateComplexIsoLinearYoneda_hom_f_ofNat
    (Rep.quotientToInvariants A (W : Subgroup G)) n
    (descendContCochainValueFn A W n x hfix)]
  rw [CFT.Cup.tateComplexIsoLinearYoneda_hom_f_ofNat, Rep.barComplex.isoStandardComplex]
  simp only [Rep.diagonalHomEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    CategoryTheory.Linear.homCongr_symm_apply, Iso.refl_inv, Category.comp_id]
  rfl

-- BUMP: `rw [deflLayerClass]` (`Failed to rewrite using equation theorems`) across the
-- `homCochainComplex` `linearYonedaObj` carrier seam (BUMP.md A.1 translation 5).
omit [TotallyDisconnectedSpace G] in
/-- **Model bridge (a-i): layer-model comparison over the fixed finite quotient.**

For a discrete `A : Rep ℤ G`, a native degree `n ≥ 1` (`NeZero n`), an open normal
`W`, and a `W`-continuous cocycle `x` (with the standard side-conditions
`hconst`, `hfix`), the `groupCohomology (Rep.quotientToInvariants A W) n` class obtained by
transporting `deflLayerClass … (descendContCochainMorphism A W n x …)` through
`tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A W) n` equals the inhomogeneous-cochain
cohomology class (`groupCohomology.π ∘ groupCohomology.cocyclesMk`) of the descended
value function `descendContCochainValueFn A W n x hfix`.

Pure model bookkeeping over the finite quotient `G ⧸ W`: no inflation to the whole
group.  The target `groupCohomology (Rep.quotientToInvariants A W) n` is exactly the codomain of
`layerContAgreementIso A W n`, so this is the value that isomorphism transports the
layer continuous class of `descendContCochainValueFn` to. -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta (layer-model comparison a-i)
theorem tateCohomologyIsoGroupCohomology_deflLayerClass_descendContCochain
    (A : Rep ℤ G) (n : ℕ) [NeZero n] (W : OpenNormalSubgroup G)
    (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d
          (n : ℤ) ((n : ℤ) + 1))
        (descendContCochainMorphism A W n x hconst hfix) = 0)
    (hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
        (descendContCochainValueFn A W n x hfix) = 0) :
    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) n).hom.hom
        (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
          (descendContCochainMorphism A W n x hconst hfix) hca)
      = (groupCohomology.π (Rep.quotientToInvariants A (W : Subgroup G)) n).hom
          (groupCohomology.cocyclesMk (descendContCochainValueFn A W n x hfix) hcoc) := by
  -- Step 1: `deflLayerClass …` is the Tate cocycle class of the descended value function.
  have hdefl : deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
        (descendContCochainMorphism A W n x hconst hfix) hca
      = tateCocycleClass (Rep.quotientToInvariants A (W : Subgroup G)) n
          (descendContCochainValueFn A W n x hfix) hcoc := by
    refine CFT.Cup.tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateCocycleClass
      (Rep.quotientToInvariants A (W : Subgroup G)) n _ (descendContCochainValueFn A W n x hfix)
      hcoc ?_
    -- `iCycles (cyclesMk u …) = u`, stated in `.hom` form (avoids the `standardComplex.X n`
    -- ↔ `completeStandardComplex.X ↑n` coercion by binding `u` at the `homCochainComplex` type).
    have key :
        ∀ (u : (CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).X (n : ℤ))
        (hu : (forget₂ (ModuleCat ℤ) Ab).map
          ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d
            (n : ℤ) ((n : ℤ) + 1)) u = 0),
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).iCycles
            (n : ℤ)).hom
          ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).cyclesMk u
            ((n : ℤ) + 1) (by simp) hu) = u :=
      fun u hu =>
        (CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).i_cyclesMk
          u ((n : ℤ) + 1) (by simp) hu
    exact (key _ hca).trans
      (descendContCochainMorphism_eq_diagonalHomEquiv_symm A W n x hconst hfix)
  -- Step 2: apply `tateCohomologyIsoGroupCohomology.hom`, cancelling the `.inv` inside
  -- `tateCocycleClass`.
  rw [hdefl, tateCocycleClass]
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-! ## Model bridge (a-i), transported-by-`layerContAgreementIso` form.

The genuine content: a layer continuous cohomology class built DIRECTLY from the
continuous cochain `descendContCochainValueFn`, and the bridgeU-representative fact
that `layerContAgreementIso` (`= bridgeU`) sends it to the ordinary
inhomogeneous-cochain class `π (cocyclesMk v)`. -/

/-- **Homology naturality on a `cyclesMk` representative.**  For a chain map `φ : K ⟶ L`
of `ModuleCat ℤ`-cochain complexes, the degree-`i` homology functor sends the class
`homologyπ (cyclesMk w)` of a cocycle `w` to the class of the pushed-forward cocycle
`φ.f i w`.  This is the element-level form of `homologyπ_naturality` combined with the
`iCycles`-mono characterisation of `cyclesMk`. -/
private theorem homologyMap_homologyπ_cyclesMk
    {K L : CochainComplex (ModuleCat ℤ) ℕ} (φ : K ⟶ L) (i j : ℕ)
    (hj : (ComplexShape.up ℕ).next i = j) (w : K.X i)
    (hw : (K.d i j).hom w = 0)
    (w' : L.X i) (hww' : (φ.f i).hom w = w')
    (hw' : (L.d i j).hom w' = 0) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) i).map φ).hom
        ((K.homologyπ i).hom (K.cyclesMk w j hj hw))
      = (L.homologyπ i).hom (L.cyclesMk w' j hj hw') := by
  subst hww'
  have hiK : (K.iCycles i).hom (K.cyclesMk w j hj hw) = w := K.i_cyclesMk w j hj hw
  have hiL : (L.iCycles i).hom (L.cyclesMk ((φ.f i).hom w) j hj hw') = (φ.f i).hom w :=
    L.i_cyclesMk _ j hj hw'
  have hcyc : (HomologicalComplex.cyclesMap φ i).hom (K.cyclesMk w j hj hw)
      = L.cyclesMk ((φ.f i).hom w) j hj hw' := by
    apply (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance
    have hmap := congrArg
      (fun m : K.cycles i ⟶ L.X i => m.hom (K.cyclesMk w j hj hw))
      (HomologicalComplex.cyclesMap_i φ i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hmap
    change (L.iCycles i).hom ((HomologicalComplex.cyclesMap φ i).hom (K.cyclesMk w j hj hw)) = _
    rw [hmap, hiK, hiL]
  change (HomologicalComplex.homologyMap φ i).hom
      ((K.homologyπ i).hom (K.cyclesMk w j hj hw)) = _
  have hn := congrArg (fun m : K.cycles i ⟶ L.homology i => m.hom (K.cyclesMk w j hj hw))
    (HomologicalComplex.homologyπ_naturality φ i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  rw [hn, hcyc]

omit [TotallyDisconnectedSpace G] in
/-- **The forgotten-cochain cocycle underlying `descendContLayerContClass`.**

The transport `w = Φ⁻¹ v` of the descended value function `v` through the layer
chain iso `Φ = fixedLayerHomogInhomogCochainIso ≪≫ finiteLayerContCochainIso` is a
cocycle in the forgotten homogeneous continuous cochain complex, because `v` is a
cocycle (`hcoc`) and `Φ⁻¹` is a chain map. -/
private theorem descendContForgotten_cocycle (A : Rep ℤ G) (n : ℕ) [T2Space G]
    (W : OpenNormalSubgroup G) (x : contCochainSubmodule A n)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
        (descendContCochainValueFn A W n x hfix) = 0) :
    (((forgetCochainComplex ℤ).obj
          (TopRep.homogeneousCochains
            ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).d
              n (n + 1)).hom
        (((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n).hom
          (descendContCochainValueFn A W n x hfix)) = 0 := by
  set Φ := fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W with hΦdef
  have hcomm := congrArg (fun m => m.hom (descendContCochainValueFn A W n x hfix))
    (Φ.inv.comm n (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [hcomm]
  have hv : ((groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1)).hom
      (descendContCochainValueFn A W n x hfix) = 0 := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact hcoc
  rw [hv, map_zero]

/-- **The layer continuous cohomology class of the descended value function.**

Built DIRECTLY from the continuous cochain `descendContCochainValueFn A W n x hfix`:
transport it through `Φ⁻¹` (`Φ = fixedLayerHomogInhomogCochainIso ≪≫
finiteLayerContCochainIso`) to a cocycle `w` of the forgotten homogeneous continuous
cochain complex, take its homology class `homologyπ (cyclesMk w)`, and move it into
`(forgetTopModuleCat ℤ).obj
(continuousCohomology n ((relInvariantsFunctor ℤ W).obj (discreteModel A)))`
via `forgetHomologyNatIso`.  This is NOT the circular
`(layerContAgreementIso A W n).inv (π (cocyclesMk v))`; the correspondence with the
ordinary class is proved genuinely in
`layerContAgreementIso_hom_descendContLayerContClass`. -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta
--   (layer continuous class of the descended value function over `G ⧸ W`)
noncomputable def descendContLayerContClass (A : Rep ℤ G) (n : ℕ) [NeZero n] [T2Space G]
    (W : OpenNormalSubgroup G) (x : contCochainSubmodule A n)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
        (descendContCochainValueFn A W n x hfix) = 0) :
    (forgetTopModuleCat ℤ).obj
      (continuousCohomology n
        ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A))) :=
  ((forgetHomologyNatIso n).app
      (TopRep.homogeneousCochains
            ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).hom.hom
    ((((forgetCochainComplex ℤ).obj
        (TopRep.homogeneousCochains
            ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).homologyπ
              n).hom
      ((((forgetCochainComplex ℤ).obj
          (TopRep.homogeneousCochains
            ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).cyclesMk
        (((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n).hom
          (descendContCochainValueFn A W n x hfix))
        (n + 1) (by simp)
        (descendContForgotten_cocycle A n W x hfix hcoc))))

-- BUMP: A.1 `rw [← LinearMap.comp_apply]` miss on `set`-bound `forgetHomologyNatIso` components.
-- `rw [← LinearMap.comp_apply]` misses the `set`-bound `forgetHomologyNatIso` components across the
-- `(homologyFunctor ⋙ forgetTopModuleCat).obj` / `continuousCohomology` spelling (BUMP.md A.1); the
-- `.types` flag is load-bearing. Without it every proof found (`change`, or `ModuleCat.comp_apply`
-- split by unification) makes seamcheck's strict check exhaust its heartbeat budget.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **bridgeU-representative fact (a-i).**

The finite-layer agreement isomorphism `layerContAgreementIso A W n` (`= bridgeU A W n`)
sends the genuine layer continuous class `descendContLayerContClass` of the descended
value function to the ordinary inhomogeneous-cochain cohomology class
`groupCohomology.π (cocyclesMk v)`.  This is the substantive content: it pins the
cochain-level behaviour of `bridgeU` on the transported cocycle. -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta (bridgeU representative fact)
theorem layerContAgreementIso_hom_descendContLayerContClass (A : Rep ℤ G) (n : ℕ) [NeZero n]
    [T2Space G] (W : OpenNormalSubgroup G) (x : contCochainSubmodule A n)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
        (descendContCochainValueFn A W n x hfix) = 0) :
    (layerContAgreementIso A W n).hom.hom (descendContLayerContClass A n W x hfix hcoc)
      = (groupCohomology.π (Rep.quotientToInvariants A (W : Subgroup G)) n).hom
          (groupCohomology.cocyclesMk (descendContCochainValueFn A W n x hfix) hcoc) := by
  -- `Φ.hom.f n ∘ Φ.inv.f n = id` at the value function
  -- (`Φ = fixedLayerHomogInhomogCochainIso ≪≫ finiteLayerContCochainIso`).
  have hid : (fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n
        ≫ (fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).hom.f n
      = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  have hΦ : ((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).hom.f n).hom
        (((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n).hom
          (descendContCochainValueFn A W n x hfix))
      = descendContCochainValueFn A W n x hfix := by
    have h := congrArg (fun m => m.hom (descendContCochainValueFn A W n x hfix)) hid
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  -- `v` is an inhomogeneous cocycle.
  have hv : ((groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1)).hom
        (descendContCochainValueFn A W n x hfix) = 0 := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact hcoc
  have key := homologyMap_homologyπ_cyclesMk
    ((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).hom) n (n + 1)
    (by simp)
    (((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n).hom
      (descendContCochainValueFn A W n x hfix))
    (descendContForgotten_cocycle A n W x hfix hcoc)
    (descendContCochainValueFn A W n x hfix) hΦ hv
  rw [layerContAgreementIso, descendContLayerContClass, bridgeU]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  set F := (forgetHomologyNatIso n).app
    (TopRep.homogeneousCochains
      ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A))) with hF
  set M := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).map
    ((fixedLayerHomogInhomogCochainIso A W).hom ≫ (finiteLayerContCochainIso A W).hom) with hM
  set cF := (((forgetCochainComplex ℤ).obj
      (TopRep.homogeneousCochains
        ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).homologyπ
          n).hom
      ((((forgetCochainComplex ℤ).obj
        (TopRep.homogeneousCochains
          ((TopRep.relInvariantsFunctor ℤ (W : Subgroup G)).obj (discreteModel A)))).cyclesMk
        (((fixedLayerHomogInhomogCochainIso A W ≪≫ finiteLayerContCochainIso A W).inv.f n).hom
          (descendContCochainValueFn A W n x hfix)) (n + 1) (by simp)
        (descendContForgotten_cocycle A n W x hfix hcoc))) with hcF
  -- Cancel the `F.inv ∘ F.hom` round-trip left by `bridgeU`'s forgetful bridge.
  have hFY : F.inv.hom (F.hom.hom cF) = cF := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id]
    simp
  change M.hom (F.inv.hom (F.hom.hom cF)) = _
  rw [hFY]
  exact key

omit [TotallyDisconnectedSpace G] in
/-- **Model bridge (a-i), transported-by-`layerContAgreementIso` form.**

The `groupCohomology (Rep.quotientToInvariants A W) n` class obtained from `deflLayerClass …
(descendContCochainMorphism A W n x …)` via `tateCohomologyIsoGroupCohomology` equals
the image, under `layerContAgreementIso A W n`, of the genuine layer continuous class
`descendContLayerContClass A n W x hfix hcoc`.

This is the exact shape demanded by the (a-i) deliverable.  It is a genuine
composition of the landed model-identification substance
`tateCohomologyIsoGroupCohomology_deflLayerClass_descendContCochain` with the
bridgeU-representative fact `layerContAgreementIso_hom_descendContLayerContClass`
(NOT `Iso.inv_hom_id` off a circular definition). -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:cts-delta (layer-model comparison a-i)
theorem tateCohomologyIsoGroupCohomology_deflLayerClass_eq_layerContAgreementIso
    (A : Rep ℤ G) (n : ℕ) [NeZero n] [T2Space G] (W : OpenNormalSubgroup G)
    (x : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d
          (n : ℤ) ((n : ℤ) + 1))
        (descendContCochainMorphism A W n x hconst hfix) = 0)
    (hcoc : inhomogeneousCochains.d (Rep.quotientToInvariants A (W : Subgroup G)) n
        (descendContCochainValueFn A W n x hfix) = 0) :
    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) n).hom.hom
        (deflLayerClass (Rep.quotientToInvariants A (W : Subgroup G)) (n : ℤ)
          (descendContCochainMorphism A W n x hconst hfix) hca)
      = (layerContAgreementIso A W n).hom.hom
          (descendContLayerContClass A n W x hfix hcoc) := by
  rw [tateCohomologyIsoGroupCohomology_deflLayerClass_descendContCochain
    A n W x hconst hfix hca hcoc,
    layerContAgreementIso_hom_descendContLayerContClass A n W x hfix hcoc]

end CFT.ProfiniteCup
