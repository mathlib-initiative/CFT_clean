/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationLayerPreservation

/-!
# Direct degree-0 cocycle map `deflZeroCyclesMap : Z⁰_V → Z⁰_U`

At degree `0` there is no natural full term map
`(tateComplex (coeffM V)).X 0 ⟶ (tateComplex (coeffM U)).X 0` that is
identity-on-`Hom^G` (a retraction `Hom^V → Hom^U` fixing `Hom^G` does not exist
naturally). So instead of a full `deflZeroTermMap`, we build the deflation map
*directly on the degree-0 cocycles* `Z⁰ = finiteLayerCycles`, using the
identification `Z⁰ ≅ (coeffM M).ρ.invariants` supplied by the Foundations seam
iso `tateCyclesIsoZero` together with the concrete cycles model
`ShortComplex.moduleCatCyclesIso`, and transporting the identity-on-`Hom^G`
invariants map `deflZeroInvMap` across it.

* `deflZeroCyclesEquivIso` — `Z⁰_M ≅ (coeffM M)ᴳ` as a `ModuleCat` iso.
* `deflZeroCyclesMap` — the degree-0 cocycle deflation `Z⁰_V → Z⁰_U`.
* `deflZeroCyclesEquivIso_deflZeroCyclesMap` — the intertwining characterisation:
  under the invariants identification `deflZeroCyclesMap` *is* `deflZeroInvMap`
  (which is the identity on `Hom^G` by `deflZeroInvMap_coe`).
* `deflZeroCyclesMap_mapsTo_boundaries` — boundary preservation `B⁰_V → B⁰_U`
  (proof deferred to `dual-3-2-2-2-2-3-1-1-1`).

Faithful to blueprint `profinite-cohom:deflation` (ii): identity-on-`Hom^G`.
-/

open CategoryTheory CFT.ProfiniteCohomology

namespace CFT.Duality

/-- Module-local `Fintype` from `Finite` (replaces the source's blanket
`attribute [local instance] Fintype.ofFinite`, which PORT_STANDARD.md rule 1 forbids;
same idiom as `CFT/Duality/DeflationLayerPreservation.lean`). -/
private noncomputable local instance instFintypeOfFiniteDeflationZeroCyclesMap (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  {V U : OpenNormalSubgroup G}

/-- Local alias for the degree-0 coefficient representation `Hom(A,C)^M`. -/
private noncomputable abbrev coeffM (M : OpenNormalSubgroup G) : Rep ℤ (G ⧸ (M : Subgroup G)) :=
  Rep.quotientToInvariants (homRep A C) (M : Subgroup G)

/-- **Cocycle/invariants identification at degree `0`.** The degree-0 concrete
cocycles `Z⁰_M = finiteLayerCycles A C M 0 = ker (sc.g.hom)` are identified with
the invariants `(coeffM M)ᴳ` by composing the concrete cycles model
`ShortComplex.moduleCatCyclesIso` (relating `sc.cycles` with `ker sc.g.hom`) with
the Foundations degree-0 cycles seam iso `tateCyclesIsoZero`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 cocycles ≅ Hom^G
@[implicit_reducible]
noncomputable def deflZeroCyclesEquivIso (M : OpenNormalSubgroup G) :=
  (ShortComplex.moduleCatCyclesIso (finiteLayerSc A C M 0)).symm ≪≫
    CFT.Foundations.tateCyclesIsoZero (coeffM A C M)

/-- **Direct degree-0 cocycle deflation `Z⁰_V → Z⁰_U`**
(`dual-3-2-2-2-2-3-1-1`, blueprint.tex `profinite-cohom:deflation` (ii)). The
cocycle-level transport of the identity-on-`Hom^G` invariants map
`deflZeroInvMap A C hVU` across the cocycle/invariants identification
`deflZeroCyclesEquivIso`. On underlying `Hom^G` vectors this is the identity
(via `deflZeroInvMap_coe`), NOT a transfer/norm map. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 cocycle deflation map
noncomputable def deflZeroCyclesMap (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      ↥(finiteLayerCycles A C V 0) ↥(finiteLayerCycles A C U 0) _ _
      (finiteLayerCycles A C V 0).module (finiteLayerCycles A C U 0).module :=
  letI := (coeffM A C V).hV2
  letI := (coeffM A C U).hV2
  letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  letI : Module ℤ ↥(finiteLayerCycles A C V 0) := (finiteLayerCycles A C V 0).module
  letI : Module ℤ ↥(finiteLayerCycles A C U 0) := (finiteLayerCycles A C U 0).module
  ((deflZeroCyclesEquivIso A C V).hom ≫
    ModuleCat.ofHom (deflZeroInvMap A C hVU) ≫
    (deflZeroCyclesEquivIso A C U).inv).hom

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- Pointwise value of `deflZeroCyclesMap`: `deflZeroInvMap` transported across the
cocycle/invariants identification `deflZeroCyclesEquivIso` (the API consumers rewrite with
instead of unfolding the definition). -/
theorem deflZeroCyclesMap_apply (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : ↥(finiteLayerCycles A C V 0)) :
    deflZeroCyclesMap A C hVU x
      = (deflZeroCyclesEquivIso A C U).inv.hom
          (deflZeroInvMap A C hVU ((deflZeroCyclesEquivIso A C V).hom.hom x)) :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Intertwining characterisation.** Under the invariants identification
`deflZeroCyclesEquivIso`, `deflZeroCyclesMap` is exactly `deflZeroInvMap`. Combined
with `deflZeroInvMap_coe` (identity on `Hom^G`) this pins the underlying value:
`deflZeroCyclesMap` is the identity-on-`Hom^G` deflation transported to cocycles. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 cocycle deflation identity-on-Hom^G
theorem deflZeroCyclesEquivIso_deflZeroCyclesMap
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : ↥(finiteLayerCycles A C V 0)) :
    (deflZeroCyclesEquivIso A C U).hom.hom (deflZeroCyclesMap A C hVU x)
      = deflZeroInvMap A C hVU ((deflZeroCyclesEquivIso A C V).hom.hom x) := by
  rw [deflZeroCyclesMap_apply, ModuleCat.hom_inv_apply]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Subtype bridge (clean fact).** For a degree-0 cocycle `w`, the underlying
`Hom^M` vector of its image `(deflZeroCyclesEquivIso M).hom w` under the
cocycle/invariants iso is exactly the `cochainsIso₀`-image of `w.val`. This is
the morphism equation `tateCyclesIsoZero.hom ≫ subtype = iCycles 0 ≫ cochainsIso₀.hom`
(`tateCyclesIsoZero_hom_subtype`) combined with
`moduleCatCyclesIso_inv_iCycles` (`iCycles (moduleCatCyclesIso.inv w) = w.val`). -/
-- blueprint.tex profinite-cohom:deflation (ii): subtype bridge for deflZeroCyclesEquivIso
lemma deflZeroCyclesEquivIso_hom_val (M : OpenNormalSubgroup G)
    (w : ↥(finiteLayerCycles A C M 0)) :
    letI := (coeffM A C M).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C M).ρ) := Submodule.module _
    (((deflZeroCyclesEquivIso A C M).hom.hom w :
          Representation.invariants (coeffM A C M).ρ) : (coeffM A C M).V)
      = (groupCohomology.cochainsIso₀ (coeffM A C M)).hom.hom
          (w : (finiteLayerSc A C M 0).X₂) := by
  set B := coeffM A C M with hBdef
  set S := finiteLayerSc A C M 0 with hSdef
  let : Module ℤ (B.V) := B.hV2
  let : Module ℤ (Representation.invariants B.ρ) := Submodule.module _
  have h := CFT.Foundations.tateCyclesIsoZero_hom_subtype B
  -- [BUMP A.1] `rw [ModuleCat.comp_apply] at h2` no longer matches across the cycles seam;
  -- `comp_apply` is `rfl`, so state the pointwise form directly.
  have h2 : (ModuleCat.ofHom B.ρ.invariants.subtype).hom
        ((CFT.Foundations.tateCyclesIsoZero B).hom.hom (S.moduleCatCyclesIso.inv.hom w))
      = (groupCohomology.cochainsIso₀ B).hom.hom
        (((tateComplex B).iCycles 0).hom (S.moduleCatCyclesIso.inv.hom w)) :=
    congr($h (S.moduleCatCyclesIso.inv.hom w))
  have key : (HomologicalComplex.iCycles (tateComplex B) 0)
      (S.moduleCatCyclesIso.inv.hom w) = (w : S.X₂) :=
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S w
  rw [key] at h2
  exact h2

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Bridge helper: `B⁰_M ↔ N_{G/M} Hom^M` under the cocycle/invariants iso**
(`dual-3-2-2-2-2-3-1-1-1-1`). Under the degree-0 cocycle/invariants
identification `deflZeroCyclesEquivIso M`, a cocycle `z` lies in the degree-0
coboundaries `B⁰_M = range moduleCatToCycles` iff its image lies in the norm
submodule `normSubmodule (coeffM M) = range tateNormToInvariants`. Both sides
describe the image of the degree-0 Tate norm differential `d (-1) 0 = tateNorm`,
transported through the seam iso `tateCyclesIsoZero`/`cochainsIso₀`; the proof is
the `finiteLayerSc_f_eq` + `tateNorm_cochains` identification of the two ranges,
assembled through the subtype bridge `hbridge` (the invariants-value of `φ w` is
the `cochainsIso₀`-image of `w`, from `tateCyclesIsoZero_hom_subtype` and
`moduleCatCyclesIso_inv_iCycles`) and the range transport `hmapEq` (`cochainsIso₀`
carries `range tateNorm` onto `range N_G`, since `chainsIso₀` is surjective). The
ℤ-module diamond on `X₂ = (inhomogeneousCochains B).X 0` is pinned with local
`letI` instances (`B.hV2` / the cochain/chain `.isModule`). -/
-- blueprint.tex profinite-cohom:deflation (ii): B⁰ ≅ N_{G/M} under deflZeroCyclesEquivIso
-- Length (≈55 lines). Necessary: two independent range identifications (`hR`: `S.f = tateNorm`
-- through the `d (-1) 0` seam; `hmapEq`: `cochainsIso₀` carries `range tateNorm` onto `range N`)
-- plus two subtype-membership unfoldings, then a one-line assembly. Extracted: the subtype
-- bridge is now the separate lemma `deflZeroCyclesEquivIso_hom_val` (it was an inline copy).
-- `hB`/`hN` are `LinearMap.range`-of-subtype facts too specific to merit lemmas; the strategy
-- (compare ranges, transport along `cochainsIso₀`) is direct, not circular.
theorem deflZeroCyclesEquivIso_mem_normSubmodule (M : OpenNormalSubgroup G)
    (z : ↥(finiteLayerCycles A C M 0)) :
    letI := (coeffM A C M).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C M).ρ) := Submodule.module _
    (z ∈ finiteLayerBoundaries A C M 0 ↔
      (deflZeroCyclesEquivIso A C M).hom.hom z ∈ normSubmodule (coeffM A C M)) := by
  set B := coeffM A C M with hBdef
  set S := finiteLayerSc A C M 0 with hSdef
  let iBmod : Module ℤ (B.V) := B.hV2
  let iInv : Module ℤ (Representation.invariants B.ρ) := Submodule.module _
  let iCh : Module ℤ ((groupHomology.inhomogeneousChains B).X 0) :=
    ((groupHomology.inhomogeneousChains B).X 0).isModule
  let iCoch : Module ℤ ((groupCohomology.inhomogeneousCochains B).X 0) :=
    ((groupCohomology.inhomogeneousCochains B).X 0).isModule
  -- Subtype bridge: the invariants-value of `φ w` is the `cochainsIso₀`-image of `w`.
  have hbridge : ∀ w : ↥(finiteLayerCycles A C M 0),
      (((deflZeroCyclesEquivIso A C M).hom.hom w :
            Representation.invariants B.ρ) : B.V)
        = (groupCohomology.cochainsIso₀ B).toLinearEquiv (w : S.X₂) := fun w =>
    (deflZeroCyclesEquivIso_hom_val A C M w).trans
      (Iso.toLinearEquiv_apply (groupCohomology.cochainsIso₀ B) (w : S.X₂)).symm
  -- Membership in `B⁰` ↔ the underlying vector lies in `range S.f.hom`.
  have hB : ∀ w : ↥(finiteLayerCycles A C M 0),
      (w ∈ finiteLayerBoundaries A C M 0 ↔
        (w : S.X₂) ∈ LinearMap.range S.f.hom) := by
    intro w
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
  -- Membership in `normSubmodule` ↔ the underlying vector lies in `range (norm)`.
  have hN : ∀ y : Representation.invariants B.ρ,
      (y ∈ normSubmodule B ↔ (y : B.V) ∈ LinearMap.range (Representation.norm B.ρ)) := by
    intro y
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v, hv⟩; exact ⟨v, Subtype.ext hv⟩
  -- `range S.f.hom = range tateNorm.hom` (seam `d (-1) 0 = tateNorm`, at range level).
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by rw [CochainComplex.prev]; norm_num
  have hR : LinearMap.range S.f.hom = LinearMap.range B.tateNorm.hom := by
    rw [finiteLayerSc_f_eq, ← tateComplex_d_neg_one B]
    exact congrArg (fun i => LinearMap.range ((tateComplex B).d i 0).hom) hprev
  -- `cochainsIso₀` carries `range tateNorm.hom` onto `range (norm)`.
  have hmapEq : Submodule.map (groupCohomology.cochainsIso₀ B).toLinearEquiv.toLinearMap
        (LinearMap.range B.tateNorm.hom)
      = LinearMap.range (Representation.norm B.ρ) := by
    rw [← LinearMap.range_comp]
    have hcomp : (groupCohomology.cochainsIso₀ B).toLinearEquiv.toLinearMap ∘ₗ B.tateNorm.hom
        = (Representation.norm B.ρ) ∘ₗ (groupHomology.chainsIso₀ B).hom.hom := by
      have hnc := CFT.Foundations.tateNorm_cochains B
      have h2 := congrArg ModuleCat.Hom.hom hnc
      simp only [CategoryTheory.Iso.toLinearMap_toLinearEquiv]
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using h2
    rw [hcomp, LinearMap.range_comp_of_range_eq_top]
    rw [LinearMap.range_eq_top]
    exact (groupHomology.chainsIso₀ B).toLinearEquiv.surjective
  -- Assemble.
  rw [hB z, hN, hbridge z, hR, ← hmapEq, Submodule.mem_map_equiv]
  -- [BUMP A.1] `rw [LinearEquiv.symm_apply_apply]` no longer matches through the `S.X₂` carrier;
  -- instantiate with the element.
  rw [(groupCohomology.cochainsIso₀ B).toLinearEquiv.symm_apply_apply (z : S.X₂)]
  exact Iff.rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Boundary preservation** (`dual-3-2-2-2-2-3-1-1-1`, item 3 of the parent).
`deflZeroCyclesMap` maps the degree-0 coboundaries `B⁰_V` into `B⁰_U`, so that
`Submodule.mapQ (finiteLayerBoundaries A C V 0) (finiteLayerBoundaries A C U 0)
(deflZeroCyclesMap A C hVU) _` is well defined. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 cocycle deflation preserves B⁰
theorem deflZeroCyclesMap_mapsTo_boundaries
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (y : ↥(finiteLayerCycles A C V 0)) (hy : y ∈ finiteLayerBoundaries A C V 0) :
    deflZeroCyclesMap A C hVU y ∈ finiteLayerBoundaries A C U 0 := by
  let := (coeffM A C V).hV2
  let := (coeffM A C U).hV2
  let : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  -- Transport `B⁰_U` membership to `N_{G/U}` membership via the bridge helper.
  rw [deflZeroCyclesEquivIso_mem_normSubmodule A C U]
  -- The image under the invariants iso is `deflZeroInvMap` applied to the image of `y`.
  rw [deflZeroCyclesEquivIso_deflZeroCyclesMap]
  -- `y ∈ B⁰_V` gives its image in `N_{G/V}`, which `deflZeroInvMap` carries into `N_{G/U}`.
  have hyN : (deflZeroCyclesEquivIso A C V).hom.hom y ∈ normSubmodule (coeffM A C V) :=
    (deflZeroCyclesEquivIso_mem_normSubmodule A C V y).mp hy
  exact Submodule.mem_comap.mp
    (deflZeroInvMap_normSubmodule_le_comap A C hVU hyN)

-- blueprint.tex profinite-cohom:deflation (ii): degree-0 presentation compatibility
/-- **Degree-0 presentation compatibility (element form).** On a degree-`0`
cocycle `c`, the abstract homology projection `homologyπ 0` followed by the norm
presentation `tateCohomologyZeroIso.hom` equals the class (`mk`) of the
cocycle/invariants seam iso `tateCyclesIsoZero.hom` applied to `c`. This is the
core identity behind `deflZeroFinLayerToNorm_mk`; it is stated generically for a
finite group `H` so that no local `ℤ`-module diamond is introduced. -/
-- Length (≈75 lines). Necessary: `tateCohomologyZeroIso` is a four-step `≪≫` composite
-- (`homologyIsoSc'`, `homologyMapIso tateComplexScZeroIso`, `moduleCatHomologyIso`,
-- `Quotient.equiv ofEq`), and each leg needs its own `homologyπ`-naturality lemma (`hL1`–`hL3`),
-- followed by the matching cycles-level chain (`hi`, `h2`, `h3`, `hj`). No general lemma to
-- extract here: the right fix is upstream of this module — an `_apply`/`homologyπ` API lemma
-- for `CFT.ProfiniteCohomology.tateCohomologyZeroIso` in its defining module would collapse
-- this proof to the cycles-level part. Strategy is direct (leg-by-leg), not circular.
private lemma tateCohomologyZeroIso_homologyπ_apply {k H : Type u}
    [CommRing k] [Group H] [Finite H] (B : Rep k H)
    (c : ((tateComplex B).sc 0).cycles) :
    (CFT.ProfiniteCohomology.tateCohomologyZeroIso B).hom.hom
        (((tateComplex B).sc 0).homologyπ.hom c)
      = Submodule.Quotient.mk ((CFT.Foundations.tateCyclesIsoZero B).hom.hom c) := by
  set c1 := ((tateComplex B).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom.hom c with hc1
  set c2 := (ShortComplex.cyclesMap (CFT.ProfiniteCohomology.tateComplexScZeroIso B).hom).hom c1
    with hc2
  set xker := (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatCyclesIso.hom.hom c2
    with hxker
  -- Leg 1: push `homologyπ c` through `homologyIsoSc'`.
  have hL1 : ((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom.hom
        (((tateComplex B).sc 0).homologyπ.hom c)
      = ((tateComplex B).sc' (-1) 0 1).homologyπ.hom c1 := by
    have h := congrArg (fun m => m.hom c)
      (HomologicalComplex.π_homologyIsoSc'_hom (tateComplex B) (-1) 0 1 (by simp) (by simp))
    simp only [ModuleCat.hom_comp] at h
    exact h
  -- Leg 2: push `(sc').homologyπ` through `homologyMap tateComplexScZeroIso`.
  have hL2 : (ShortComplex.homologyMapIso (CFT.ProfiniteCohomology.tateComplexScZeroIso B)).hom.hom
        (((tateComplex B).sc' (-1) 0 1).homologyπ.hom c1)
      = (CFT.ProfiniteCohomology.normShortComplexZero B).homologyπ.hom c2 := by
    have h := congrArg (fun m => m.hom c1)
      (ShortComplex.homologyπ_naturality (CFT.ProfiniteCohomology.tateComplexScZeroIso B).hom)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  -- Leg 3: push `homologyπ` through `moduleCatHomologyIso`.
  have hL3 : (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatHomologyIso.hom.hom
        ((CFT.ProfiniteCohomology.normShortComplexZero B).homologyπ.hom c2)
      = (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatLeftHomologyData.π.hom xker := by
    have h := congrArg (fun m => m.hom c2)
      (ShortComplex.π_moduleCatCyclesIso_hom (CFT.ProfiniteCohomology.normShortComplexZero B))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  -- Assemble the LHS into `mk (ofEq.symm xker)`.
  have hLHS : (CFT.ProfiniteCohomology.tateCohomologyZeroIso B).hom.hom
        (((tateComplex B).sc 0).homologyπ.hom c)
      = Submodule.Quotient.mk
          ((LinearEquiv.ofEq _ _ (CFT.ProfiniteCohomology.invariants_eq_ker_d₀₁ B)).symm xker) := by
    -- [BUMP A.1] `simp only [Iso.trans_hom, …]` no longer splits the `≪≫` composite through the
    -- `homologyIsoSc'` seam; the split is definitional, so state it as a `rfl`-`have`.
    have hsplit : (CFT.ProfiniteCohomology.tateCohomologyZeroIso B).hom.hom
          (((tateComplex B).sc 0).homologyπ.hom c)
        = (Submodule.Quotient.equiv (normSubmodule B)
            (LinearMap.range (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatToCycles)
            (LinearEquiv.ofEq _ _ (CFT.ProfiniteCohomology.invariants_eq_ker_d₀₁ B))
            (CFT.ProfiniteCohomology.normSubmodule_map_ofEq B)).symm
          ((CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatHomologyIso.hom.hom
            ((ShortComplex.homologyMapIso (CFT.ProfiniteCohomology.tateComplexScZeroIso B)).hom.hom
              (((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom.hom
                (((tateComplex B).sc 0).homologyπ.hom c)))) := rfl
    rw [hsplit, hL1, hL2, hL3]
    rfl
  rw [hLHS]
  refine congrArg Submodule.Quotient.mk ?_
  apply Submodule.injective_subtype (Representation.invariants B.ρ)
  have hi := congrArg (fun m => m.hom c1)
    (ShortComplex.cyclesMap_i (CFT.ProfiniteCohomology.tateComplexScZeroIso B).hom)
  have h2 := congrArg (fun m => m.hom c)
    (CFT.Foundations.tateCyclesIsoZero_hom_subtype B)
  -- [BUMP A.1] `simp only [LinearMap.comp_apply]` no longer splits `∘ₗ` across the `sc'` cycles
  -- seam; `ModuleCat.comp_apply` is `rfl`, so state the pointwise form directly.
  have h3 : ((tateComplex B).sc' (-1) 0 1).iCycles.hom
        (((tateComplex B).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom.hom c)
      = ((tateComplex B).iCycles 0).hom c :=
    congrArg (fun m => m.hom c)
      (HomologicalComplex.cyclesIsoSc'_hom_iCycles (tateComplex B) (-1) 0 1 (by simp) (by simp))
  have hj := ShortComplex.moduleCatCyclesIso_hom_i_apply
    (CFT.ProfiniteCohomology.normShortComplexZero B) c2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hi h2
  have hlv : (Representation.invariants B.ρ).subtype
        ((LinearEquiv.ofEq _ _ (CFT.ProfiniteCohomology.invariants_eq_ker_d₀₁ B)).symm xker)
      = (CFT.ProfiniteCohomology.normShortComplexZero B).iCycles.hom c2 := by
    rw [hxker]; exact hj
  have hR : (CFT.ProfiniteCohomology.normShortComplexZero B).iCycles.hom c2
      = (groupCohomology.cochainsIso₀ B).hom.hom (((tateComplex B).iCycles 0).hom c) := by
    rw [hc2, hi, hc1, h3]
    rfl
  exact (hlv.trans hR).trans h2.symm

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Per-layer reconciliation of the two degree-0 homology presentations.**
The quotient-level iso `φ_M = tateCohomologyZeroIso.hom ∘ moduleCatHomologyIso.inv`
from the concrete finite layer `Z⁰/B⁰ = finiteLayerQuot M 0` to the norm quotient
`(coeffM M)ᴳ/N` is, on the class `mk z` of a degree-0 cocycle `z`, the class of
the cocycle/invariants identification `deflZeroCyclesEquivIso M` applied to `z`.
This is the single-layer bridge between the abstract
`moduleCatHomologyIso`/`tateCohomologyZeroIso` presentation and the concrete
`deflZeroCyclesEquivIso` one; the cross-level statement
`deflationTateZeroConcrete_eq_mapQ` follows from it by `mapQ` functoriality.
(Proof deferred to `dual-3-2-2-2-2-3-1-2-1`.) -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 homology presentation bridge
theorem deflZeroFinLayerToNorm_mk (M : OpenNormalSubgroup G)
    (z : ↥(finiteLayerCycles A C M 0)) :
    letI := (coeffM A C M).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C M).ρ) := Submodule.module _
    letI : Module ℤ ↥(finiteLayerCycles A C M 0) := (finiteLayerCycles A C M 0).module
    (CFT.ProfiniteCohomology.tateCohomologyZeroIso (coeffM A C M)).hom.hom
        ((ShortComplex.moduleCatHomologyIso (finiteLayerSc A C M 0)).inv.hom
          (Submodule.Quotient.mk z))
      = Submodule.Quotient.mk ((deflZeroCyclesEquivIso A C M).hom.hom z) := by
  let := (coeffM A C M).hV2
  let : Module ℤ (Representation.invariants (coeffM A C M).ρ) := Submodule.module _
  let : Module ℤ ↥(finiteLayerCycles A C M 0) := (finiteLayerCycles A C M 0).module
  -- Abbreviations for the two module short complexes involved.
  set S := finiteLayerSc A C M 0 with hS
  -- `moduleCatHomologyIso.inv (mk z) = homologyπ (moduleCatCyclesIso.inv z)`
  -- (re-derivation of the private `Foundations.moduleCatHomologyIso_inv_mk`).
  have hinvmk :
      S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
        = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) :=
    -- [BUMP A.1] `rw` no longer matches through the `finiteLayerCycles` carrier; the
    -- `π z ≡ Quotient.mk z` step is `rfl` at `default`, so `exact` the instantiated lemma.
    (ShortComplex.moduleCatCyclesIso_inv_π_apply S z).symm
  rw [hinvmk]
  exact tateCohomologyZeroIso_homologyπ_apply (coeffM A C M)
    (S.moduleCatCyclesIso.inv.hom z)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Bridge: `deflationTateZeroConcrete` is the term-level `Submodule.mapQ`**
(`dual-3-2-2-2-2-3-1-2`, blueprint.tex `profinite-cohom:deflation` (ii)). The
iso-conjugated definition of `deflationTateZeroConcrete` (via
`moduleCatHomologyIso` + `tateCohomologyZeroIso`) equals the term-level
`Submodule.mapQ` of the direct degree-0 cocycle map `deflZeroCyclesMap` on
`finiteLayerQuot _ 0 = Z⁰/B⁰`. This mirrors the negative-degree consumption and
is what `dual-3-2-2-2-2-3` rewrites with before the `quotTopology` descent.

Proof: every class in `finiteLayerQuot V 0 = Z⁰_V/B⁰_V` is `mk z` for a cocycle
`z`. The conjugation sends `mk z` through `φ_V` (`deflZeroFinLayerToNorm_mk`) to
`mk (deflZeroCyclesEquivIso V z)`, then through `mapQ deflZeroInvMap` to
`mk (deflZeroInvMap (deflZeroCyclesEquivIso V z))`, then back through `φ_U⁻¹`
(the inverse direction of `deflZeroFinLayerToNorm_mk`) to
`mk (deflZeroCyclesEquivIso U).inv (deflZeroInvMap (deflZeroCyclesEquivIso V z))`,
which is exactly `mk (deflZeroCyclesMap z)` by the definition of
`deflZeroCyclesMap` — i.e. `mapQ deflZeroCyclesMap (mk z)`. -/
-- blueprint.tex profinite-cohom:deflation (ii): deflationTateZeroConcrete = mapQ deflZeroCyclesMap
-- Length (≈50 lines). Necessary only because the six local `Module ℤ` instances must be pinned
-- (6 lines) and `rw [deflationTateZeroConcrete_apply]` does not match through them (`Did not find
-- an occurrence of the pattern`), so the unfolding is stated as `hdef`. Mathematically it is
-- two applications of the per-layer bridge `deflZeroFinLayerToNorm_mk` (`hU` is its inverse
-- direction) and `mapQ_apply`; no further lemma to extract, strategy not circular.
theorem deflationTateZeroConcrete_eq_mapQ
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    letI : Module ℤ ↥(finiteLayerCycles A C V 0) := (finiteLayerCycles A C V 0).module
    letI : Module ℤ ↥(finiteLayerCycles A C U 0) := (finiteLayerCycles A C U 0).module
    deflationTateZeroConcrete A C hVU
      = ⇑(Submodule.mapQ (finiteLayerBoundaries A C V 0)
            (finiteLayerBoundaries A C U 0) (deflZeroCyclesMap A C hVU)
            (fun y hy => deflZeroCyclesMap_mapsTo_boundaries A C hVU y hy)) := by
  let := (coeffM A C V).hV2
  let := (coeffM A C U).hV2
  let : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  let : Module ℤ ↥(finiteLayerCycles A C V 0) := (finiteLayerCycles A C V 0).module
  let : Module ℤ ↥(finiteLayerCycles A C U 0) := (finiteLayerCycles A C U 0).module
  funext q
  -- Every class `q` is `mk z` for a cocycle `z`.
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (finiteLayerBoundaries A C V 0) q
  -- Inverse direction of the per-layer bridge, at `U`.
  have hU : ∀ (w : ↥(Representation.invariants (coeffM A C U).ρ)),
      (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom.hom
          ((CFT.ProfiniteCohomology.tateCohomologyZeroIso (coeffM A C U)).inv.hom
            (Submodule.Quotient.mk w))
        = (finiteLayerSc A C U 0).moduleCatLeftHomologyData.π.hom
            ((deflZeroCyclesEquivIso A C U).inv.hom w) := by
    intro w
    have h := deflZeroFinLayerToNorm_mk A C U ((deflZeroCyclesEquivIso A C U).inv.hom w)
    -- [BUMP A.1] instantiate the `Iso` cancellation lemmas explicitly (translation 1).
    rw [ModuleCat.hom_inv_apply (deflZeroCyclesEquivIso A C U) w] at h
    rw [← h]
    -- (`rw` cannot rewrite under the local `Module ℤ` instance on `mk`; compose as a term,
    -- `π x ≡ Quotient.mk x` being `rfl` at `default`.)
    exact (congrArg (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom.hom
      (ModuleCat.inv_hom_apply
        (CFT.ProfiniteCohomology.tateCohomologyZeroIso (coeffM A C U)) _)).trans
      (ModuleCat.hom_inv_apply (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)) _)
  -- `deflZeroCyclesMap` on the underlying cocycle, unfolded.
  have hcm : deflZeroCyclesMap A C hVU z
      = (deflZeroCyclesEquivIso A C U).inv.hom
          (deflZeroInvMap A C hVU ((deflZeroCyclesEquivIso A C V).hom.hom z)) :=
    deflZeroCyclesMap_apply A C hVU z
  -- Evaluate the RHS `mapQ` on the class `mk z`.
  rw [Submodule.mapQ_apply]
  -- Unfold the iso-conjugated LHS and compute through the two bridges.
  -- [BUMP A.1] `rw [deflationTateZeroConcrete]` no longer finds the equation theorem (the class
  -- `mk z` carries the local `Module ℤ` instance); the unfolding is definitional.
  have hdef : deflationTateZeroConcrete A C hVU (Submodule.Quotient.mk z)
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom.hom
          ((CFT.ProfiniteCohomology.tateCohomologyZeroIso (coeffM A C U)).inv.hom
            ((Submodule.mapQ _ _ (deflZeroInvMap A C hVU)
                (deflZeroInvMap_normSubmodule_le_comap A C hVU))
              ((CFT.ProfiniteCohomology.tateCohomologyZeroIso (coeffM A C V)).hom.hom
                ((ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V 0)).inv.hom
                  (Submodule.Quotient.mk z))))) :=
    deflationTateZeroConcrete_apply A C hVU _
  rw [hdef]
  rw [deflZeroFinLayerToNorm_mk A C V z]
  rw [Submodule.mapQ_apply]
  rw [hU, hcm]
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Underlying-value identity for `deflZeroCyclesMap` at degree 0.** The
underlying degree-0 cochain of `deflZeroCyclesMap A C hVU x` (read off through
`cochainsIso₀` at `U`) is exactly the underlying `Hom^U` vector of
`deflZeroInvMap` applied to the invariants-image of `x`. Pure algebra: apply the
subtype bridge at `U` to the cocycle `deflZeroCyclesMap x`, then rewrite the LHS
with the intertwining characterisation `deflZeroCyclesEquivIso_deflZeroCyclesMap`. -/
-- blueprint.tex profinite-cohom:deflation (ii): underlying value of deflZeroCyclesMap at degree 0
theorem deflZeroCyclesMap_val_cochainsIso
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : ↥(finiteLayerCycles A C V 0)) :
    letI := (coeffM A C U).hV2
    letI := (coeffM A C V).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
    letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
    (groupCohomology.cochainsIso₀ (coeffM A C U)).hom.hom
        ((deflZeroCyclesMap A C hVU x).val)
      = ((deflZeroInvMap A C hVU
          ((deflZeroCyclesEquivIso A C V).hom.hom x) :
            Representation.invariants (coeffM A C U).ρ) : (coeffM A C U).V) := by
  have hbridge := deflZeroCyclesEquivIso_hom_val A C U (deflZeroCyclesMap A C hVU x)
  rw [deflZeroCyclesEquivIso_deflZeroCyclesMap] at hbridge
  exact hbridge.symm

end CFT.Duality
 
 
