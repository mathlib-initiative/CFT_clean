/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageShortComplexDiagram

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageTransitionContinuity


/-!
# Part 9: chain/cycle-level compact-Hausdorff/continuity plumbing

This module supplies the compact-Hausdorff carrier topologies and the
continuous transition/differential data at the **chain/cycle** level (one level
below homology) that

  `ContinuousCohomology.shortComplex_limit_exact_of_compact`
  (`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`)

consumes for the short complex of diagrams

  `F₁ = chainsTermDiagram U (n+1)`   (the chain term `Cₙ₊₁`),
  `F₂ = cyclesDiagram U n`           (the cycle term `Zₙ = ker dₙ`),
  `α  = normImageToCyclesTrans U n`  (the differential-into-cycles),

over the cofiltered poset `J := normImageHomIndex U`.

For `A` level-compact (`IsLevelCompact A`), `[TotallyDisconnectedSpace G]`, and
`G ⧸ U` finite (`[Finite (G ⧸ U.toSubgroup)]`) we build:

* `normImageChainsTermTopology hlc U n V` — `top₁ V` on
  `F₁.obj V = (inhomogeneousChains (N_{U/V}A^V)).X (n+1)`, defeq to the finite-index
  `Finsupp` topology `normImageTermTopology hlc V.2 (-(n+2))` on the Tate term of
  the same carrier; with `..._compactSpace`/`..._t2Space`;
* `normImageCyclesCarrierTopology hlc U n V` — `top₂ V` on
  `F₂.obj V = (inhomogeneousChains (N_{U/V}A^V)).cycles n`, the subspace topology
  induced by `iCycles n` from the degree-`n` chain-term topology
  `normImageTermTopology hlc V.2 (-(n+1))`; with `..._t2Space`;
* `normImageChainsTerm_continuous_map hlc U n f` — `cont_map₁`: the transition
  `chainsMap = (chainsMap (𝟙) (layerNormImageTowerIncl …)).f (n+1)` is continuous,
  by identification (a `rfl` through `CochainComplex.ConnectData.map`) with the
  Tate term map `(tateComplex.map …).f (Int.negSucc (n+1))` whose continuity is
  `normImageTerm_continuous_towerIncl`;
* `normImageToCycles_continuous hlc U n V` — `cont_α`: the differential-into-cycles
  `α.app V = toCycles (n+1) n` is continuous, since `toCycles ≫ iCycles = d`
  (`HomologicalComplex.toCycles_i`) and the chain differential `d (n+1) n` is
  continuous by `normImageTermTopology_continuous_chain_d`.

## Reuse

`normImageTermTopology`, `normImageTermTopology_compactSpace`, `..._t2Space`,
`normImageTermTopology_continuous_chain_d` (`NormImageHomologyCompact.lean`);
`normImageTerm_continuous_towerIncl` (`NormImageTransitionContinuity.lean`);
`chainsTermDiagram`, `chainsTermDiagram_map`, `cyclesDiagram`,
`normImageToCyclesTrans` (`NormImageShortComplexDiagram.lean`);
`tateComplex_d_neg`, `HomologicalComplex.toCycles_i`, `ModuleCat.mono_iff_injective`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ)

/-! ## `top₁`: the chain-term carrier topology on `F₁.obj V = Cₙ₊₁` -/

/-- **`top₁ V`** (`cf:universal-norms-lc`, `cf:flexibility`, `i ≤ -2`).  The
finite-index `Finsupp` product topology on the chain term
`(chainsTermDiagram U (n+1)).obj V = (inhomogeneousChains (N_{U/V}A^V)).X (n+1)`,
whose carrier `(Fin (n+1) → G ⧸ U) →₀ N_{U/V}A^V` is defeq to the negative Tate
term `(tateComplex (N_{U/V}A^V)).X (-(n+2))`; we reuse `normImageTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[reducible] noncomputable def normImageChainsTermTopology (V : normImageHomIndex U) :
    TopologicalSpace ((chainsTermDiagram (A := A) U (n + 1)).obj V) :=
  normImageTermTopology hlc V.property (-((n : ℤ) + 2))

/-- **`compact₁ V`**: the chain term `Cₙ₊₁` is compact (finite product of the
compact norm-image coefficient module), via
`normImageTermTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageChainsTermTopology_compactSpace [TotallyDisconnectedSpace G]
    (V : normImageHomIndex U) :
    @CompactSpace _ (normImageChainsTermTopology hlc U n V) := by
  exact normImageTermTopology_compactSpace hlc V.property (-((n : ℤ) + 2))

/-- **`t2₁ V`**: the chain term `Cₙ₊₁` is Hausdorff, via
`normImageTermTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageChainsTermTopology_t2Space (V : normImageHomIndex U) :
    @T2Space _ (normImageChainsTermTopology hlc U n V) := by
  exact normImageTermTopology_t2Space hlc V.property (-((n : ℤ) + 2))

/-! ## `top₂`: the subspace topology on `F₂.obj V = Zₙ = ker dₙ` -/

/-- **`top₂ V`** (`cf:universal-norms-lc`).  The subspace topology on the cycle
term `(cyclesDiagram U n).obj V = (inhomogeneousChains (N_{U/V}A^V)).cycles n`
induced by the kernel inclusion `iCycles n : Zₙ ↪ Cₙ` from the degree-`n`
chain-term topology `normImageTermTopology hlc V.2 (-(n+1))`. -/
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def normImageCyclesCarrierTopology (V : normImageHomIndex U) :
    TopologicalSpace ((cyclesDiagram (A := A) U n).obj V) :=
  TopologicalSpace.induced
    (⇑((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n))
    (normImageTermTopology hlc V.property (-((n : ℤ) + 1)))

/-- **`t2₂ V`**: the cycle term `Zₙ` is Hausdorff, being a subspace (via the
injective kernel inclusion `iCycles n`) of the Hausdorff degree-`n` chain term
(`normImageTermTopology_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageCyclesCarrierTopology_t2Space (V : normImageHomIndex U) :
    @T2Space _ (normImageCyclesCarrierTopology hlc U n V) := by
  let tX := normImageTermTopology hlc V.property (-((n : ℤ) + 1))
  have hT2 : @T2Space _ tX := normImageTermTopology_t2Space hlc V.property (-((n : ℤ) + 1))
  have hinj : Function.Injective
      ⇑((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact @T2Space.of_injective_continuous _ _ (normImageCyclesCarrierTopology hlc U n V) tX hT2
    _ hinj (@continuous_induced_dom _ _ _ tX)

/-! ## `cont_map₁`: continuity of the chain-term transition -/

/-- **`cont_map₁ f`** (`cf:flexibility`, `i ≤ -2`).  The chain-term transition
`(chainsTermDiagram U (n+1)).map f = (chainsMap (𝟙) (layerNormImageTowerIncl …)).f (n+1)`
is continuous for `normImageChainsTermTopology` on source and target.

The Tate chain map `tateComplex.map` is `CochainComplex.ConnectData.map` of
`chainsMap` in negative degrees, so `(chainsMap …).f (n+1)` is defeq to
`(tateComplex.map …).f (Int.negSucc (n+1))`, whose continuity for
`normImageTermTopology` is `normImageTerm_continuous_towerIncl`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageChainsTerm_continuous_map [TotallyDisconnectedSpace G]
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    @Continuous _ _ (normImageChainsTermTopology hlc U n V)
      (normImageChainsTermTopology hlc U n W)
      ⇑((chainsTermDiagram (A := A) U (n + 1)).map f) := by
  rw [chainsTermDiagram_map]
  exact normImageTerm_continuous_towerIncl hlc (leOfHom f) W.property (-((n : ℤ) + 2))

/-! ## `cont_α`: continuity of the differential-into-cycles `α` -/

/-- **`cont_α V`** (`cf:flexibility`, `i ≤ -2`).  The differential-into-cycles
`α.app V = (inhomogeneousChains (N_{U/V}A^V)).toCycles (n+1) n` is continuous from
`top₁ V` to `top₂ V`.  Since `top₂ V` is the subspace topology induced by the
kernel inclusion `iCycles n`, by `continuous_induced_rng` it suffices that
`iCycles n ∘ toCycles (n+1) n = d (n+1) n` (`HomologicalComplex.toCycles_i`) is
continuous, which is the chain-differential continuity
`normImageTermTopology_continuous_chain_d` (transported through
`tateComplex_d_neg`). -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageToCycles_continuous (V : normImageHomIndex U) :
    @Continuous _ _ (normImageChainsTermTopology hlc U n V)
      (normImageCyclesCarrierTopology hlc U n V)
      ⇑((normImageToCyclesTrans (A := A) U n).app V) := by
  rw [normImageToCyclesTrans_app]
  refine continuous_induced_rng.mpr ?_
  -- `iCycles n ∘ toCycles (n+1) n = (toCycles ≫ iCycles).hom = d (n+1) n`.
  have hcomp : ∀ x, ((groupHomology.inhomogeneousChains
          (layerNormImageRep (A := A) V.property)).iCycles n)
        (((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).toCycles
          (n + 1) n) x)
      = ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).d (n + 1)
          n).hom
        x := by
    intro x
    have h := HomologicalComplex.toCycles_i
      (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)) (n + 1) n
    have hx := congrArg (fun m : (groupHomology.inhomogeneousChains
        (layerNormImageRep (A := A) V.property)).X (n + 1) ⟶
        (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).X n =>
      m.hom x) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    exact hx
  -- continuity of `d (n+1) n` from the chain-differential continuity, with the
  -- domain topology written as `top₁ V` (defeq to `normImageTermTopology (-(n+2))`).
  have hd : @Continuous ((chainsTermDiagram (A := A) U (n + 1)).obj V)
      ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).X n)
      (normImageChainsTermTopology hlc U n V)
      (normImageTermTopology hlc V.property (-((n : ℤ) + 1)))
      ⇑((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).d (n + 1) n).hom
          := by
    have hd0 := normImageTermTopology_continuous_chain_d hlc V.property n
    have hde : ((tateComplex (layerNormImageRep (A := A) V.property)).d (-((n : ℤ) + 2)) (-((n : ℤ)
        + 1)))
        = (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).d (n + 1) n :=
      tateComplex_d_neg (layerNormImageRep (A := A) V.property) n
    rw [hde] at hd0
    exact hd0
  exact @Continuous.congr _ _ (normImageChainsTermTopology hlc U n V)
    (normImageTermTopology hlc V.property (-((n : ℤ) + 1))) _ _ hd (fun x => (hcomp x).symm)

end ClassFieldTheory
