/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageCyclesLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageHomologyCompact


/-!
# Part 9 (residual): chain/cycle-level compact-Hausdorff/continuity plumbing

This module is the **residual-rep analogue** of
`CFT/ClassFormations/NormImageChainCycleCompact.lean` (`normImageChainsTermTopology`,
`normImageCyclesCarrierTopology`, `normImageToCycles_continuous`) together with the
two continuity/`ContinuousAdd` helpers in
`CFT/ClassFormations/GeneralDegreeHomologyDescent.lean`
(`normImageCyclesCarrierTopology_continuousAdd`,
`normImageCyclesCarrierTopology_continuous_map`).  It supplies the
compact-Hausdorff carrier topologies and continuous transition/differential data
at the **chain/cycle** level (one level below homology) for the residual short
complex of cofiltered diagrams

  `F₁ = residualChainsTermDiagram F U (n+1)`   (the chain term `Cₙ₊₁`),
  `F₂ = residualCyclesDiagram F U n`           (the cycle term `Zₙ = ker dₙ`),

over the cofiltered poset `J := normImageHomIndex U`, for a flexible family
`F : FlexibleFamily A`.

For `A` level-compact (`IsLevelCompact A`), `[TotallyDisconnectedSpace G]`, and
`G ⧸ U` finite (`[Finite (G ⧸ U.toSubgroup)]`) we build:

* `residualNormImageChainsTermTopology hlc F U n V` — `top₁ V` on
  `F₁.obj V = (inhomogeneousChains (N_{U/V}A(V))).X (n+1)`, defeq to the finite-index
  `Finsupp` topology `residualNormImageTermTopology hlc F V.2 (-(n+2))` on the Tate
  term of the same carrier; with `..._compactSpace` (needing the closedness
  premise `hcl`)/`..._t2Space`;
* `residualNormImageCyclesCarrierTopology hlc F U n V` — `top₂ V` on
  `F₂.obj V = groupHomology.cycles (N_{U/V}A(V)) n`, the subspace topology induced
  by `iCycles n` from the degree-`n` chain-term topology
  `residualNormImageTermTopology hlc F V.2 (-(n+1))`; with `..._t2Space`,
  `..._continuousAdd`;
* `residualNormImageToCycles_continuous hlc F U n V` — `cont_α`: the
  differential-into-cycles `toCycles (n+1) n` is continuous, since
  `toCycles ≫ iCycles = d` (`HomologicalComplex.toCycles_i`) and the chain
  differential `d (n+1) n` is continuous by
  `residualNormImageTermTopology_continuous_chain_d`;
* `residualNormImageCyclesCarrierTopology_continuous_map hlc F U n f` —
  `cont_map₂`: the cycle-diagram transition `(residualCyclesDiagram U n).map f =
  cyclesMap (𝟙) (residualNormImageTowerIncl …) n` is continuous, via the
  naturality square `residualCyclesDiagram_map_comp_iCycles` and the degree-`n`
  chain-term transition continuity `residualNormImageTerm_continuous_towerIncl`.

## Reuse

`residualNormImageTermTopology`, `residualNormImageTermTopology_compactSpace`,
`..._t2Space`, `..._isTopologicalAddGroup`, `..._continuous_chain_d`,
`residualNormImageTerm_continuous_towerIncl`
(`ResidualNormImageHomologyCompact.lean`);
`residualChainsTermDiagram`, `residualChainsTermDiagram_map`
(`ResidualNormImageChainsTermLimit.lean`); `residualCyclesDiagram`,
`residualCyclesDiagram_map_comp_iCycles` (`ResidualNormImageCyclesLimit.lean`);
`tateComplex_d_neg`, `HomologicalComplex.toCycles_i`, `HomologicalComplex.iCycles`,
`ModuleCat.mono_iff_injective`, `continuousAdd_induced`.  Mirrors
`NormImageChainCycleCompact.lean` and the descent helpers closely.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}
  (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ)

/-! ## `top₁`: the chain-term carrier topology on `F₁.obj V = Cₙ₊₁` -/

/-- **`top₁ V`** (`cf:universal-norms-lc`, `cf:flexibility`, `i ≤ -2`).  The
finite-index `Finsupp` product topology on the residual chain term
`(residualChainsTermDiagram F U (n+1)).obj V = (inhomogeneousChains (N_{U/V}A(V))).X (n+1)`,
whose carrier `(Fin (n+1) → G ⧸ U) →₀ N_{U/V}A(V)` is defeq to the negative Tate
term `(tateComplex (N_{U/V}A(V))).X (-(n+2))`; we reuse
`residualNormImageTermTopology`.  Residual analogue of
`normImageChainsTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[reducible] noncomputable def residualNormImageChainsTermTopology
    (V : normImageHomIndex U) :
    TopologicalSpace ((residualChainsTermDiagram F U (n + 1)).obj V) :=
  residualNormImageTermTopology hlc F V.property (-((n : ℤ) + 2))

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **`compact₁ V`**: the residual chain term `Cₙ₊₁` is compact (finite product of
the compact residual norm-image coefficient module), via
`residualNormImageTermTopology_compactSpace` (needing the closedness premise
`hcl`).  Residual analogue of `normImageChainsTermTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageChainsTermTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    (V : normImageHomIndex U) :
    @CompactSpace _ (residualNormImageChainsTermTopology hlc F U n V) := by
  exact residualNormImageTermTopology_compactSpace hlc F V.property hcl (-((n : ℤ) + 2))

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **`t2₁ V`**: the residual chain term `Cₙ₊₁` is Hausdorff, via
`residualNormImageTermTopology_t2Space`.  Residual analogue of
`normImageChainsTermTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageChainsTermTopology_t2Space (V : normImageHomIndex U) :
    @T2Space _ (residualNormImageChainsTermTopology hlc F U n V) := by
  exact residualNormImageTermTopology_t2Space hlc F V.property (-((n : ℤ) + 2))

/-! ## `top₂`: the subspace topology on `F₂.obj V = Zₙ = ker dₙ` -/

/-- **`top₂ V`** (`cf:universal-norms-lc`).  The subspace topology on the residual
cycle term `(residualCyclesDiagram F U n).obj V = groupHomology.cycles (N_{U/V}A(V)) n`
induced by the kernel inclusion `iCycles n : Zₙ ↪ Cₙ` from the degree-`n`
chain-term topology `residualNormImageTermTopology hlc F V.2 (-(n+1))`.  Residual
analogue of `normImageCyclesCarrierTopology`. -/
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualNormImageCyclesCarrierTopology
    (V : normImageHomIndex U) :
    TopologicalSpace ((residualCyclesDiagram F U n).obj V) :=
  TopologicalSpace.induced
    (⇑((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n))
    (residualNormImageTermTopology hlc F V.property (-((n : ℤ) + 1)))

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **`t2₂ V`**: the residual cycle term `Zₙ` is Hausdorff, being a subspace (via
the injective kernel inclusion `iCycles n`) of the Hausdorff degree-`n` chain term
(`residualNormImageTermTopology_t2Space`).  Residual analogue of
`normImageCyclesCarrierTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesCarrierTopology_t2Space (V : normImageHomIndex U) :
    @T2Space _ (residualNormImageCyclesCarrierTopology hlc F U n V) := by
  let tX := residualNormImageTermTopology hlc F V.property (-((n : ℤ) + 1))
  have hT2 : @T2Space _ tX := residualNormImageTermTopology_t2Space hlc F V.property (-((n : ℤ) +
      1))
  have hinj : Function.Injective
      ⇑((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact @T2Space.of_injective_continuous _ _
    (residualNormImageCyclesCarrierTopology hlc F U n V) tX hT2
    _ hinj (@continuous_induced_dom _ _ _ tX)

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **`contAdd₂ V`**: the residual cycle carrier `Zₙ = ker dₙ` is a
continuous-addition topological space for `residualNormImageCyclesCarrierTopology`.
That topology is the topology induced by the (additive) kernel inclusion
`iCycles n` from the degree-`n` chain-term topology
`residualNormImageTermTopology (-(n+1))`, which is a topological additive group
(`residualNormImageTermTopology_isTopologicalAddGroup`); the induced topology of an
additive map into a `ContinuousAdd` space is `ContinuousAdd`
(`continuousAdd_induced`).  Residual analogue of
`normImageCyclesCarrierTopology_continuousAdd`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesCarrierTopology_continuousAdd (V : normImageHomIndex U) :
    @ContinuousAdd _ (residualNormImageCyclesCarrierTopology hlc F U n V) _ := by
  let tC : TopologicalSpace ((groupHomology.inhomogeneousChains
      (residualNormImageRep F V.property)).X n) :=
    residualNormImageTermTopology hlc F V.property (Int.negSucc n)
  have : @ContinuousAdd _ tC _ :=
    (residualNormImageTermTopology_isTopologicalAddGroup hlc F V.property (Int.negSucc
        n)).toContinuousAdd
  exact continuousAdd_induced
    ((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n).hom

/-! ## `cont_α`: continuity of the differential-into-cycles `toCycles` -/

omit [TotallyDisconnectedSpace G] in
/-- **`cont_α V`** (`cf:flexibility`, `i ≤ -2`).  The differential-into-cycles
`(inhomogeneousChains (N_{U/V}A(V))).toCycles (n+1) n` is continuous from `top₁ V`
to `top₂ V`.  Since `top₂ V` is the subspace topology induced by the kernel
inclusion `iCycles n`, by `continuous_induced_rng` it suffices that
`iCycles n ∘ toCycles (n+1) n = d (n+1) n` (`HomologicalComplex.toCycles_i`) is
continuous, which is the chain-differential continuity
`residualNormImageTermTopology_continuous_chain_d` (transported through
`tateComplex_d_neg`).  Residual analogue of `normImageToCycles_continuous`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem residualNormImageToCycles_continuous (V : normImageHomIndex U) :
    @Continuous _ _ (residualNormImageChainsTermTopology hlc F U n V)
      (residualNormImageCyclesCarrierTopology hlc F U n V)
      ⇑((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).toCycles (n + 1) n)
          := by
  refine continuous_induced_rng.mpr ?_
  -- `iCycles n ∘ toCycles (n+1) n = (toCycles ≫ iCycles).hom = d (n+1) n`.
  have hcomp : ∀ x, ((groupHomology.inhomogeneousChains
          (residualNormImageRep F V.property)).iCycles n)
        (((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).toCycles
          (n + 1) n) x)
      = ((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).d (n + 1) n).hom x
          := by
    intro x
    have h := HomologicalComplex.toCycles_i
      (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)) (n + 1) n
    have hx := congrArg (fun m : (groupHomology.inhomogeneousChains
        (residualNormImageRep F V.property)).X (n + 1) ⟶
        (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).X n =>
      m.hom x) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    exact hx
  -- continuity of `d (n+1) n` from the chain-differential continuity, with the
  -- domain topology written as `top₁ V` (defeq to `residualNormImageTermTopology (-(n+2))`).
  have hd : @Continuous ((residualChainsTermDiagram F U (n + 1)).obj V)
      ((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).X n)
      (residualNormImageChainsTermTopology hlc F U n V)
      (residualNormImageTermTopology hlc F V.property (-((n : ℤ) + 1)))
      ⇑((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).d (n + 1) n).hom :=
          by
    have hd0 := residualNormImageTermTopology_continuous_chain_d hlc F V.property n
    have hde : ((tateComplex (residualNormImageRep F V.property)).d (-((n : ℤ) + 2)) (-((n : ℤ) +
        1)))
        = (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).d (n + 1) n :=
      tateComplex_d_neg (residualNormImageRep F V.property) n
    rw [hde] at hd0
    exact hd0
  exact @Continuous.congr _ _ (residualNormImageChainsTermTopology hlc F U n V)
    (residualNormImageTermTopology hlc F V.property (-((n : ℤ) + 1))) _ _ hd (fun x => (hcomp
        x).symm)

/-! ## `cont_map₂`: continuity of the cycle-diagram transition -/

omit [TotallyDisconnectedSpace G] in
/-- **`cont_map₂ f`** (`cf:universal-norms-lc`).  The residual cycle-diagram
transition `(residualCyclesDiagram F U n).map f = cyclesMap (𝟙) (residualNormImage
TowerIncl …) n` is continuous for `residualNormImageCyclesCarrierTopology` on
source and target.  Since the target is the topology induced by `iCycles n`,
`continuous_induced_rng` reduces continuity to that of `iCycles_W ∘ cyclesMap`,
which by the naturality square `residualCyclesDiagram_map_comp_iCycles`
(`cyclesMap ≫ iCycles_W = iCycles_V ≫ (residualChainsTermDiagram n).map f`) equals
`(residualChainsTermDiagram n).map f ∘ iCycles_V`; both factors are continuous
(`continuous_induced_dom` and the degree-`n` chain-term transition continuity
`residualNormImageTerm_continuous_towerIncl`).  Residual analogue of
`normImageCyclesCarrierTopology_continuous_map`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesCarrierTopology_continuous_map
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    @Continuous _ _ (residualNormImageCyclesCarrierTopology hlc F U n V)
      (residualNormImageCyclesCarrierTopology hlc F U n W)
      ⇑((residualCyclesDiagram F U n).map f) := by
  let tZV : TopologicalSpace ((residualCyclesDiagram F U n).obj V) :=
    residualNormImageCyclesCarrierTopology hlc F U n V
  refine continuous_induced_rng.mpr ?_
  let tCV : TopologicalSpace ((groupHomology.inhomogeneousChains
      (residualNormImageRep F V.property)).X n) :=
    residualNormImageTermTopology hlc F V.property (Int.negSucc n)
  let tCW : TopologicalSpace ((groupHomology.inhomogeneousChains
      (residualNormImageRep F W.property)).X n) :=
    residualNormImageTermTopology hlc F W.property (Int.negSucc n)
  have hsq := residualCyclesDiagram_map_comp_iCycles F U n f
  have hcV : @Continuous _ _ (residualNormImageCyclesCarrierTopology hlc F U n V) tCV
      ⇑((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n) :=
    continuous_induced_dom
  have hchain : @Continuous _ _ tCV tCW ⇑((residualChainsTermDiagram F U n).map f) := by
    rw [residualChainsTermDiagram_map]
    exact residualNormImageTerm_continuous_towerIncl hlc F (leOfHom f) W.property (Int.negSucc n)
  -- the composite `iCycles_W ∘ cyclesMap = (cyclesMap ≫ iCycles_W)` = `iCycles_V ≫ chainsMap`
  have hcomp : @Continuous _ _ (residualNormImageCyclesCarrierTopology hlc F U n V) tCW
      ⇑((residualCyclesDiagram F U n).map f
        ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F W.property)).iCycles n) := by
    rw [hsq]
    exact hchain.comp hcV
  exact hcomp

end ClassFieldTheory
