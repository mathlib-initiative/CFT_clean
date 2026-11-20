/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageChainCycleCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageCyclesToHomology


/-!
# Part 9 (residual): the compact cofiltered-limit surjectivity engine output

This module is the **residual-rep analogue** of the compact-limit surjectivity
assembly `limMap_normImageCyclesToHomology_surjective`
(`CFT/ClassFormations/GeneralDegreeHomologyDescent.lean`).  It feeds the residual
chains → cycles → homology short complex of cofiltered `G⧸U`-index diagrams,

* `α = residualChainsToCyclesDiagram F U n : Cₙ₊₁ ⟶ Zₙ`,
* `β = residualNormImageCyclesToHomology F U n : Zₙ ⟶ Hₙ`,

together with the chain/cycle-level compact-Hausdorff/continuity carrier data of
`ResidualNormImageChainCycleCompact.lean`, to the reusable engine
`ContinuousCohomology.limMap_surjective_of_compact`, obtaining surjectivity of
the induced map on limits `lim_V Zₙ(N_{U/V}A(V)) → lim_V Hₙ(N_{U/V}A(V))`.

## Contents

* `limMap_residualNormImageCyclesToHomology_surjective F hlc U n hcl` —
  `Function.Surjective (limMap (residualNormImageCyclesToHomology F U n)).hom`.
* `groupHomologyπ_comp_residualUniversalNormsToLimit` — the residual
  cycle-to-homology comparison square (residual analogue of
  `groupHomologyπ_comp_layerUniversalNormsToLimit`).
* `residualUniversalNormsToLimit_surjective F hlc U n hcl` — surjectivity of the
  residual limit-comparison map `residualUniversalNormsToLimit`
  (`FlexibilityResidualLimitComparison.lean`); residual analogue of
  `layerUniversalNormsToLimit_surjective`.  Lives here rather than beside its
  statement because its proof consumes the residual cycle substrate of this
  module's import closure (an import cycle forbids it there).

## The closedness premise `hcl`

Unlike the layer case (where the norm-image carrier is the *compact continuous
image* of the whole compact layer `A^V`, so compactness needs no side premise),
the residual norm-image carrier `N_{U/V} A(V)` sits inside the flexible-family
coefficient submodule `A(V) = F.sub V`, whose compactness requires it to be
*closed* in the level-compact topology.  This is the same faithful blueprint
premise `hcl` threaded through the entire residual compact machinery
(`ResidualNormImageHomologyCompact.lean`, `ResidualFamilyClosed.lean`,
`DegreeZeroFlexibilityResidualCompact.lean`, …); it is a genuine hypothesis, not
a strengthening.

## Reuse

`ContinuousCohomology.limMap_surjective_of_compact`
(`CompactTateLimitExact.lean`); the level-wise inputs
`residualChainsToCyclesDiagram`, `residualNormImageCyclesToHomology`,
`residualChainsToCyclesDiagram_comp_residualNormImageCyclesToHomology`,
`residualChainsToCyclesDiagram_shortComplex_exact`,
`residualNormImageCyclesToHomology_app_surjective`
(`ResidualNormImageCyclesToHomology.lean`);
`residualNormImageChainsTermTopology(_compactSpace)`,
`residualNormImageCyclesCarrierTopology(_t2Space/_continuousAdd/_continuous_map)`,
`residualNormImageToCycles_continuous`
(`ResidualNormImageChainCycleCompact.lean`).  Mirrors the layer assembly
`limMap_normImageCyclesToHomology_surjective` closely.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-- **Surjectivity of the residual cycle-to-homology `limMap`** (`R¹lim = 0`
core, `i ≤ -2`; residual analogue of `limMap_normImageCyclesToHomology_surjective`).
The induced map on limits of the residual cycle-to-homology transformation
`lim_V Zₙ(N_{U/V} A(V)) → lim_V Hₙ(N_{U/V} A(V))` is surjective; this is the
genuine compact cofiltered-limit right-exactness input, obtained by feeding the
residual chains(n+1) → cycles(n) → homology short complex of cofiltered diagrams
to `ContinuousCohomology.limMap_surjective_of_compact` (levelwise: cycles ↠
homology is epi and homology is exact at the middle) with the compact-Hausdorff
residual cochain/cycle carrier topologies of
`ResidualNormImageChainCycleCompact.lean`.

The closedness premise `hcl` (`A(V) = F.sub V` closed in the level-compact
topology) is the faithful blueprint premise threaded through the residual compact
machinery; the residual chain-term carrier is compact only through it. -/
-- blueprint.tex cf:flexibility (varprojlim surjectivity / R¹lim = 0 on compact groups)
-- blueprint.tex cf:universal-norms-lc
theorem limMap_residualNormImageCyclesToHomology_surjective (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    Function.Surjective (limMap (residualNormImageCyclesToHomology F U n)).hom := by
  -- Feed the residual chains(n+1) → cycles(n) → homology short complex of
  -- cofiltered diagrams to the compact cofiltered-limit right-exactness lemma,
  -- with the residual chain/cycle-level compact-Hausdorff carrier topologies of
  -- `ResidualNormImageChainCycleCompact.lean`.
  have hsurj := limMap_surjective_of_compact
    (residualChainsToCyclesDiagram F U n) (residualNormImageCyclesToHomology F U n)
    (fun V => residualNormImageChainsTermTopology hlc F U n V)
    (fun V => residualNormImageCyclesCarrierTopology hlc F U n V)
    (fun V => residualNormImageChainsTermTopology_compactSpace hlc F U n hcl V)
    (fun V => residualNormImageCyclesCarrierTopology_t2Space hlc F U n V)
    (fun V => residualNormImageCyclesCarrierTopology_continuousAdd hlc F U n V)
    (fun V => residualNormImageToCycles_continuous hlc F U n V)
    (fun {V W} f => residualNormImageCyclesCarrierTopology_continuous_map hlc F U n f)
    (residualChainsToCyclesDiagram_comp_residualNormImageCyclesToHomology F U n)
    (fun V => residualChainsToCyclesDiagram_shortComplex_exact F U n V)
    (fun V => residualNormImageCyclesToHomology_app_surjective F U n V)
  exact hsurj

/-! ## The residual limit-comparison map and its surjectivity -/

/-- **The residual universal-norms cycle-to-homology comparison square**
(`cf:universal-norms-lc`).  Composing the epimorphism `π_UN : Zₙ(UN) ↠ Hₙ(UN)`
with the residual limit-comparison map `residualUniversalNormsToLimit` equals the
composite of the residual cycle-cone comparison `Zₙ(UN) ≅ lim_V Zₙ(N_{U/V}A(V))`
with `limMap` of the residual cycle-to-homology transformation
`residualNormImageCyclesToHomology`.  Both sides are checked leg-by-leg through
`residualUniversalNormsToLimit_π`/`limMap_π`/`limit.lift_π` and reduce to
`HomologicalComplex.homologyπ_naturality`.  Residual analogue of
`groupHomologyπ_comp_layerUniversalNormsToLimit`. -/
-- blueprint.tex cf:universal-norms-lc
theorem groupHomologyπ_comp_residualUniversalNormsToLimit (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    groupHomology.π (layerUniversalNormsRep A U) n
        ≫ residualUniversalNormsToLimit F hlc U n
      = limit.lift _ (residualCyclesCone F hlc U n)
          ≫ limMap (residualNormImageCyclesToHomology F U n) := by
  refine limit.hom_ext (fun V => ?_)
  -- The `V`-leg of the residual comparison map (`limit.lift_π`, already packaged).
  have hLeg : residualUniversalNormsToLimit F hlc U n
        ≫ limit.π (residualNormImageHomologyDiagram F U n) V
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.property) n :=
    residualUniversalNormsToLimit_π F hlc U n V
  -- LHS leg: `(π_UN ≫ toLimit) ≫ π_V = π_UN ≫ map(toNormImage V)`.
  have hL : (groupHomology.π (layerUniversalNormsRep A U) n
          ≫ residualUniversalNormsToLimit F hlc U n)
        ≫ limit.π (residualNormImageHomologyDiagram F U n) V
      = groupHomology.π (layerUniversalNormsRep A U) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualUniversalNormsToNormImage F hlc V.property) n := by
    rw [Category.assoc]
    exact congrArg (fun x => groupHomology.π (layerUniversalNormsRep A U) n ≫ x) hLeg
  -- RHS leg: `(lift residualCyclesCone ≫ limMap β) ≫ π_V = cyclesMap(toNormImage V) ≫ π_{N_V}`.
  have hR : (limit.lift (residualCyclesDiagram F U n) (residualCyclesCone F hlc U n)
          ≫ limMap (residualNormImageCyclesToHomology F U n))
        ≫ limit.π (residualNormImageHomologyDiagram F U n) V
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualUniversalNormsToNormImage F hlc V.property) n
          ≫ groupHomology.π (residualNormImageRep F V.property) n := by
    rw [Category.assoc, limMap_π (residualNormImageCyclesToHomology F U n) V,
      ← Category.assoc, limit.lift_π (residualCyclesCone F hlc U n) V,
      residualCyclesCone_app]
    rfl
  -- The two legs agree by `homologyπ_naturality` (`π_UN ≫ map = cyclesMap ≫ π`).
  have hnat : groupHomology.π (layerUniversalNormsRep A U) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualUniversalNormsToNormImage F hlc V.property) n
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualUniversalNormsToNormImage F hlc V.property) n
          ≫ groupHomology.π (residualNormImageRep F V.property) n :=
    HomologicalComplex.homologyπ_naturality _ n
  exact hL.trans (hnat.trans hR.symm)

-- blueprint.tex cf:universal-norms-lc (limit-comparison surjective, i ≤ -2)
-- blueprint.tex cf:flexibility
/-- **Surjectivity of the residual limit-comparison map**
(`\label{cf:universal-norms-lc}`, `R¹lim = 0` / Mittag-Leffler surjective half,
`i ≤ -2`; `\label{cf:flexibility}`).  Residual analogue of
`layerUniversalNormsToLimit_surjective`.  Under level-compactness the comparison
map `residualUniversalNormsToLimit`,
`Hₙ(G⧸U, UN_U A) → lim_V Hₙ(G⧸U, N_{U/V} A(V))`, is surjective: `Hₙ(G⧸U, ·)`
behaves exactly on the decreasing residual coefficient filtration
`V ↦ N_{U/V} A(V)` with limit `layerUniversalNorms A U` inside `A(U)`.

Machine-checked reduction (mirror of the layer proof): transport the residual
compact-limit engine output `limMap_residualNormImageCyclesToHomology_surjective`
through the residual cycle-cone iso (`residualCyclesConeIsLimit`) and the
epimorphism `π_UN`, using the comparison square
`groupHomologyπ_comp_residualUniversalNormsToLimit`.

The closedness premise `hcl` (`A(V) = F.sub V` closed in the level-compact
topology) is the genuine faithful blueprint premise threaded through the residual
compact machinery: unlike the layer case (where the norm-image carrier is a
compact continuous image of the whole compact layer, so no side premise is
needed), the residual carrier sits inside `A(V) = F.sub V`, whose compactness —
and hence the compact-limit exactness input
`limMap_residualNormImageCyclesToHomology_surjective` — requires `hcl`.  It is a
hypothesis of the source premise, not a strengthening. -/
theorem residualUniversalNormsToLimit_surjective (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    Function.Surjective (residualUniversalNormsToLimit F hlc U n).hom := by
  have hsq := groupHomologyπ_comp_residualUniversalNormsToLimit F hlc U n
  -- The residual cycle-cone comparison `Zₙ(UN) → lim_V Zₙ(N_V)` is an isomorphism.
  have : IsIso (limit.lift (residualCyclesDiagram F U n) (residualCyclesCone F hlc U n)) :=
    (IsLimit.nonempty_isLimit_iff_isIso_lift
      (Limits.limit.isLimit (residualCyclesDiagram F U n))).1
      ⟨residualCyclesConeIsLimit F hlc U n⟩
  have hlift : Function.Surjective
      (limit.lift (residualCyclesDiagram F U n) (residualCyclesCone F hlc U n)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hlim := limMap_residualNormImageCyclesToHomology_surjective F hlc U n hcl
  -- RHS composite is surjective; via the square so is `π_UN ≫ toLimit`.
  have hcomp : Function.Surjective
      ((limit.lift (residualCyclesDiagram F U n) (residualCyclesCone F hlc U n)
          ≫ limMap (residualNormImageCyclesToHomology F U n)).hom) := by
    rw [ModuleCat.hom_comp]; exact hlim.comp hlift
  rw [← hsq, ModuleCat.hom_comp] at hcomp
  exact Function.Surjective.of_comp hcomp

end ClassFieldTheory
