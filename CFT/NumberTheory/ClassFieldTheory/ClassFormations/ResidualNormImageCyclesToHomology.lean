/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageCyclesLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualNormImageFibreSystem


/-!
# Part 9 (residual): chains → cycles → homology short-complex diagram maps

This module is the **residual-rep analogue** of the layer diagram maps in
`CFT/ClassFormations/GeneralDegreeHomologyDescent.lean`
(`chainsToCyclesDiagram` (`α`), `normImageCyclesToHomology` (`β`), and
`chainsToCyclesDiagram_comp_normImageCyclesToHomology` (`α ≫ β = 0`)), built out
of the residual carrier `residualNormImageRep F V.2` instead of the layer carrier
`layerNormImageRep V.2`.

Together `α : Cₙ₊₁ ⟶ Zₙ` and `β : Zₙ ⟶ Hₙ` form the short complex
`Cₙ₊₁ → Zₙ → Hₙ` (whose middle homology recovers `Hₙ = Zₙ / Bₙ`) fed to the
compact cofiltered-limit right-exactness argument, now in the residual tower.

## Contents

* `residualNormImageCyclesToHomology F U n` (`β`) — the cycle-to-homology natural
  transformation `residualCyclesDiagram F U n ⟶ residualNormImageHomologyDiagram
  F U n`, leg `groupHomology.π (residualNormImageRep F V.2) n`.
* `residualChainsToCyclesDiagram F U n` (`α`) — the chains-to-cycles (boundary
  corestriction) natural transformation `residualChainsTermDiagram F U (n+1) ⟶
  residualCyclesDiagram F U n`, leg
  `(inhomogeneousChains (residualNormImageRep F V.2)).toCycles (n+1) n`.
* `residualChainsToCyclesDiagram_comp_residualNormImageCyclesToHomology` —
  `α ≫ β = 0`.

## Reuse

`residualCyclesDiagram`/`residualCyclesDiagram_map`
(`ResidualNormImageCyclesLimit.lean`); `residualChainsTermDiagram`/`_map`
(`ResidualNormImageChainsTermLimit.lean`);
`residualNormImageHomologyDiagram`/`_map`
(`FlexibilityResidualNormImageFibreSystem.lean`); `residualNormImageRep`
(`FlexibilityUNCarrierBridge.lean`); `HomologicalComplex.homologyπ_naturality`,
`toCycles_i`/`cyclesMap_i`, `HomologicalComplex.Hom.comm`,
`HomologicalComplex.toCycles_comp_homologyπ`, `groupHomology.π`.  Mirrors the
layer proof in `GeneralDegreeHomologyDescent.lean` closely.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

/-- **The cycle-to-homology natural transformation of the residual norm-image
tower.** The leg at `V ≤ U` is the canonical epimorphism `groupHomology.π :
Zₙ(G/U, N_{U/V} A(V)) ↠ Hₙ(G/U, N_{U/V} A(V))` from `n`-cycles onto `n`-th group
homology.  Naturality against the tower transition maps is
`HomologicalComplex.homologyπ_naturality` for the chain map `chainsMap (id)
(residualNormImageTowerIncl …)`.  Residual analogue of
`normImageCyclesToHomology`. -/
-- blueprint.tex cf:universal-norms-lc (cycles ↠ homology, natural in the tower)
-- blueprint.tex cf:flexibility
-- `@[implicit_reducible]`: a transparent wrapper — `NatTrans.mk` whose components are the known
-- maps `groupHomology.π _ n` (naturality is a proof field).
@[implicit_reducible]
noncomputable def residualNormImageCyclesToHomology (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    residualCyclesDiagram F U n ⟶ residualNormImageHomologyDiagram F U n where
  app V := groupHomology.π (residualNormImageRep F V.property) n
  naturality V W f := by
    rw [residualCyclesDiagram_map, residualNormImageHomologyDiagram_map]
    exact (HomologicalComplex.homologyπ_naturality _ n).symm

/-- **The chains-to-cycles (boundary corestriction) natural transformation of the
residual norm-image tower.** The leg at `V ≤ U` is `toCycles : Cₙ₊₁(N_{U/V} A(V))
⟶ Zₙ(N_{U/V} A(V))`, the degree-`(n+1)` inhomogeneous chain differential
corestricted to the `n`-cycles (`HomologicalComplex.toCycles (n+1) n`).  This is
the `α` fed to the compact right-exactness argument: it forms, with
`residualNormImageCyclesToHomology`, the short complex `Cₙ₊₁ → Zₙ → Hₙ`.
Naturality against the tower transitions is `toCycles_i`/`cyclesMap_i` +
`Hom.comm` of the chain map `chainsMap (id) (residualNormImageTowerIncl)`,
cancelled against the mono `iCycles`.  Residual analogue of
`chainsToCyclesDiagram`. -/
-- blueprint.tex cf:flexibility (boundary Cₙ₊₁ → Zₙ, natural in the tower)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — `NatTrans.mk` whose components are the known
-- maps `(inhomogeneousChains _).toCycles (n + 1) n` (naturality is a proof field).
@[implicit_reducible]
noncomputable def residualChainsToCyclesDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    residualChainsTermDiagram F U (n + 1) ⟶ residualCyclesDiagram F U n where
  app V := (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).toCycles (n + 1)
      n
  naturality V W f := by
    rw [residualChainsTermDiagram_map, residualCyclesDiagram_map]
    dsimp only [residualChainsTermDiagram, residualCyclesDiagram]
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (residualNormImageRep F W.property)).iCycles n)).1 ?_
    unfold groupHomology.cyclesMap
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i_assoc, HomologicalComplex.toCycles_i]
    apply HomologicalComplex.Hom.comm

omit [TotallyDisconnectedSpace G] in
/-- **`α ≫ β = 0`**: boundaries die in homology.  Levelwise this is
`HomologicalComplex.toCycles_comp_homologyπ` (`groupHomology.π` is
`(inhomogeneousChains _).homologyπ` by definition).  Residual analogue of
`chainsToCyclesDiagram_comp_normImageCyclesToHomology`. -/
-- blueprint.tex cf:flexibility (boundaries vanish in homology)
theorem residualChainsToCyclesDiagram_comp_residualNormImageCyclesToHomology
    (F : FlexibleFamily A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    residualChainsToCyclesDiagram F U n ≫ residualNormImageCyclesToHomology F U n = 0 := by
  apply NatTrans.ext
  funext V
  exact HomologicalComplex.toCycles_comp_homologyπ
    (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)) (n + 1) n

omit [TotallyDisconnectedSpace G] in
/-- **Levelwise exactness** of the residual short complex `Cₙ₊₁ → Zₙ → Hₙ` at the
middle: `Hₙ = Zₙ / im(toCycles)`, i.e. `homologyπ` is the cokernel of `toCycles`
(`HomologicalComplex.homologyIsCokernel`), which gives the `ShortComplex`
exactness via `ShortComplex.exact_of_g_is_cokernel`.  Residual analogue of
`chainsToCyclesDiagram_shortComplex_exact`. -/
-- blueprint.tex cf:flexibility (homology = cycles / boundaries)
-- blueprint.tex cf:universal-norms-lc
theorem residualChainsToCyclesDiagram_shortComplex_exact (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] (V : normImageHomIndex U) :
    (ShortComplex.mk ((residualChainsToCyclesDiagram F U n).app V)
        ((residualNormImageCyclesToHomology F U n).app V)
        (by rw [← NatTrans.comp_app,
          residualChainsToCyclesDiagram_comp_residualNormImageCyclesToHomology,
          CategoryTheory.Limits.zero_app])).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  exact (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).homologyIsCokernel
    (n + 1) n (by simp)

omit [TotallyDisconnectedSpace G] in
/-- **Levelwise surjectivity of `β`**: `groupHomology.π` is an epimorphism
(`HomologicalComplex.homologyπ` is epi), hence surjective on modules.  Residual
analogue of `normImageCyclesToHomology_app_surjective`. -/
-- blueprint.tex cf:flexibility (cycles ↠ homology)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImageCyclesToHomology_app_surjective (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] (V : normImageHomIndex U) :
    Function.Surjective ((residualNormImageCyclesToHomology F U n).app V) := by
  have h : Function.Surjective
      ((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).homologyπ n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact h

end ClassFieldTheory
