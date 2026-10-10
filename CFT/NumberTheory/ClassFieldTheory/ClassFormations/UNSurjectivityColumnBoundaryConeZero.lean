/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryFlex

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibility

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone


/-!
# Part 9: the faithful `\UN` degree-`0` (`i = -1`) boundary bridge and legs

Task `class-formations-2-flexfamily-hyp-3-3-4-2` (deliverable (2) of the parent
`class-formations-2-flexfamily-hyp-3-3-4`).  This is the blueprint-faithful,
`\UN`-based replacement for the *boundary block* of
`SurjectivityColumnBoundaryConeZero.lean`, which was built on the OBSOLETE
whole-group `normImage` column and the trivial-action `univNormFamily`.

The terminal connecting map `δ⁻¹` of the level-compact Tate long exact sequence
(`\label{cf:tate-les-lc}`(i), terminal segment ending at `Θ⁰`) has source degree
`-1` and **target degree `0`**, so it needs the degree-`0` finite-layer boundary
leg.  On the faithful side, the layerwise boundary leg is `unSurjColumnδFlex`
(`UNSurjectivityColumnBoundaryFlex.lean`) and the degree-`0` target flexibility
object is `UNFlexibleFamily.layerTateZeroSub` (`UNDegreeZeroFlexibility.lean`).

This module supplies the faithful degree-`0` finite-layer identification
`unLayerTateZeroIso` and the transition-agnostic residual deflation coefficient
`unResidualTateZeroDeflation`, the `\UN` analogues of `layerTateZeroIso` /
`residualTateZeroDeflation` of `SurjectivityColumnBoundaryConeZero.lean`, built on
the faithful residual family `unResidualFamily`.

NOTE (task `…-hyp-1-1`, route (b)=DELETE, settled by determ-2): the residual-
column degree-`0` boundary δ / naturality / cone chain that previously lived in
this module (`unSurjColumnResidualLayerIsoZero_transition_square`,
`unSurjColumnδFlex_zero_naturality`, `unSurjColumnδFlexZero`(`'`)(+ naturality),
`unSurjColumnδConeZero`) HAS BEEN DELETED.  Those legs rested on the type-
impossible / |Q|-refuted residual-column degree-`0` X₁-transition and on the
false `classEqStep4Membership`; the blueprint-faithful degree-`0` boundary δ is
the snake `tateδZeroSnake` (`TateLESBoundaryZeroSnake.lean`), which the final
`TateLESStatement` consumes exclusively.  Only the KEPT identification /
coefficient objects below remain (they are transition-agnostic limit-functor data,
not a deflation(ii); see the degree-`0` comment corrections in deliverable (3)).

## Main results (KEPT)

* `unLayerTateZeroIso` — faithful analogue of `layerTateZeroIso`; definitionally
  `tateCohomologyZeroIso (F.residualRep U)`.
* `unResidualTateZeroDeflation` (+ `_layerIso`, `tateZeroπ_comp_…`) — the residual
  degree-`0` transition coefficient `N_{U/V}` (a valid flexibility-diagram limit
  functor; NOT the degree-`0` modified deflation, per determ-1: off by `|Q|`).

## Reuse

`unSurjColumnδFlex`, `unUnivNormFamily`, `unResidualFamily`,
`UNFlexibleFamily.layerTateZeroSub`/`tateZeroSubTransition`/
`residualInvariantsTransition`/`residualNormSubmodule_le_comap`,
`ContinuousCohomology.tateCohomologyZeroIso`/`tateZeroπ`/`normSubmodule`,
`Submodule.mapQ`/`mapQ_mkQ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A : Rep k G}

/-- **The faithful degree-`0` finite-layer Tate identification** for a
`UNFlexibleFamily A` and an open normal `U`: the degree-`0` Tate cohomology of the
residual representation `A(U)` is isomorphic to the norm-cokernel quotient
`Θ⁰(G/U, A(U)) = (A(U))^{G/U} / N_{G/U}(A(U)) = F.layerTateZeroSub U`.  With the
faithful object `layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))`, this iso is
*definitionally* `tateCohomologyZeroIso (F.residualRep U)`.  Faithful analogue of
`layerTateZeroIso`. -/
-- blueprint.tex cf:tate-les-lc (terminal δ⁻¹ boundary leg at Θ⁰; degree-0 layer iso)
-- blueprint.tex foundations:tate-def (Ĥ⁰(G/U, A(U)) ≅ (A(U))^{G/U}/N_{G/U}A(U))
@[implicit_reducible]
noncomputable def unLayerTateZeroIso (F : UNFlexibleFamily A) (U : OpenNormalSubgroup G) :
    tateCohomology (F.residualRep U) 0 ≅
      ModuleCat.of k (F.layerTateZeroSub U) :=
  ContinuousCohomology.tateCohomologyZeroIso (F.residualRep U)

/-- **The residual degree-`0` transition coefficient `N_{U/V}` on
`tateCohomology (A(·)) 0`.** For `V ≤ U`, the map
`Θ⁰(G/V, A(V)) ⟶ Θ⁰(G/U, A(U))` living on the finite-layer Tate objects
`tateCohomology (F.residualRep ·) 0`, obtained by conjugating
`F.tateZeroSubTransition h` by `unLayerTateZeroIso`.  Faithful analogue of
`residualTateZeroDeflation`.

CORRECTION (task `…-hyp-1-1`, per determ-1): this is the flexibility-diagram
transition coefficient `N_{U/V}`, NOT the blueprint degree-`0` modified deflation
deflation(ii) (which is the IDENTITY on `A^G`; off by `|Q|` here).  It is kept
solely as a valid cofiltered-limit functor for the middle-node flexibility
exactness (`TateLESLimitExactInputZero`), where the transition is harmless. -/
-- blueprint.tex cf:tate-les-lc
-- (degree-`0` residual transition coefficient N_{U/V}; NOT deflation(ii))
-- blueprint.tex foundations:tate-def
@[implicit_reducible]
noncomputable def unResidualTateZeroDeflation (F : UNFlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    tateCohomology (F.residualRep V) 0 ⟶
      tateCohomology (F.residualRep U) 0 :=
  (unLayerTateZeroIso F V).hom ≫ F.tateZeroSubTransition h ≫ (unLayerTateZeroIso F U).inv

omit [TotallyDisconnectedSpace G] in
/-- Transporting `unResidualTateZeroDeflation` through `unLayerTateZeroIso` recovers
the module-quotient degree-`0` deflation `tateZeroSubTransition`.  Faithful analogue
of `residualTateZeroDeflation_layerIso`. -/
-- blueprint.tex cf:tate-les-lc (cross-group naturality of δ⁻¹ boundary at Θ⁰)
theorem unResidualTateZeroDeflation_layerIso (F : UNFlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unLayerTateZeroIso F V).inv ≫ unResidualTateZeroDeflation F h ≫ (unLayerTateZeroIso F U).hom
      = F.tateZeroSubTransition h := by
  simp only [unResidualTateZeroDeflation, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`0` target bridge: `unResidualTateZeroDeflation` is induced on the
invariants by the residual invariants norm transition** `N_{U/V}`
(`residualInvariantsTransition`, `UNDegreeZeroFlexibility.lean`).  The canonical
surjections `tateZeroπ : (A(·))^{G/·} ↠ Ĥ⁰(G/·, A(·))` intertwine the cross-group
degree-`0` Tate deflation `unResidualTateZeroDeflation` with
`residualInvariantsTransition`.  Faithful analogue of the fully-proved
`tateZeroπ_comp_residualTateZeroDeflation`. -/
-- blueprint.tex cf:tate-les-lc (cross-group naturality of δ⁻¹ boundary at Θ⁰)
-- blueprint.tex foundations:tate-def
theorem tateZeroπ_comp_unResidualTateZeroDeflation (F : UNFlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ContinuousCohomology.tateZeroπ (F.residualRep V) ≫ unResidualTateZeroDeflation F h
      = ModuleCat.ofHom (F.residualInvariantsTransition h)
        ≫ ContinuousCohomology.tateZeroπ (F.residualRep U) := by
  rw [unResidualTateZeroDeflation, ← Category.assoc]
  have hV : ContinuousCohomology.tateZeroπ (F.residualRep V) ≫ (unLayerTateZeroIso F V).hom
      = ModuleCat.ofHom (Submodule.mkQ
          (ContinuousCohomology.normSubmodule (F.residualRep V))) :=
    ContinuousCohomology.tateZeroπ_comp_tateCohomologyZeroIso_hom (F.residualRep V)
  rw [hV]
  rw [ContinuousCohomology.tateZeroπ, UNFlexibleFamily.tateZeroSubTransition,
    unLayerTateZeroIso]
  have key : ModuleCat.ofHom (Submodule.mkQ
          (ContinuousCohomology.normSubmodule (F.residualRep V)))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (F.residualInvariantsTransition h)
            (F.residualNormSubmodule_le_comap h))
      = ModuleCat.ofHom (F.residualInvariantsTransition h)
        ≫ ModuleCat.ofHom (Submodule.mkQ
            (ContinuousCohomology.normSubmodule (F.residualRep U))) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  rw [← Category.assoc, key, Category.assoc]

end ClassFieldTheory
