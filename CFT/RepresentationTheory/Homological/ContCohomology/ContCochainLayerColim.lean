/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimHomology

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteDiscreteComparison


/-!
# Part 7 (P4a prerequisite): codomain colimit of the continuous-cochain system

This module gives the **codomain (`H`-side) colimit description**, in
`ModuleCat k`, of the degree-`n` evaluation of the continuous finite-layer
cochain system.

The starting point is the profinite colimit description already established in
`ContinuousCochain.lean`: `isColimit_finiteLayerCochainCocone_eval` shows the
degree-`n` cocone of the *discrete* finite-layer cochain system
`finiteLayerCochainSystem B` (objects `inhomogeneousCochains (Bᴺ)`) is a colimit
with apex `(contCochainComplex B).X n = contCochainSubmodule B n`.  Over each
**finite discrete** layer group `H' ⧸ N` the chain-level inclusion
`contCochainInclusion (Bᴺ)` is an isomorphism (`contCochainSubmodule_eq_top`,
`isIso_contCochainInclusion`), so the *continuous* finite-layer system
`contFiniteLayerCochainSystem B` (objects `contCochainComplex (Bᴺ)`) is naturally
isomorphic to the discrete one.  Transporting the colimit across this natural iso
gives the colimit for `contFiniteLayerCochainSystem B ⋙ eval n`, still with apex
`contCochainSubmodule B n`.

Finally we reindex cofinally along `restrictionIndexFunctor H`
(`restrictionIndexFunctor_final`) to obtain the colimit for
`hSideContCochainSystem A H ⋙ eval n`, with apex
`contCochainSubmodule (Rep.res H.subtype A) n` — the codomain half of the
finite-layer colimit comparison the P4a Route-A conjugation needs.

## Main results

* `ContinuousCohomology.isColimit_contFiniteLayerCochainCocone_eval` —
  `IsColimit` of the degree-`n` cocone for `contFiniteLayerCochainSystem B ⋙ eval n`
  with apex `contCochainSubmodule B n`, for discrete `B` over a profinite `H'`.
* `ContinuousCohomology.isColimit_hSideContCochainCodomainCocone` — the
  reindexed `IsColimit` cocone for `hSideContCochainSystem A H ⋙ eval n` with apex
  `contCochainSubmodule (Rep.res H.subtype A) n`, for `IsDiscrete A` and closed `H`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section Naturality

variable {k G H : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- **Naturality of the continuous-cochain inclusion under pull-back.** For a
continuous group hom `f : G →* H` and a coefficient morphism `φ : Rep.res f A' ⟶
B'`, the continuous cochain pull-back `contCochainsMap f hf φ` composed with the
inclusion `C^•(G,B') ↪ inhomogeneousCochains B'` equals the inclusion for `A'`
composed with the discrete pull-back `cochainsMap f φ`.  Both are, degreewise,
`(cochainsMap f φ).f n` applied to the underlying (continuous) cochain — the
continuous map is exactly its restriction. -/
-- blueprint.tex profinite-cohom:colim (inclusion is natural under κᵢ)
theorem contCochainsMap_comp_contCochainInclusion {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') :
    contCochainsMap f hf φ ≫ contCochainInclusion B'
      = contCochainInclusion A' ≫ groupCohomology.cochainsMap f φ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end Naturality

section ContFiniteLayerColim

variable {k H' : Type u} [CommRing k] [Group H'] [TopologicalSpace H']
  [IsTopologicalGroup H'] [CompactSpace H'] [TotallyDisconnectedSpace H']
  (B : Rep.{u} k H')

/-- **The inclusion natural transformation** from the continuous finite-layer
cochain system to the discrete one.  Its `U`-component is the chain-level
inclusion `contCochainInclusion (Bᵁ) : contCochainComplex (Bᵁ) ⟶
inhomogeneousCochains (Bᵁ)`; naturality is `contCochainsMap_comp_contCochainInclusion`
applied to the layer quotient map and the coefficient inclusion `fixedIncl`. -/
-- blueprint.tex profinite-cohom:colim, prop:colim-finite (continuous ↪ discrete layer system)
@[implicit_reducible]
noncomputable def contFiniteLayerCochainInclusion :
    contFiniteLayerCochainSystem B ⟶ finiteLayerCochainSystem B where
  app U := contCochainInclusion (Rep.quotientToInvariants B (U.unop : Subgroup H'))
  naturality U V f := by
    -- `f : U ⟶ V` in the opposite poset corresponds to `V.unop ≤ U.unop`.
    have h : (V.unop : Subgroup H') ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
    change contLayerInflationMap B h ≫
        contCochainInclusion (Rep.quotientToInvariants B (V.unop : Subgroup H'))
      = contCochainInclusion (Rep.quotientToInvariants B (U.unop : Subgroup H')) ≫
        cochainInflationMap B h
    rw [contLayerInflationMap, cochainInflationMap]
    exact contCochainsMap_comp_contCochainInclusion _ continuous_of_discreteTopology (fixedIncl h)

/-- Each component of `contFiniteLayerCochainInclusion` is an isomorphism: the
layer group `H' ⧸ U` is **finite discrete**, so `contCochainSubmodule (Bᵁ) n = ⊤`
(`isIso_contCochainInclusion`). -/
instance isIso_contFiniteLayerCochainInclusion_app (U : (OpenNormalSubgroup H')ᵒᵖ) :
    IsIso ((contFiniteLayerCochainInclusion B).app U) :=
  -- Only the discreteness of the layer `H' ⧸ U` is used.  `port-source` carried an unused
  -- `haveI : Finite (H' ⧸ U)` here, which `haveI` inlined away; spelling it `have` (the
  -- `haveILetI` linter's advice) kept it in the term and silently added a `[CompactSpace H']`
  -- parameter to this instance and to `contFiniteLayerCochainSystemIso`, breaking
  -- `layerTransport_core_cochain_identity`'s port-source statement.  Hence no `have` at all.
  isIso_contCochainInclusion (Rep.quotientToInvariants B (U.unop : Subgroup H'))

/-- The inclusion natural transformation is a **natural isomorphism**: continuous
and discrete finite-layer cochain systems agree, because each layer group is
finite discrete. -/
-- blueprint.tex profinite-cohom:colim, prop:colim-finite (the two layer systems agree)
@[implicit_reducible]
noncomputable def contFiniteLayerCochainSystemIso :
    contFiniteLayerCochainSystem B ≅ finiteLayerCochainSystem B :=
  haveI : IsIso (contFiniteLayerCochainInclusion B) := NatIso.isIso_of_isIso_app _
  asIso (contFiniteLayerCochainInclusion B)

/-- The degree-`n` cocone for the **continuous** finite-layer cochain system,
obtained by precomposing the degree-`n` colimit cocone of the discrete system
(`finiteLayerCochainCocone B`, apex `contCochainComplex B`) along the natural iso
`contFiniteLayerCochainSystemIso`.  Its apex is `contCochainSubmodule B n`. -/
-- blueprint.tex profinite-cohom:colim (degree-n cocone for the continuous layer system)
@[implicit_reducible]
noncomputable def contFiniteLayerCochainCocone_eval (n : ℕ) :
    Cocone (contFiniteLayerCochainSystem B ⋙
      HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
  (Cocone.precompose
    (Functor.isoWhiskerRight (contFiniteLayerCochainSystemIso B)
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).hom).obj
    ((HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapCocone
      (finiteLayerCochainCocone B))

/-- **Codomain colimit description of the continuous finite-layer cochain
system** (`profinite-cohom:colim`, continuous analogue of
`isColimit_finiteLayerCochainCocone_eval`).  For a discrete `B` over a profinite
`H'`, the degree-`n` cocone `contFiniteLayerCochainCocone_eval B n` — with apex
`contCochainSubmodule B n` — is a colimit in `ModuleCat k`.  It is the discrete
finite-layer colimit `isColimit_finiteLayerCochainCocone_eval` transported across
the natural iso `contFiniteLayerCochainSystemIso` (an iso because each finite
discrete layer has `contCochainSubmodule = ⊤`). -/
-- blueprint.tex profinite-cohom:colim, prop:colim-finite, triviality:sylow (2)
noncomputable def isColimit_contFiniteLayerCochainCocone_eval (n : ℕ) :
    IsColimit (contFiniteLayerCochainCocone_eval B n) :=
  (IsColimit.precomposeHomEquiv
      (Functor.isoWhiskerRight (contFiniteLayerCochainSystemIso B)
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)) _).symm
    (isColimit_finiteLayerCochainCocone_eval B n).some

end ContFiniteLayerColim

section HSideCodomain

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- The degree-`n` codomain cocone for the `H`-side continuous-cochain system,
obtained by whiskering the generic continuous finite-layer cocone
`contFiniteLayerCochainCocone_eval (Rep.res H.subtype A) n` along the reindexing
`U ↦ H ∩ U` (`restrictionIndexFunctor H`).  Its apex is
`contCochainSubmodule (Rep.res H.subtype A) n`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (codomain cocone)
@[implicit_reducible]
noncomputable def hSideContCochainCodomainCocone (hHc : IsClosed (H : Set G)) (n : ℕ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    Cocone (hSideContCochainSystem A H ⋙
      HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  (contFiniteLayerCochainCocone_eval (Rep.res H.subtype A) n).whisker
    (restrictionIndexFunctor H)

/-- **Codomain colimit description of the `H`-side continuous-cochain eval
system** (`triviality:sylow` (2), `prop:colim-finite`).  For a closed subgroup
`H ⊆ G` of a profinite group and a discrete `G`-module `A`, the degree-`n` cocone
`hSideContCochainCodomainCocone A H hHc n` — apex
`contCochainSubmodule (Rep.res H.subtype A) n` — is a colimit in `ModuleCat k`.
It is the generic continuous finite-layer colimit
`isColimit_contFiniteLayerCochainCocone_eval` for `Rep.res H.subtype A` over `↥H`,
transported along the cofinal reindexing `restrictionIndexFunctor H`
(`restrictionIndexFunctor_final`) via `Functor.Final.isColimitWhiskerEquiv`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def isColimit_hSideContCochainCodomainCocone
    (_hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    IsColimit (hSideContCochainCodomainCocone A H hHc n) := by
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H)
      (contFiniteLayerCochainCocone_eval (Rep.res H.subtype A) n)).symm
    (isColimit_contFiniteLayerCochainCocone_eval (Rep.res H.subtype A) n)

end HSideCodomain

end ContinuousCohomology
