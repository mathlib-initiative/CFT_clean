/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContCochainLayerColim

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCochainId


/-!
# Part 7 (P3, codomain side): the H-side full colimit-comparison iso

This module assembles the **codomain-side full colimit-comparison iso** for the
Route-A conjugation:

  `hSideOrdinaryColimHomologyIso A H hHc hA n :
     colimit (hSideOrdinarySystem A H n)
       ≅ Hⁿ(colimit (hSideContCochainSystem A H))`.

It glues three already-established pieces:

1. `colim.mapIso (hSideBridgeNatIso A H hHc n).symm :
     colimit (hSideOrdinarySystem A H n) ≅ colimit (hSideLayerSystem A H hHc n)`
   — the colimit of the layer bridge natural iso (`LayerTransportCochainId.lean`).
2. `hSideLayerColimHomologyIso A H hHc hA n :
     colimit (hSideLayerSystem A H hHc n)
       ≅ Hⁿ(contCochainComplex (Rep.res H.subtype A))`
   (`LayerTransportColimHomology.lean`).
3. The **apex iso** `hSideContCochainColimApexIso A H hHc hA :
     colimit (hSideContCochainSystem A H) ≅ contCochainComplex (Rep.res H.subtype A)`
   built here at the *chain-complex level* (the missing glue): the chain-level
   colimit cocone `finiteLayerCochainCocone (res A)` with apex
   `contCochainComplex (res A)` (a colimit by `isColimit_finiteLayerCochainCocone`),
   precomposed along the chain-level natural iso `contFiniteLayerCochainSystemIso`
   relating the continuous and discrete finite-layer cochain systems
   (`ContCochainLayerColim.lean`), then reindexed cofinally along
   `restrictionIndexFunctor H` (`restrictionIndexFunctor_final`).  Applying
   `homologyFunctorN n` to it and composing gives the full iso.

This mirrors the construction pattern of `hSideLayerColimHomologyIso` verbatim,
one level up (chain complexes rather than degree-`n` homology).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section HSideOrdinary

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **The chain-level H-side continuous-cochain colimit apex iso**
(`triviality:sylow` (2), `prop:colim-finite`, `profinite-cohom:colim`).

The filtered colimit over `U ⊴ G` of the H-side continuous finite-layer cochain
system `hSideContCochainSystem A H = restrictionIndexFunctor H ⋙
contFiniteLayerCochainSystem (Rep.res H.subtype A)` is identified, at the level of
cochain complexes, with the continuous cochain complex `contCochainComplex
(Rep.res H.subtype A)` of `↥H`:

  `colimit (hSideContCochainSystem A H) ≅ contCochainComplex (Rep.res H.subtype A)`.

This is the chain-level analogue of `hSideLayerColimHomologyIso`, built from the
same three ingredients: the chain-level finite-layer colimit cocone
`finiteLayerCochainCocone (res A)` (a colimit by
`isColimit_finiteLayerCochainCocone`), the natural iso
`contFiniteLayerCochainSystemIso` between the continuous and discrete
finite-layer cochain systems (each finite discrete layer has
`contCochainSubmodule = ⊤`), and the cofinal reindexing
`restrictionIndexFunctor H`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def hSideContCochainColimApexIso (hHc : IsClosed (H : Set G))
    (hA : IsDiscrete A) :
    colimit (hSideContCochainSystem A H) ≅ contCochainComplex (Rep.res H.subtype A) := by
  -- `hHc` is part of the `port-source` signature, but compactness of `H` is no longer used:
  -- `contFiniteLayerCochainSystemIso` takes no `CompactSpace` (see its instance in
  -- `ContCochainLayerColim.lean`).  Kept, and silenced with a use (TechDebt.md Part II §21).
  have _ := hHc
  -- Chain-level colimit cocone over the *discrete* finite-layer cochain system,
  -- apex `contCochainComplex (res A)`.
  have hcoch := (isColimit_finiteLayerCochainCocone (Rep.res H.subtype A)
    (isDiscrete_res A H hA)).some
  -- Precompose along the continuous/discrete finite-layer bridge iso to a colimit
  -- over `contFiniteLayerCochainSystem (res A)`, with the same apex.
  have hpre : IsColimit
      ((Cocone.precompose (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom).obj
        (finiteLayerCochainCocone (Rep.res H.subtype A))) :=
    (IsColimit.precomposeHomEquiv (contFiniteLayerCochainSystemIso (Rep.res H.subtype A))
      _).symm hcoch
  -- Whisker along the cofinal reindexing `U ↦ H ∩ U` to reach
  -- `hSideContCochainSystem A H` (definitionally equal diagram).
  have hwhisk : IsColimit
      (((Cocone.precompose (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom).obj
        (finiteLayerCochainCocone (Rep.res H.subtype A))).whisker
        (restrictionIndexFunctor H)) :=
    (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H) _).symm hpre
  -- Compare with the tautological colimit cocone of `hSideContCochainSystem`.
  exact (colimit.isColimit (hSideContCochainSystem A H)).coconePointUniqueUpToIso hwhisk

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
set_option backward.isDefEq.respectTransparency false in
/-- Layer component of `hSideContCochainColimApexIso`: the colimit insertion at `j`
followed by the comparison iso is the continuous/discrete bridge followed by the
finite-layer cocone leg at `H ∩ j`.  Consumers rewrite with this instead of unfolding
the `coconePointUniqueUpToIso` construction. -/
theorem ι_hSideContCochainColimApexIso_hom (hHc : IsClosed (H : Set G)) (hA : IsDiscrete A)
    (j : (OpenNormalSubgroup G)ᵒᵖ) :
    colimit.ι (hSideContCochainSystem A H) j ≫ (hSideContCochainColimApexIso A H hHc hA).hom
      = (contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app
            ((restrictionIndexFunctor H).obj j)
          ≫ (finiteLayerCochainCocone (Rep.res H.subtype A)).ι.app
              ((restrictionIndexFunctor H).obj j) := by
  simp only [hSideContCochainColimApexIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j

/-- **H-side full colimit-comparison iso (Route-A glue, codomain side)**
(`triviality:sylow` (2), `prop:colim-finite`, `profinite-cohom:colim`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the filtered colimit over `U ⊴ G` of the ordinary codomain-side
system `hSideOrdinarySystem A H n` (`U ↦ Hⁿ(H/(H∩U), (res A)^{H∩U})`) is
identified with the degree-`n` homology of the filtered colimit of the H-side
continuous finite-layer cochain complexes:

  `colimit (hSideOrdinarySystem A H n)
     ≅ Hⁿ(colimit (hSideContCochainSystem A H))`.

Constructed by composing (1) the colimit of the layer bridge natural iso
`hSideBridgeNatIso`, (2) `hSideLayerColimHomologyIso`, and (3) the homology of the
chain-level apex iso `hSideContCochainColimApexIso`.  This is the codomain half of
the finite-layer colimit-comparison the Route-A conjugation needs. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def hSideOrdinaryColimHomologyIso (hHc : IsClosed (H : Set G))
    (hA : IsDiscrete A) (n : ℕ) :
    colimit (hSideOrdinarySystem A H n) ≅
      (homologyFunctorN (k := k) n).obj (colimit (hSideContCochainSystem A H)) :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  (colim.mapIso (hSideBridgeNatIso A H hHc n).symm)
    ≪≫ hSideLayerColimHomologyIso A H hHc hA n
    ≪≫ ((homologyFunctorN (k := k) n).mapIso
          (hSideContCochainColimApexIso A H hHc hA)).symm

end HSideOrdinary

end ContinuousCohomology
