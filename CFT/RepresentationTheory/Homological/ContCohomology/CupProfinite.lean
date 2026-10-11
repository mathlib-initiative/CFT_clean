/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.BilinearColimitDescent

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimitCont


/-!
# Part 7: the profinite cup product on continuous cohomology (clause (d))

This module carries out the **final assembly** for clause (d) of
`blueprint.tex \label{profinite-cohom:functor-limit}` /
`\label{profinite-cohom:colim}`: it **defines** the profinite cup product

    `Hᵖ_cont(G, A) × Hᵍ_cont(G, B) → Hᵖ⁺ᵍ_cont(G, A ⊗ B)`

on the continuous cohomology of a profinite group `G`, as the induced bilinear
map on the filtered-colimit apexes of the continuous finite-layer systems.

All the pieces are in place:

* the **generic bilinear filtered-colimit descent**
  `BilinearColimitDescent.bilinDesc` (`BilinearColimitDescent.lean`), which from
  two `ModuleCat k`-valued colimit witnesses and a diagonal-natural bilinear
  family of layer cups produces the induced bilinear map on the colimit apexes,
  with the factorisation `bilinDesc_ι`;

* the **transported continuous layer cups** `continuousLayerCup` and their
  diagonal naturality `continuousLayerCup_naturality` (`CupColimitCont.lean`),
  the bilinear family in exactly the shape consumed by the descent;

* the **colimit witness** `isColimit_finiteLayerCocone` (`Colimit.lean`) for the
  continuous finite-layer system `finiteLayerSystemCont A n`.

## The `ModuleCat`/`TopModuleCat` bridge

`bilinDesc` operates over `ModuleCat k`, whereas `finiteLayerCocone` and its
colimit witness are valued in `TopModuleCat k`. We therefore push the colimit
witness through the forgetful functor `forgetTopModuleCat k`: the underlying
module of a filtered colimit of topological modules is the module colimit, so the
forgetful image `(forgetTopModuleCat k).mapCocone (finiteLayerCocone A p)` is
again a colimit — recorded here as `isColimit_forgetFiniteLayerCocone`. Its proof
is immediate: `forgetTopModuleCat k = forget₂ (TopModuleCat k) (ModuleCat k)` is a
left adjoint (`TopModuleCat.indiscreteAdj`), hence preserves all colimits.

## Main definitions

* `isColimit_forgetFiniteLayerCocone` — the forgetful image of the finite-layer
  colimit cocone is a colimit in `ModuleCat k` (the left adjoint
  `forgetTopModuleCat k` preserves the colimit).
* `profiniteCup A B p q` — the **profinite cup product** on continuous
  cohomology, `bilinDesc` applied to the forgetful colimit witnesses and the
  transported continuous layer cups.
* `profiniteCup_continuousInf` — the **factorisation compatibility** (the diagram
  of clause (d)): `profiniteCup` on classes inflated from a finite layer `G ⧸ U`
  via `continuousInf` equals the inflation of the continuous layer cup, i.e.
  `bilinDesc_ι` for the continuous coprojections.

-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Rep
open ContinuousCohomology.BilinearColimitDescent

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section Witness

variable (A : Rep k G)

/-- The **forgetful colimit witness**: applying the forgetful functor
`forgetTopModuleCat k` to the continuous finite-layer colimit cocone
`finiteLayerCocone A p` (a colimit in `TopModuleCat k` by
`isColimit_finiteLayerCocone`) yields a colimit cocone in `ModuleCat k` over the
forgotten system `finiteLayerSystemCont A p ⋙ forgetTopModuleCat k`.

Mathematically this is the statement that the underlying module of a filtered
colimit of topological modules is the module colimit. It is immediate because
`forgetTopModuleCat k = forget₂ (TopModuleCat k) (ModuleCat k)` is a left adjoint
(`TopModuleCat.indiscreteAdj`), hence preserves all colimits: apply
`isColimitOfPreserves` to the `TopModuleCat` colimit witness
`isColimit_finiteLayerCocone`. -/
-- blueprint.tex profinite-cohom:colim (ModuleCat/TopModuleCat colimit bridge)
noncomputable def isColimit_forgetFiniteLayerCocone (hA : IsDiscrete A) (p : ℕ) :
    IsColimit ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A p)) :=
  -- `forgetTopModuleCat k = forget₂ (TopModuleCat k) (ModuleCat k)` is a left
  -- adjoint (`TopModuleCat.indiscreteAdj`), hence preserves all colimits; apply
  -- it to the `TopModuleCat` colimit witness `isColimit_finiteLayerCocone`.
  isColimitOfPreserves (forgetTopModuleCat k) (isColimit_finiteLayerCocone A hA p).some

end Witness

section Cup

variable (A B : Rep k G)

/-- **The profinite cup product** on continuous cohomology (clause (d) of
`profinite-cohom:functor-limit`):

    `Hᵖ_cont(G, A) × Hᵍ_cont(G, B) → Hᵖ⁺ᵍ_cont(G, A ⊗ B)`,

expressed as a `k`-bilinear map on the underlying modules of the continuous
cohomology groups. It is the induced map on the filtered-colimit apexes, obtained
by feeding the generic bilinear descent `bilinDesc` the two forgetful colimit
witnesses `isColimit_forgetFiniteLayerCocone` and the transported continuous
layer cups `continuousLayerCup` together with their diagonal naturality
`continuousLayerCup_naturality`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (the profinite cup product)
noncomputable def profiniteCup (hA : IsDiscrete A) (hB : IsDiscrete B) (p q : ℕ) :
    (forgetTopModuleCat k).obj (continuousCohomology p (discreteModel A)) →ₗ[k]
      (forgetTopModuleCat k).obj (continuousCohomology q (discreteModel B)) →ₗ[k]
        (forgetTopModuleCat k).obj
          (continuousCohomology (p + q) (discreteModel (A ⊗ B : Rep k G))) :=
  bilinDesc (cH := (forgetTopModuleCat k).mapCocone (finiteLayerCocone (A ⊗ B) (p + q)))
    (isColimit_forgetFiniteLayerCocone A hA p)
    (isColimit_forgetFiniteLayerCocone B hB q)
    (fun U => continuousLayerCup A B U p q)
    (fun {_ _} f x y => continuousLayerCup_naturality p q f x y)

/-- **Factorisation compatibility of the profinite cup** (the diagram of clause
(d)): applying `profiniteCup` to two classes inflated from a common finite layer
`G ⧸ U` along the continuous inflations `continuousInf` equals the inflation of
their continuous layer cup `continuousLayerCup`. This is precisely `bilinDesc_ι`
for the continuous finite-layer colimit coprojections, exhibiting `profiniteCup`
as the descent of the layer cups through the inflation direct system. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (cup/inflation compatibility)
theorem profiniteCup_continuousInf (hA : IsDiscrete A) (hB : IsDiscrete B) (p q : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ)
    (u : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U))
    (u' : (forgetTopModuleCat k).obj ((finiteLayerSystemCont B q).obj U)) :
    profiniteCup A B hA hB p q
        (((forgetTopModuleCat k).map (continuousInf (discreteModel A) p
          (U.unop : Subgroup G))).hom u)
        (((forgetTopModuleCat k).map (continuousInf (discreteModel B) q
          (U.unop : Subgroup G))).hom u')
      = ((forgetTopModuleCat k).map (continuousInf (discreteModel (A ⊗ B : Rep k G)) (p + q)
          (U.unop : Subgroup G))).hom
          (continuousLayerCup A B U p q u u') :=
  bilinDesc_ι (cH := (forgetTopModuleCat k).mapCocone (finiteLayerCocone (A ⊗ B) (p + q)))
    (isColimit_forgetFiniteLayerCocone A hA p)
    (isColimit_forgetFiniteLayerCocone B hB q)
    (fun U => continuousLayerCup A B U p q)
    (fun {_ _} f x y => continuousLayerCup_naturality p q f x y) U u u'

end Cup

end ContinuousCohomology
