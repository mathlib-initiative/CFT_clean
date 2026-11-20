/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepLayerPPartIso

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Part 10: deflation-side (`i ≤ 0`) naturality in `U` of the layerwise `p`-primary iso

Deflation-compatibility half of Step 3 of the abstract duality theorem
(blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8578–8580).  This
module packages the per-`U` layerwise coefficient-side `p`-primary isomorphism
`TateCohomology.layerPPrimaryIso` (`layerPPrimaryQMap`, from
`CFT/Duality/HomRepLayerPPartIso.lean`, `dual-5-1-2-3-2-2`) as **natural in `U`
along the deflation transition maps** in nonpositive degrees `i ≤ 0` — the
inverse-limit direction consumed by `dual-5-1-2-3-3`.

## Main declaration (namespace `TateCohomology`)

* `TateCohomology.layerPPrimaryQMap_deflation_naturality` — for `V ≤ U` open normal
  (both with `A^V = A`, `A^U = A`) and `i ≤ 0`, the square
  ```
    Ĥⁱ(G/V, Hom(A/T_{p'},C)^V)(p) --deflP--> Ĥⁱ(G/U, Hom(A/T_{p'},C)^U)(p)
         | layerPPrimaryQMap V                     | layerPPrimaryQMap U
    Ĥⁱ(G/V, Hom(A,C)^V)(p)       --deflP--> Ĥⁱ(G/U, Hom(A,C)^U)(p)
  ```
  commutes, where `deflP` is the `p`-primary restriction (`primaryComponentMap`)
  of the deflation transition `tateProfiniteTransition` on the finite-layer Tate
  groups of the coefficient reps `homRep(A/T_{p'})C`, `homRep A C`.

## Route

Both `layerPPrimaryQMap U` and `layerPPrimaryQMap V` are `primaryComponentMap` of
the finite-Tate functoriality of `qStarU = (quotientToInvariantsFunctor ·).map
(qStar p hp A C)` — the SAME fixed `Rep ℤ G` morphism `qStar` pushed through the
coefficient functor.  So the square reduces to **naturality of the deflation
transition in the coefficient rep**, already packaged fully proved on `main` as
the natural transformation `ContinuousCohomology.tateProfiniteDiagramNatTrans`
(`CFT/ProfiniteCohomology/TateFunctor.lean`), and then restricting to `p`-primary
components via `primaryComponentMap` composition-functoriality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

section DeflationNaturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **Deflation-side (`i ≤ 0`) naturality of the layerwise `p`-primary map.**
For comparable open normal subgroups `V ≤ U` and `i ≤ 0`, the deflation
transition maps of the coefficient reps `Hom(A/T_{p'},C)` (source) and
`Hom(A,C)` (target) commute, on `p`-primary components, with the layerwise
`p`-primary map `layerPPrimaryQMap` induced by `q*`.

The underlying (non-`p`-primary) square is the naturality of the coefficient
natural transformation `tateProfiniteDiagramNatTrans` (of the fixed `Rep ℤ G`
morphism `q* = qStar`) along the deflation inverse system; restriction to
`p`-primary components is `primaryComponentMap` composition-functoriality. -/
-- blueprint.tex dual:abstract (ii) Step 3 (deflation-side naturality in U, i≤0)
theorem layerPPrimaryQMap_deflation_naturality [Module.Finite ℤ A.V]
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    (layerPPrimaryQMap p hp A C U i).comp
        (primaryComponentMap
          (tateProfiniteTransition (homRep (quotientByPrimeToPTorsion p hp A) C)
            hVU i hi).hom.toAddMonoidHom p)
      = (primaryComponentMap
          (tateProfiniteTransition (homRep A C) hVU i hi).hom.toAddMonoidHom p).comp
          (layerPPrimaryQMap p hp A C V i) := by
  -- Naturality of the coefficient natural transformation of `qStar` along the
  -- deflation inverse system, at the poset morphism `V ⟶ U`.  The naturality
  -- statement is *definitionally* the categorical transition/coefficient square
  -- below (`.map (homOfLE …) = tateProfiniteTransition …` and
  -- `.app U = (tateCohomologyFunctor i).map (fixedRepMap …)` are `rfl`), and
  -- `(homRepLayerSES …).f = fixedRepMap (homRep …) (homRep …) (qStar …) …`.
  have key :
      tateProfiniteTransition (homRep (quotientByPrimeToPTorsion p hp A) C) hVU i hi
          ≫ (_root_.tateCohomologyFunctor i).map (homRepLayerSES p hp A C U).f
        = (_root_.tateCohomologyFunctor i).map (homRepLayerSES p hp A C V).f
          ≫ tateProfiniteTransition (homRep A C) hVU i hi :=
    (tateProfiniteDiagramNatTrans
      (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
      (qStar p hp A C) i hi).naturality (homOfLE (show V ≤ U from hVU))
  -- Reduce the square to the underlying pointwise identity coming from `key`.
  ext x
  have hx := congrArg
    (fun m : (_root_.tateCohomologyFunctor i).obj (homRepLayerSES p hp A C V).X₁ ⟶
        (_root_.tateCohomologyFunctor i).obj (homRepLayerSES p hp A C U).X₂ =>
        m.hom x.val) key
  exact hx

end DeflationNaturality

end TateCohomology
