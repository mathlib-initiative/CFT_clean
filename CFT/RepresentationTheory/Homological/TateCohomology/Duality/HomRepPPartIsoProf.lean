/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteDeflationLimPass

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepLayerPPartIsoDeflationNat


/-!
# Part 10: the coefficient-side `p`-primary iso via `q*`, profinite regime `i ≤ 0`

Profinite (nonpositive-degree) companion of
`CFT/Duality/HomRepPPartIsoDisc.lean` (the discrete regime `i ≥ 1`).  Together
they cover all degrees `i` of Step 3 of the abstract duality theorem
(blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8574–8580): for a
finitely generated discrete `A : Rep ℤ G` (`G` profinite), a coefficient rep
`C`, and a prime `p`, the coefficient pullback map
`q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)` (`TateCohomology.qStar`) induces a `p`-primary
**isomorphism** on the profinite `p`-Sylow subgroups of the deflation-limit Tate
groups
`Ĥⁱ(G, Hom(A ⧸ T_{p'}, C))(p) ≅ Ĥⁱ(G, Hom(A,C))(p)` in every degree `i ≤ 0`.

## Route (the faithful blueprint deflation limit-passage)

The global-LES route that works on the A-side
(`CFT/Duality/PrimeToPTorsionPPartIsoProf.lean`) is **infeasible** here: the
nonpositive profinite Tate LES needs `[Module.Finite ℤ]` on all three terms, but
`homRep A C` is Pontryagin-dual-shaped (not module-finite) when `C` is
`p`-divisible.  The blueprint (blueprint.tex:8560–8564) instead prescribes working
**layerwise** and passing to the limit along the **deflation inverse limit** for
`i ≤ 0`.

That limit-passage is packaged generically in
`CFT/Duality/ProfiniteDeflationLimPass.lean` as
`TateCohomology.tateProfiniteDeflationPSylowIso`: for `i ≤ 0` and a morphism
`f : A ⟶ B` of discrete reps (no module-finiteness on either side) whose
finite-layer Tate `p`-primary maps are all **bijective**, `f` induces an
`AddEquiv` on the profinite `p`-Sylow subgroups of the deflation-limit Tate
groups.  (Bijectivity of the layer maps is what removes any need for the
finite/compact-layer input — see the module doc of `ProfiniteDeflationLimPass`.)

This module is the duality-local **assembly**: instantiate that lemma at
`f = qStar p hp A C`, supplying the layerwise bijectivity from `layerPPrimaryIso`
(`CFT/Duality/HomRepLayerPPartIso.lean`, all `i`, only `Module.Finite ℤ A.V`).
The only glue is the identification
`deflationLayerPPrimaryMap _ _ (qStar …) p U i = layerPPrimaryQMap p hp A C U i`,
which holds because
`fixedRepMap (homRep (A⧸T_{p'}) C) (homRep A C) (qStar …) U = (homRepLayerSES …).f`
(both are `(quotientToInvariantsFunctor U).map (qStar …)`, i.e. `qStarU`).

## Reuse

* `tateProfiniteDeflationPSylowIso` / `deflationLayerPPrimaryMap`
  (`CFT/Duality/ProfiniteDeflationLimPass.lean`).
* `layerPPrimaryQMap` (`_injective` / `_surjective`)
  (`CFT/Duality/HomRepLayerPPartIso.lean`).
* `qStar` / `isDiscrete_homRep_quotientByPrimeToPTorsion` / `homRep_finite_hV2`
  (`CFT/Duality/HomRepPrimeToPTorsion.lean`, `CFT/Duality/TopologicalPairing.lean`).
* `homRepLayerSES` / `qStarU` (`CFT/Duality/HomRepLayerSES.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

section IsoProf

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

omit [TotallyDisconnectedSpace G] in
/-- **The layer `p`-primary map of `q*` is bijective**, phrased as the
`deflationLayerPPrimaryMap` that `tateProfiniteDeflationPSylowIso` consumes.  This
is the identification of the general-`f` layer `p`-primary map (instantiated at
`f = qStar`) with the `qStar`-specific `layerPPrimaryQMap`, whose bijectivity is
`layerPPrimaryQMap_injective` / `layerPPrimaryQMap_surjective`
(`CFT/Duality/HomRepLayerPPartIso.lean`, `dual-5-1-2-3-2`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (layerwise q* p-primary iso, deflation regime)
theorem qStar_deflationLayerPPrimaryMap_bijective [Module.Finite ℤ A]
    (U : OpenNormalSubgroup G) (i : ℤ) :
    Function.Bijective (deflationLayerPPrimaryMap
      (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C) (qStar p hp A C) p U i) := by
  -- the layer `p`-primary lemmas need the `hV2`-pinned finiteness on `A`.
  have := homRep_finite_hV2 A
  -- `fixedRepMap … (qStar …) U = (homRepLayerSES …).f`: both are
  -- `(quotientToInvariantsFunctor U).map (qStar …)` (`qStarU`).
  have hf : fixedRepMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
      (qStar p hp A C) (U : Subgroup G) = (homRepLayerSES p hp A C U).f := by
    change fixedRepMap _ _ _ _ = (ShortComplex.cokernelSequence (qStarU p hp A C U)).f
    rw [ShortComplex.cokernelSequence_f]; rfl
  -- `layerPPrimaryQMap` is bijective; unfold both to the same
  -- `primaryComponentMap (…map (homRepLayerSES.f)…) p`.
  have hb : Function.Bijective (layerPPrimaryQMap p hp A C U i) :=
    ⟨layerPPrimaryQMap_injective p hp A C U i, layerPPrimaryQMap_surjective p hp A C U i⟩
  unfold deflationLayerPPrimaryMap
  unfold layerPPrimaryQMap at hb
  rw [hf]
  exact hb

/-- **The coefficient-side `p`-primary isomorphism via `q*`, profinite regime
`i ≤ 0`.**  For a finitely generated discrete `A : Rep ℤ G` (`G` profinite), a
coefficient rep `C`, and a prime `p`, the pullback
`q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)` induces a `p`-primary isomorphism on the
profinite `p`-Sylow subgroups of the deflation-limit Tate groups
`Ĥⁱ(G, Hom(A ⧸ T_{p'}, C))(p) ≃+ Ĥⁱ(G, Hom(A,C))(p)` in every degree `i ≤ 0`.

Obtained by instantiating the generic deflation limit-passage
`tateProfiniteDeflationPSylowIso` at `f = qStar` with the layerwise bijectivity
`qStar_deflationLayerPPrimaryMap_bijective` (from `layerPPrimaryQMap`).  Together
with the discrete sibling `coeffPPrimaryIsoDisc` (`i ≥ 1`) this covers all `i`. -/
-- blueprint.tex dual:abstract (ii) Step 3
-- (coefficient-side p-primary iso via q*, profinite regime i≤ 0)
noncomputable def coeffPPrimaryIsoProf [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) (i : ℤ) (hi : i ≤ 0) :
    abelianProfinitePSylow p ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)
      ≃+ abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i) :=
  tateProfiniteDeflationPSylowIso
    (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C) (qStar p hp A C) p hp
    (isDiscrete_homRep_quotientByPrimeToPTorsion p hp A C hA hC) i hi
    (fun U => qStar_deflationLayerPPrimaryMap_bijective p hp A C U i)

end IsoProf

end TateCohomology
