/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone


/-!
# Part 9: the flexibility-cone leg → genuinely-exact finite-layer `tateδ` bridge

Task `profinite-cup-8-6-1-1-2-1` (prerequisite of `profinite-cup-8-6-1-1-2`, the
level-compact negative-side core of the first-variable δ-compatibility).

The negative-range peel `ClassFieldTheory.tateδLESNeg_comp_π`
(`TateLESBoundaryPeel.lean`) rewrites `tateδLESNeg … ≫ tateProfiniteπ A' (n+1) V`,
at a level `V` in the cofinal `unNormImageSurjProperty A A'' j` subcategory, into
the flexibility-cone form whose genuine finite-layer factor is
`unSurjColumnδFlex' A' A A'' i j hij hexact hmono V hV n` post-composed with the
layerwise inclusion `(flexibleFamilyResidual …).inclusion V` (bridging the
residual-cohomology codomain `A'(V)` to the fixed-point codomain `(A')^V`).

This module identifies that peeled leg with the **genuinely-exact finite-layer
Tate connecting map** `TateCohomology.δ` of the level-`V` layer SES, so that
the level-compact negative-side core (`profinite-cup-8-6-1-1-2`) and its
per-layer δ-Leibniz consumer (`profinite-cup-8-6-1-1-2-2`) can consume a genuine
`TateCohomology.δ`, exactly as the f.g. proof
`profiniteCup_compat_delta_fst_fg_perU_fine` consumes
`TateCohomology.δ (layerShortExact SA … V) (i-1)`.

## Which finite-layer SES is genuinely exact (blueprint `cf:tate-les-lc`)

**IMPORTANT — the exact finite-layer SES here is the universal-norm column, NOT
the fixed-point sequence.**  Blueprint.tex L7476 (proof of `cf:tate-les-lc`)
states this explicitly:

> "We do *not* claim that `0 → (A')^U → A^U → (A'')^U → 0` is exact at the finite
> layers — taking `U`-invariants is only left exact and the right-hand map need
> not be surjective."

and (L7433–7440) the finite-layer SES used to build the connecting map is the
**universal-norm column**

  `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`   (`unSurjColumn A A'' j V`),

which is short exact *precisely because* `V` lies in the cofinal
`UNNormImageSurjAt` subcategory (`unSurjColumn_shortExact`); the surjectivity
hypothesis `UNNormImageSurjAt A A'' j V` is surjectivity of
`\UN_V(A) → \UN_V(A'')` (`unNormImageMap`), *not* of `A^V → (A'')^V`.  Its
finite-group Tate connecting map is `unSurjColumnδ = tateδ (unSurjColumn_shortExact …)`
(`UNSurjectivityColumnBoundary.lean`), and `unSurjColumnδFlex'` is exactly that
map post-composed with the target `A'(V)`-layer iso.  So the bridge below is the
genuine identity of connecting maps, with the coefficient reconciliation made
explicit through the same layer iso `unSurjColumnResidualLayerRepIso` and residual
inclusion `flexibleFamilyResidual.inclusion` the peel already uses.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The flexibility-cone leg → genuinely-exact finite-layer `tateδ` bridge.**
For a left-exact sequence `0 → A' →ⁱ A →ʲ A''`, degrees `n, n+1`, and a level `V`
in the cofinal `UNNormImageSurjAt` subcategory, the peeled boundary leg
`unSurjColumnδFlex' … V hV n` post-composed with the residual inclusion
`(flexibleFamilyResidual …).inclusion V` (as it appears in
`tateδLESNeg_comp_π`) equals the finite-group Tate connecting map
`TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) n` of the genuinely
short-exact universal-norm layer column `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`,
post-composed with the *explicit* coefficient bridge
`(unSurjColumnResidualLayerRepIso …).inv ≫ (flexibleFamilyResidual …).inclusion V`
— the canonical inclusion `A'(V) = (unSurjColumn A A'' j V).X₁ ⊆ (A')^V` on the
level-`V` layer, mapped through `tateCohomologyFunctor (n+1)`.

This is the genuine identity of connecting maps needed by
`profinite-cup-8-6-1-1-2`; both sides are morphisms of Tate cohomology objects and
the equality is the one that makes the level-compact `tateδLES` peel to the
finite-layer `TateCohomology.δ` of the (universal-norm) layer SES.  See the
module docstring: the fixed-point sequence `0 → (A')^V → A^V → (A'')^V → 0` is
*not* the exact finite-layer SES (blueprint L7476); the universal-norm column is. -/
-- blueprint.tex cf:tate-les-lc(i) (peeled flexibility leg = finite-layer `tateδ` of `\UN` column)
theorem unSurjColumnδFlex'_comp_inclusion_eq_tateδ (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (hV : UNNormImageSurjAt A A'' j V) (n : ℤ) :
    unSurjColumnδFlex' A' A A'' i j hij hexact hmono V hV n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V)
      = (TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) n
          ≫ (tateCohomologyFunctor (n + 1)).map
              (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv)
        ≫ (tateCohomologyFunctor (n + 1)).map
              ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Combined-coefficient form of the finite-layer `tateδ` bridge.**  Same as
`unSurjColumnδFlex'_comp_inclusion_eq_tateδ` but with the two coefficient legs
fused, through `Functor.map_comp`, into a single map of the canonical layer
inclusion `A'(V) = (unSurjColumn A A'' j V).X₁ ⊆ (A')^V`.  This is the form the
level-compact negative-side core (`profinite-cup-8-6-1-1-2`) and its per-layer
δ-Leibniz consumer (`profinite-cup-8-6-1-1-2-2`) consume: the peeled leg is a
genuine `TateCohomology.δ` of the exact `\UN` layer column, post-composed
with one coefficient map into the fixed-point layer. -/
-- blueprint.tex cf:tate-les-lc(i) (fused coefficient form of the finite-layer `tateδ` bridge)
theorem unSurjColumnδFlex'_comp_inclusion_eq_tateδ' (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (hV : UNNormImageSurjAt A A'' j V) (n : ℤ) :
    unSurjColumnδFlex' A' A A'' i j hij hexact hmono V hV n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V)
      = TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv ≫
              (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) := by
  -- BUMP: A.1 — `rw [← Functor.map_comp]` no longer matches across the
  -- `residualRep V ≡ unResidualRepFaithful` middle-object seam; apply it as a term (translation 4).
  rw [unSurjColumnδFlex'_comp_inclusion_eq_tateδ]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun m => TateCohomology.δ (unSurjColumn_shortExact A A'' j V hV) n ≫ m)
      ((tateCohomologyFunctor (n + 1)).map_comp _ _).symm)

end ClassFieldTheory
