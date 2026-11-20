/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneUNColumnDeltaValue


/-!
# Part 9: the importable direct-route `δ`-value sub-lemma (phrased via `unSurjColumnδ`)

This module supplies the finite-layer boundary `δ`-value identity of the *direct
route* of the negative-one norm-image descent, phrased through the finite-layer
boundary leg `unSurjColumnδ` (`UNSurjectivityColumnBoundary.lean`) so that the
Step-2 core proof route can import and consume it directly.

The substantive Tate connecting-map computation is already carried, sorry-free,
by `tateδ_unLayerHomologyEquiv_negOne_unSurjColumn`
(`NegOneUNColumnDeltaValue.lean`), whose statement uses the underlying
`TateCohomology.δ (unSurjColumn_shortExact …) (-1)`.  Since

    `unSurjColumnδ A A'' j U h i  =  TateCohomology.δ (unSurjColumn_shortExact A A'' j U h) i`

*by definition* (see `unSurjColumnδ`), the boundary-leg phrasing below is the same
identity read through the consumer-facing name; the proof delegates to the
existing computation.

## Import discipline

Strictly BELOW `NegOneNormPreimageASubStep2` and `NegOneUniversalNormDescentML`:
imports only `UNSurjectivityColumnBoundary` (the `unSurjColumnδ` definition) and
`NegOneUNColumnDeltaValue` (whose transitive imports —
`NegOneUNBridgeRepresentative`, `NegOneCoreTateH0PullbackId`,
`UNSurjColumnResidualLayerTateH0` — all sit below that boundary and never touch
`NegOneNormPreimageASubStep2` nor any snake/ML apparatus).  This module therefore
does NOT reintroduce or depend on the deleted `NegOneNormImageGImageThread`.

## Blueprint provenance

blueprint.tex `cf:tate-les-lc(i)` / `cf:tate-les-lc-surj` (~7404–7470).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

open groupCohomology TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- blueprint.tex cf:tate-les-lc(i) (~7404–7470): direct-route δ-value, via `unSurjColumnδ`
/-- **Direct-route `δ`-value identity, phrased through the boundary leg
`unSurjColumnδ`.**

For the faithful surjectivity column `unSurjColumn A A'' j U`
(`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`) at a level `U` with
`h : UNNormImageSurjAt A A'' j U`, a genuine UN middle element
`xW' : \UN_U(A)` and its image `t := N_U(j)(xW') ∈ \UN_U(A'')` (norm-killed,
`ht`), the finite-layer boundary leg `unSurjColumnδ A A'' j U h (-1)` sends the
concrete `Ĥ⁻¹`-class `[t]` (formed via `unLayerHomologyEquiv A'' U (-1)` on the
negOne cocycle of `t`) to the transported `Ĥ⁰`-class `[c₀]`
(`unSurjColumnResidualLayerRepIso`-transport of `tateH0Class` of `i(c₀)`), with
the residual datum carried by an invariant `y : (S.X₁)ᴳ` whose `S.f`-image is the
seam norm `N_{G/U}(xW')` (`hc₀`) and whose underlying value is `i(c₀)` (`hy`).

This is `tateδ_unLayerHomologyEquiv_negOne_unSurjColumn` read through the
definitional equality `unSurjColumnδ A A'' j U h i = TateCohomology.δ (unSurjColumn_shortExact
A A'' j U h) i`; it exposes the identity in the consumer-facing boundary-leg
phrasing needed by the Step-2 core proof route. -/
theorem unSurjColumnδ_unLayerHomologyEquiv_negOne
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G)
    (h : UNNormImageSurjAt A A'' j U)
    (xW' : unLayerRep A U)
    (ht : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A'' U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A'' U)).hom
              ((unNormImageRepHom A A'' j U).hom xW')) = 0)
    (c₀ : (unResidualRepFaithful A' A A'' i j U).ρ.invariants)
    (y : ((unSurjColumn A A'' j U).X₁).ρ.invariants)
    (hy : (y.val.val.val : Rep.quotientToInvariants A U.toSubgroup)
        = (fixedRepMap A' A i U.toSubgroup).hom
            (c₀.val.val : Rep.quotientToInvariants A' U.toSubgroup))
    (hc₀ : (unSurjColumn A A'' j U).f.hom y.val
            = (unLayerRep A U).ρ.norm xW') :
    (unSurjColumnδ A A'' j U h (-1)).hom
        ((unLayerHomologyEquiv A'' U (-1)).symm
          (Submodule.Quotient.mk
            (unLayerNegOneCocycle A'' U ((unNormImageRepHom A A'' j U).hom xW') ht)))
      = (tateCohomologyFunctor 0).map
          (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
          (tateH0Class (unResidualRepFaithful A' A A'' i j U) c₀) :=
  -- `unSurjColumnδ A A'' j U h (-1) = TateCohomology.δ (unSurjColumn_shortExact …) (-1)`
  -- by the `@[implicit_reducible]` definition `unSurjColumnδ`
  tateδ_unLayerHomologyEquiv_negOne_unSurjColumn A' A A'' i j hij hexact hmono U h
    xW' ht c₀ y hy hc₀

end ClassFieldTheory
