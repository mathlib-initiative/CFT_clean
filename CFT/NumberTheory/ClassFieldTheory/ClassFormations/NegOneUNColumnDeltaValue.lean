/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneUNBridgeRepresentative

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneCoreTateH0PullbackId

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjColumnResidualLayerTateH0


/-!
# Part 9: the top-level `δ`-value identity for the UN-column surjectivity SES

This module assembles the last-mile `δ`-value identity of the finite-layer Tate
LES for the UN-column short exact sequence `unSurjColumn A A'' j U`
(blueprint `\label{cf:tate-les-lc-surj}`, ~7404–7470): the Tate connecting map
`tateδ (-1) : Ĥ⁻¹(\UN_U(A'')) → Ĥ⁰(A'(U))` sends the concrete negative-degree
class `[t]` of `t = N_U(j)(xW')` to the transported `Ĥ⁰`-class `[c₀]` of the
residual datum `i(c₀) = N_{G/U}(xW')`.

The proof is a real machine-checked reduction over the three strictly-smaller
children that this task depends on:

1. **BRIDGE-1** (`unLayerHomologyEquiv_symm_tateNegOneClass`,
   `NegOneUNBridgeRepresentative.lean`) rewrites the concrete
   `unLayerHomologyEquiv`-model class `[t]` into the abstract
   `groupCohomology.tateNegOneClass` model.
2. **`tateδ_tateNegOneClass`** (`CFT/Cup/TateExplicit.lean`, valid at the finite
   quotient group `G ⧸ U.toSubgroup`) delivers the closed connecting form
   `tateH0Class S.X₁ ⟨negSeamPullback hS ⟨mk t, _⟩, _⟩`.
3. **CORE** (`tateH0Class_negSeamPullback_unSurjColumn_eq`,
   `NegOneCoreTateH0PullbackId.lean`) rewrites that connecting representative to
   the supplied residual invariant `y` (the residual rep of `i(c₀)`), using the
   UN lift `xW'` with `N_{G/U}(xW') = i(c₀)`.
4. **BRIDGE-2** (`unSurjColumnResidualLayerRepIso_tateH0Class`,
   `UNSurjColumnResidualLayerTateH0.lean`) rewrites the target transported
   `Ĥ⁰`-class `[c₀]` into `tateH0Class S.X₁ y`, closing the goal by `rfl`.

## UN-corrected signature (gap (a))

Per the recorded gap-(a) resolution, the middle element is taken as
`xW' : unLayerRep A U` (`= layerUniversalNormsRep A U`), a genuine UN middle
element, so `t := (unNormImageRepHom A A'' j U).hom xW'` is a genuine `S.X₃`
element and `xW'` a genuine `S.X₂` lift.  The residual datum is carried by the
supplied invariant `y : (S.X₁)ᴳ` with `S.f y = N_{G/U}(xW')` (`hc₀`) and
underlying value `i(c₀)` (`hy`).

## Import discipline

Strictly BELOW `NegOneUniversalNormDescentML`: imports only the three child
modules (each of which sits below that boundary).  `tateδ_tateNegOneClass` lives
in `CFT/Cup/TateExplicit.lean`, also below the boundary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology Representation

namespace ClassFieldTheory

open groupCohomology TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- blueprint.tex cf:tate-les-lc-surj (~7404–7470) / cup:tate-explicit (Prop. 2.14, p = -1 seam)
/-- **The top-level `δ`-value identity for the UN-column surjectivity SES.**

For the faithful surjectivity column `unSurjColumn A A'' j U`
(`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`), a genuine UN middle element
`xW' : \UN_U(A)`, its image `t := N_U(j)(xW') ∈ \UN_U(A'') = S.X₃` (norm-killed,
`ht`), and residual datum carried by an invariant `y : (S.X₁)ᴳ` whose `S.f`-image
is the seam norm `N_{G/U}(xW')` (`hc₀`) and whose underlying value is the
residual representative `i(c₀)` (`hy`), the Tate connecting map `tateδ (-1)`
sends the concrete `Ĥ⁻¹`-class `[t]` (formed via `unLayerHomologyEquiv A'' U (-1)`
on the negOne cocycle of `t`) to the transported `Ĥ⁰`-class `[c₀]`
(`unSurjColumnResidualLayerRepIso`-transport of `tateH0Class` of `i(c₀)`).

Proof: BRIDGE-1 rewrite (`unLayerHomologyEquiv_symm_tateNegOneClass`) → the closed
connecting form `tateδ_tateNegOneClass` → CORE rewrite
(`tateH0Class_negSeamPullback_unSurjColumn_eq`) → BRIDGE-2 rewrite
(`unSurjColumnResidualLayerRepIso_tateH0Class`). -/
theorem tateδ_unLayerHomologyEquiv_negOne_unSurjColumn
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (h : UNNormImageSurjAt A A'' j U)
    (xW' : unLayerRep A U)
    (ht : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A'' U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A'' U)).hom
              ((unNormImageRepHom A A'' j U).hom xW')) = 0)
    (c₀ : (unResidualRepFaithful A' A A'' i j U).ρ.invariants)
    (y : ((unSurjColumn A A'' j U).X₁).ρ.invariants)
    (hy : (y.val.val.val : Rep.quotientToInvariants A U.toSubgroup)
        = (fixedRepMap A' A i U.toSubgroup).hom (c₀.val.val : Rep.quotientToInvariants A'
            U.toSubgroup))
    (hc₀ : (unSurjColumn A A'' j U).f.hom y.val
            = (unLayerRep A U).ρ.norm xW') :
    (TateCohomology.δ (unSurjColumn_shortExact A A'' j U h) (-1)).hom
        ((unLayerHomologyEquiv A'' U (-1)).symm
          (Submodule.Quotient.mk
            (unLayerNegOneCocycle A'' U ((unNormImageRepHom A A'' j U).hom xW') ht)))
      = (tateCohomologyFunctor 0).map
          (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
          (tateH0Class (unResidualRepFaithful A' A A'' i j U) c₀) := by
  -- 1. BRIDGE-1: concrete `[t]` ↝ abstract `tateNegOneClass`.
  --    via `congrArg` so the S.X₃ / `unLayerRep A'' U` defeq is handled at the
  --    application boundary rather than through a `rw` motive.
  refine (congrArg (TateCohomology.δ (unSurjColumn_shortExact A A'' j U h) (-1)).hom
    (unLayerHomologyEquiv_symm_tateNegOneClass A'' U
      ((unNormImageRepHom A A'' j U).hom xW') ht)).trans ?_
  -- 2. Closed connecting form for `tateδ (-1)` on the abstract class
  --    (`.trans` handles the `S.X₃` / `unLayerRep A'' U` defeq on the LHS).
  refine (groupCohomology.tateδ_tateNegOneClass (unSurjColumn_shortExact A A'' j U h)
    ((unNormImageRepHom A A'' j U).hom xW') ht).trans ?_
  -- 3. CORE: rewrite the connecting representative to the residual invariant `y`.
  refine (tateH0Class_negSeamPullback_unSurjColumn_eq A A'' j U h xW' ht y hc₀).trans ?_
  -- 4. BRIDGE-2: the target `[c₀]`-transport equals `tateH0Class S.X₁ y`.
  exact (unSurjColumnResidualLayerRepIso_tateH0Class A' A A'' i j hij hexact hmono U c₀ y hy).symm

end ClassFieldTheory
