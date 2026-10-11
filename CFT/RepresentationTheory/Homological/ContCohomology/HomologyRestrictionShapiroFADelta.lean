/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroMidSES

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# FA δ-square for the two-factor Shapiro homology `indIso` δ split

Factor #1 (FA) δ-square of the two-factor decomposition of the homology-side Shapiro
`indIso` δ-naturality theorem (`groupHomology.indIso_naturality_δ`).

With `P' := (Rep.resFunctor S.subtype).mapProjectiveResolution (barResolution k G)` and

  `cA C := (inhomogeneousChainsIso (ind S.subtype C)).hom`
          `  ≫ (coinvariantsTensorResProjectiveResolutionIso S C (barResolution k G)).inv`

the *first factor* of Shapiro's iso `(indIso S C n).hom` is `FA C n := homologyMap (cA C) n`.

The chain map `cA C` is natural in `C` (this is `indIso_chainNaturality`,
`HomologyRestrictionShapiroDesc.lean`).  Assembling the components `cA S₀.X₁, cA S₀.X₂,
cA S₀.X₃` into a
morphism of short exact sequences of chain complexes

  `Φ : (S₀.map (Rep.indFunctor k S.subtype)).map (groupHomology.chainsFunctor k G)`
        `  ⟶ midShortComplex S₀`

(source short-exact via `groupHomology.map_chainsFunctor_shortExact hInd`; target short-exact
via `midShortComplex_shortExact`) and invoking the general homological-algebra naturality
`HomologicalComplex.HomologySequence.δ_naturality` gives the FA δ-square

  `groupHomology.δ hInd i j hij ≫ FA S₀.X₁ j = FA S₀.X₃ i ≫ δMid i j hij`,

where `δMid := (midShortComplex_shortExact S₀ hS₀).δ` is the connecting map of the mid SES.

-- blueprint.tex foundations:shapiro (Prop 1.13)
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G]

-- We use the `Classical` `DecidableEq G` instance (via `open Classical in`) to match the
-- instance baked into `indIso_chainNaturality`; otherwise the FA δ-square `exact` faces two
-- distinct `DecidableEq G` instances and the defeq check whnf-loops on the resolution term.
open Classical in
/-- **The natural Shapiro FA chain map**, degreewise `cA C` above: the outer
`inhomogeneousChainsIso` of `ind S.subtype C` composed with the inverse of the
`coinvariantsTensorResProjectiveResolutionIso` for the restricted bar resolution.  Its
`homologyMap` is the first factor `FA C n` of `(indIso S C n).hom`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable abbrev shapiroFAChainMap (S : Subgroup G) (C : Rep.{u} k S) :
    groupHomology.inhomogeneousChains (Rep.ind.{_, _, _, u} S.subtype C)
      ⟶ (resBarResolution S).complex.coinvariantsTensorObj C :=
  (groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
    ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
        (barResolution k G)).inv

open Classical in
/-- **FA δ-square.**  The `homologyMap` of the natural Shapiro FA chain map intertwines the
group-homology connecting map `δ hInd` of the induced short exact sequence with the connecting
map `δMid = (midShortComplex_shortExact S₀ hS₀).δ` of the mid short exact sequence.

This is the first of the two per-factor δ-squares whose composite is the full Shapiro
`indIso` δ-naturality theorem.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem shapiroFA_δ_square (S : Subgroup G)
    {S₀ : ShortComplex (Rep.{u} k S)} (hS₀ : S₀.ShortExact)
    (hInd : (S₀.map (Rep.indFunctor k S.subtype)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hInd i j hij
        ≫ HomologicalComplex.homologyMap (shapiroFAChainMap S S₀.X₁) j
      = HomologicalComplex.homologyMap (shapiroFAChainMap S S₀.X₃) i
        ≫ (midShortComplex_shortExact S₀ hS₀).δ i j hij := by
  classical
  -- Assemble the three natural FA chain maps into a morphism of short exact sequences of
  -- chain complexes, source `(S₀.map indFunctor).map chainsFunctor`, target `midShortComplex`.
  let Φ : (S₀.map (Rep.indFunctor k S.subtype)).map (groupHomology.chainsFunctor k G)
      ⟶ midShortComplex S₀ :=
    { τ₁ := shapiroFAChainMap S S₀.X₁
      τ₂ := shapiroFAChainMap S S₀.X₂
      τ₃ := shapiroFAChainMap S S₀.X₃
      comm₁₂ := (indIso_chainNaturality S S₀.f).symm
      comm₂₃ := (indIso_chainNaturality S S₀.g).symm }
  exact HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupHomology.map_chainsFunctor_shortExact hInd)
    (midShortComplex_shortExact S₀ hS₀) i j hij

end ContinuousCohomology
