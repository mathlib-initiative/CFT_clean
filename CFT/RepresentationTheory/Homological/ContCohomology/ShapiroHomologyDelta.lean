/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroFADelta

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroFBDelta


/-!
# Shapiro homology δ-naturality (assembly)

Final assembly of the homology-side Shapiro-`indIso` δ-naturality theorem.  The Shapiro
isomorphism `groupHomology.indIso S C n : Hₙ(H, Ind_S^H C) ≅ Hₙ(S, C)` factors, by the
`hom_eq` local of `groupHomology.indIso_naturality`, as the two-factor composite

  `(indIso S C n).hom = FA C n ≫ FB C n`

with
* `FA C n := homologyMap (shapiroFAChainMap S C) n`
    (`homologyMap` of the natural chain iso
    `inhomogeneousChainsIso ≫ coinvariantsTensorResProjectiveResolutionIso.inv`),
* `FB C n := (groupHomologyIso C n (resBarResolution S)).inv`
    (resolution independence).

Each factor is a morphism of the relevant homology long exact sequences: the per-factor
δ-squares are `shapiroFA_δ_square` (child `…-2-1-2`) and
`groupHomologyIso_resBarResolution_naturality_δ` (child `…-2-1-3`), the two SES being
tiled through the mid short exact sequence `midShortComplex` (child `…-2-1-1`).  Assembling
the two squares by pure reassociation gives the full δ-naturality theorem
`groupHomology.indIso_naturality_δ`, mirroring the Tate analogue
`TateCohomology.tateCohomologyCoindIso_naturality_δ`
(`CFT/Foundations/TateChangeOfGroup.lean`).

-- blueprint.tex foundations:shapiro (Prop 1.13)
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G]

open Classical in
/-- **Two-factor form of the Shapiro isomorphism** (definitional API lemma for Mathlib's
`groupHomology.indIso`, which has none): `(indIso S C n).hom = FA C n ≫ FB C n` with
`FA C n = homologyMap (shapiroFAChainMap S C) n` and
`FB C n = (groupHomologyIso C n (resBarResolution S)).inv`.  It is the one intended unfolding
point of `indIso` here; consumers rewrite with it instead of unfolding (`groupHomology` itself
is a plain Mathlib `def`, so `rw [groupHomology.indIso, Iso.trans_hom]` does not fire). -/
theorem indIso_hom_eq_shapiroFA_comp (S : Subgroup G) (C : Rep.{u} k S) (n : ℕ) :
    (groupHomology.indIso S C n).hom
      = HomologicalComplex.homologyMap (shapiroFAChainMap S C) n
          ≫ (groupHomologyIso C n (resBarResolution S)).inv :=
  rfl

-- We follow the `open Classical` convention of the factor lemmas `shapiroFA_δ_square` and
-- `shapiroFAChainMap` (whose `inhomogeneousChains`/`δ` carry the `Classical.propDecidable`
-- instance), mirroring the Tate analogue `tateCohomologyCoindIso_naturality_δ` which likewise
-- takes no `[DecidableEq G]` binder.  An ambient `[DecidableEq G]` binder would make the goal's
-- `indIso`/`δ` use a *different* `DecidableEq` instance from the factor lemmas, and the two-factor
-- `rfl` (`homA`/`homC`) would whnf-loop reconciling the two instances on the resolution term.
open Classical in
/-- **Shapiro homology `indIso` δ-naturality.**

For a short exact sequence `S₀ : 0 → X₁ → X₂ → X₃ → 0` in `Rep k S` and its induced short
exact sequence `S₀.map (Rep.indFunctor k S.subtype)` over `G` (short exact since `Rep.ind`
along a subgroup inclusion is exact for finite index, `hInd` passed by the caller), the Shapiro
isomorphism intertwines the group-homology connecting map `δ` across one degree
(`j + 1 = i`, direction `Hᵢ → Hⱼ`):

  `δ hInd i j hij ≫ (indIso S X₁ j).hom = (indIso S X₃ i).hom ≫ δ hS₀ i j hij`.

Assembled by tiling the two per-factor δ-squares `shapiroFA_δ_square` and
`groupHomologyIso_resBarResolution_naturality_δ` through the mid short exact sequence, using
the two-factor identity `(indIso S C n).hom = FA C n ≫ FB C n` (the `hom_eq` local of
`groupHomology.indIso_naturality`).  The glue is pure reassociation plus the two rewrites; all
mathematical content lives in the child lemmas.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem _root_.groupHomology.indIso_naturality_δ (S : Subgroup G)
    {S₀ : ShortComplex (Rep.{u} k S)} (hS₀ : S₀.ShortExact)
    (hInd : (S₀.map (Rep.indFunctor k S.subtype)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hInd i j hij ≫ (groupHomology.indIso S S₀.X₁ j).hom
      = (groupHomology.indIso S S₀.X₃ i).hom ≫ groupHomology.δ hS₀ i j hij := by
  classical
  -- Two-factor identity `(indIso S C n).hom = homologyMap (shapiroFAChainMap S C) n ≫ FB C n`.
  rw [indIso_hom_eq_shapiroFA_comp, indIso_hom_eq_shapiroFA_comp]
  -- Abbreviate every homology / connecting map so the reassociation below is a purely formal
  -- computation on opaque morphisms (avoids re-typechecking the resolution objects).
  set dInd := groupHomology.δ hInd i j hij with hdInd
  set fa1 := HomologicalComplex.homologyMap (shapiroFAChainMap S S₀.X₁) j with hfa1
  set fa3 := HomologicalComplex.homologyMap (shapiroFAChainMap S S₀.X₃) i with hfa3
  set gb1 := (groupHomologyIso S₀.X₁ j (resBarResolution S)).inv with hgb1
  set gb3 := (groupHomologyIso S₀.X₃ i (resBarResolution S)).inv with hgb3
  set dS := groupHomology.δ hS₀ i j hij with hdS
  set dMid := (midShortComplex_shortExact S₀ hS₀).δ i j hij with hdMid
  -- The two per-factor δ-squares.
  have hFA : dInd ≫ fa1 = fa3 ≫ dMid := shapiroFA_δ_square S hS₀ hInd i j hij
  have hFB : dMid ≫ gb1 = gb3 ≫ dS :=
    groupHomologyIso_resBarResolution_naturality_δ S hS₀ i j hij
  -- Explicit `Eq.trans` chain (default transparency), avoiding `calc`'s reducible-transparency
  -- `Trans` resolution which cannot bridge the `midShortComplex.X₁.homology`
  -- vs `coinvariantsTensorObj.homology` shape defeq on the intermediate morphism types.
  exact
    ((Category.assoc dInd fa1 gb1).symm).trans <|
      (congrArg (· ≫ gb1) hFA).trans <|
        (Category.assoc fa3 dMid gb1).trans <|
          (congrArg (fa3 ≫ ·) hFB).trans (Category.assoc fa3 gb3 dS).symm

end ContinuousCohomology
