/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Base-degree (`n = 0`) chain-level normal form for `groupHomology.indIso`

This is the degree-`0` analogue of
`HomologyRestrictionShapiroIndIsoBarPresentationDegOne`'s
`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv`.

Mathlib defines Shapiro's homology iso `groupHomology.indIso S C n`
(`GroupHomology/Shapiro.lean`) as

    homologyFunctor.mapIso
      (inhomogeneousChainsIso (ind S.subtype C) ≪≫
        (coinvariantsTensorResProjectiveResolutionIso S C (barResolution k G)).symm)
    ≪≫ (groupHomologyIso C n
          ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G))).symm,

so at *every* degree — and in particular at the base degree `n = 0` needed by the
homology Mackey bridge SIDE-B — its `.hom` is definitionally the chain-level
Shapiro map (through the restricted bar resolution) followed by the inverse of the
restricted-bar `groupHomologyIso` presentation.  The lemmas below record that
normal form at `n = 0` as a reusable, `rfl`-cheap building block.  The
`Rep.ind.{_, _, _, u}` / `Rep.resFunctor.{u}` universe annotations match
Mathlib's own definition, keeping the definitional check cheap (avoiding the
universe-unification blow-up flagged in `GroupHomology/Shapiro.lean`).

This normal form is exactly the entry point for the still-open base-degree
H₀/coinvariants handle
(`profinite-cohom-…-1-2-1-2-h2`): pushing an `H₀(G, Ind_S^G C)` class through
`indIso S C 0` reduces (definitionally, via the lemma below) to the chain-level
Shapiro map into the restricted-bar `groupHomologyIso` presentation of
`H₀(S, C)`, which the H₀ handle then has to identify with the coinvariants
Shapiro trace `(Ind_S^G C)_G ≅ C_S` (Mathlib
`Rep.coinvariantsTensorIndIso`, `Coinvariants.mk (IndV.mk g a) ↦ Coinvariants.mk a`).

-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k]

open scoped Classical in
/-- **`indIso` degree-`0` chain-level normal form (definitional).**

For any subgroup `S ≤ G` and `S`-representation `C`, Mathlib's Shapiro iso
`groupHomology.indIso S C 0` has, by definition, `.hom` equal to the degree-`0`
chain-level Shapiro map followed by the inverse of the restricted-bar
`groupHomologyIso` presentation.  Degree-`0` analogue of
`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
theorem indIso_zero_hom_eq_chainMap_comp_groupHomologyIso_inv
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) :
    (groupHomology.indIso S C 0).hom
      = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                  (Rep.barResolution k G)).inv) 0
        ≫ (groupHomologyIso C 0
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (Rep.barResolution k G))).inv :=
  rfl

open Classical in
/-- **`indIso` degree-`0` chain-level normal form (classical-instance companion).**

Identical statement to `indIso_zero_hom_eq_chainMap_comp_groupHomologyIso_inv`,
elaborated under `open Classical` so the `DecidableEq G` baked into the term
matches the `Classical.propDecidable`-derived instance carried by consumers that
first peel a `Classical`-derived Shapiro identification (mirrors the degree-`1`
`…_classical` companion). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
theorem indIso_zero_hom_eq_chainMap_comp_groupHomologyIso_inv_classical
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) :
    (groupHomology.indIso S C 0).hom
      = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                  (Rep.barResolution k G)).inv) 0
        ≫ (groupHomologyIso C 0
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (Rep.barResolution k G))).inv :=
  rfl

end ContinuousCohomology
