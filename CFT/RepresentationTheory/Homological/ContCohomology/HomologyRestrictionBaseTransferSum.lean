/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.IndIsoBaseDegreeCyclesReadoff

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBaseChar


/-!
# Base-degree (`n = 0`) `H0Iso` characterization of `homologyRes` as the right-coset transfer sum

This is the **assembly** half (FACTOR-2, child `…-2-2`) of the base-degree Shapiro
characterization of the homology-level restriction map `homologyRes`.  It consumes
the two already-proven substrates:

* the standalone base-degree value of Mathlib's Shapiro iso `groupHomology.indIso`
  on coinvariants, `indIso_zero_coinv_readoff` (sibling `…-2-1`,
  `IndIsoBaseDegreeCyclesReadoff.lean`), and
* the coset-sum read-off of the adjunction-unit coefficient map
  `indUnitCoeff_hom_apply` (`HomologyMackeyCoinvariantsBaseChar.lean`).

The main result `homologyRes_zero_H0Iso_coinv` proves that transporting
`homologyRes B L 0` through `groupHomology.H0Iso` on both ends sends the
coinvariants class of `w` to the coinvariants class of the genuine right-coset
transfer sum `∑_{c ∈ L\Q} ρ(c.out) w` — never a `Rep`-level collapse.

-- blueprint.tex foundations:tate-cor-res (Prop 1.20); profinite-cohom:functor-limit (b)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-4): hypothesis binder [Fintype Q] -> [Finite Q];
-- enumerations are supplied by the proof-internal Fintype.ofFinite instances below.
variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]

open Classical in
/-- **Base-degree (`n = 0`) `H0Iso` characterization of `homologyRes` as the
right-coset transfer sum.**

For a finite group `Q`, `B : Rep k Q` and a subgroup `L ≤ Q`, transporting the
homology-level restriction map `homologyRes B L 0` through `groupHomology.H0Iso`
on both ends sends the coinvariants class of `w` to the coinvariants class of the
genuine right-coset transfer sum `∑_{c ∈ L\Q} B.ρ (c.out) w`.

ROUTE (all glue machine-checked here):
1. `homologyRes_eq_map_unit_indIso` rewrites `homologyRes B L 0` as
   `map (id) (indUnitCoeff B L) 0 ≫ (indIso L (res B) 0).hom`.
2. Push `map (id) _ 0` and the `H0Iso` junctions through with
   `coinvariantsMk_comp_H0Iso_inv`, `H0π_comp_map`, so the leg reduces to
   `(H0Iso ind).inv.hom (mk (ind).ρ ((indUnitCoeff B L).hom w))`.
3. Apply the sibling base-degree `indIso` value `indIso_zero_coinv_readoff` to
   collapse the `indIso`/`H0Iso` sandwich to `indCoinvReadoff L (res B)
   ((indUnitCoeff B L).hom w)`.
4. `indUnitCoeff_hom_apply` spreads the unit over the right cosets and
   `indCoinvReadoff_indVMk` (`⟦IndV.mk g a⟧ ↦ ⟦a⟧`) reads off each coordinate,
   giving `∑_c B.ρ (c.out) w`.

-- blueprint.tex foundations:tate-cor-res (Prop 1.20); profinite-cohom:functor-limit (b) -/
theorem homologyRes_zero_H0Iso_coinv
    (B : Rep.{u} k Q) (L : Subgroup Q) (w : B.V) :
    (groupHomology.H0Iso (Rep.res L.subtype B)).hom.hom
        ((homologyRes B L 0).hom
          ((groupHomology.H0Iso B).inv.hom (Representation.Coinvariants.mk B.ρ w)))
      = Representation.Coinvariants.mk (Rep.res L.subtype B).ρ
          (∑ c : rightCosets L, B.ρ (Quotient.out c) w) := by
  classical
  have : Fintype ↥L := Fintype.ofFinite _
  -- Step 1 + 2: `homologyRes B L 0` in Shapiro normal form, with the `map`/`H0Iso`
  -- junctions pushed onto coinvariants.  `indUnitCoeff B L` is *definitionally*
  -- the inline unit composite of `homologyRes_eq_map_unit_indIso`.
  have hRes : (homologyRes B L 0).hom
        ((groupHomology.H0Iso B).inv.hom (Representation.Coinvariants.mk B.ρ w))
      = (groupHomology.indIso L (Rep.res L.subtype B) 0).hom.hom
          ((groupHomology.H0Iso (Rep.ind L.subtype (Rep.res L.subtype B))).inv.hom
            (Representation.Coinvariants.mk (Rep.ind L.subtype (Rep.res L.subtype B)).ρ
              ((indUnitCoeff B L).hom w))) := by
    rw [homologyRes_eq_map_unit_indIso]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    congr 1
    -- `(map id φ 0).hom ((H0Iso B).inv.hom ⟦w⟧) = (H0Iso ind).inv.hom ⟦φ w⟧`
    -- BUMP (B.5): `coinvariantsMk_comp_H0Iso_inv_apply` now states `Coinvariants.mk A.ρ x`
    -- directly, so the `show … = ((coinvariantsMk k Q).app _).hom _ from rfl` bridges are gone.
    rw [groupHomology.coinvariantsMk_comp_H0Iso_inv_apply,
        groupHomology.H0π_comp_map_apply,
        groupHomology.coinvariantsMk_comp_H0Iso_inv_apply]
    rfl
  rw [hRes]
  -- Step 3: the sibling base-degree `indIso` value.
  rw [indIso_zero_coinv_readoff L (Rep.res L.subtype B) ((indUnitCoeff B L).hom w)]
  -- Step 4: the unit coset-sum read-off, followed by the coordinate read-off.
  rw [indUnitCoeff_hom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [indCoinvReadoff_indVMk L (Rep.res L.subtype B) (Quotient.out c)
    (B.ρ (Quotient.out c) w)]

end ContinuousCohomology
