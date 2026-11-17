/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Foundations: Shapiro glue (homology side)

This file is the group-**homology** dual of the degree-`0` resolution-comparison
glue proved for group **cohomology** in `CFT/Foundations/ShapiroGlue.lean`
(`homologyπ_comp_groupCohomologyIso_inv_H0Iso` and its two helpers).  It is
**pure homological algebra**: no `Rep.ind`, no Shapiro lemma, no CFT context, so
it is freely reusable by the base-degree Tate–Shapiro read-off on the homology
side (blueprint `foundations:shapiro`, Prop. 1.13).

The homology substrate mirrors the cohomology one with two structural
differences dictated by *variance*:

* Group homology is computed by the *covariant* functor
  `A ↦ (A ⊗[k] Pₙ)_G = P.complex.coinvariantsTensorObj A`
  (Mathlib `HomologicalComplex.coinvariantsTensorObj`), whereas group cohomology
  uses the *contravariant* `A ↦ Hom(Pₙ, A) = P.complex.linearYonedaObj k A`.  As a
  consequence, the resolution-comparison chain map used here runs
  `P.complex ⟶ (barResolution k G).complex` (an identity-covering lift from the
  arbitrary resolution **to** the bar one), the opposite direction to the
  cohomology `linYonedaPrecomp` which flips it back.  This is the honest dual: it
  is exactly what makes the *general* resolution factor through the *bar* one,
  matching the cohomology template.
* The degree-`0` identification `groupHomology.cyclesIso₀` reads a `0`-cycle off
  into the underlying module `A.V` (not the coinvariants), so the explicit
  read-off carries an extra `coinvariantsMk` to reach
  `(coinvariantsFunctor k G).obj A` — where the cohomology `cocyclesIso₀`/
  `invariants` version lands directly.

## Main results

* `TateCohomology.groupHomologyIso_barResolution_hom`: for the bar resolution,
  `groupHomologyIso A n (barResolution k G)` is `homologyMap` of
  `inhomogeneousChainsIso` (the two `torIso` factors of `groupHomologyIsoTor ≪≫
  torIso` cancel).
* `TateCohomology.barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso`: the
  degree-`0` comparison glue for the bar resolution.
* `TateCohomology.groupHomologyIso_inv_eq_barResolution`: for an arbitrary
  projective resolution `P` and an identity-covering comparison chain map, the
  inverse comparison for `P` factors through the bar one via `homologyMap` of the
  `coinvariantsTensor`-image of the comparison map.
* `TateCohomology.homologyπ_comp_groupHomologyIso_inv_H0Iso`: the general-`P`
  degree-`0` glue assembling the two above via `homologyπ_naturality`.
-/

@[expose] public section

open CategoryTheory Limits Rep groupHomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]

omit [DecidableEq G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Bar-resolution comparison (homology side).** For the bar resolution the
`groupHomologyIso = groupHomologyIsoTor ≪≫ torIso` factorization has its two
`torIso (barResolution k G)` factors cancel, so `groupHomologyIso A n
(barResolution k G)` is simply the homology map of `inhomogeneousChainsIso`.
This is the homology dual of `groupCohomologyIso_barResolution_hom`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — bar comparison, homology side -/
theorem groupHomologyIso_barResolution_hom (A : Rep k G) (n : ℕ) :
    (groupHomologyIso A n (Rep.barResolution k G)).hom =
      HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).hom n := by
  rw [groupHomologyIso, groupHomologyIsoTor]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

omit [DecidableEq G] in
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 comparison glue for the bar resolution (homology side).** The
transported comparison map
`(groupHomologyIso A 0 (barResolution k G)).inv ≫ (H0Iso A).hom`, precomposed with
the homology projection of the bar `coinvariantsTensorObj` complex, is the
explicit degree-`0` cycles → coinvariants read-off
`cyclesMap (inhomogeneousChainsIso A).inv 0 ≫ (cyclesIso₀ A).hom ≫ coinvariantsMk`.

The proof inverts `groupHomologyIso_barResolution_hom` at `n = 0` (so the
transported map is `homologyMap (inhomogeneousChainsIso A).inv 0`) and transports
it across the degree-`0` inhomogeneous-chain API via `homologyπ_naturality` and
`π_comp_H0Iso_hom`, mirroring the cohomology proof.  The `coinvariantsMk` tail
converts the `cyclesIso₀` read-off (valued in `A.V`) into the coinvariants
`(coinvariantsFunctor k G).obj A` where `H0Iso` lands.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 bar comparison glue, homology -/
theorem barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso (A : Rep k G) :
    ((Rep.barResolution k G).complex.coinvariantsTensorObj A).homologyπ 0 ≫
        (groupHomologyIso A 0 (Rep.barResolution k G)).inv ≫ (groupHomology.H0Iso A).hom
      = HomologicalComplex.cyclesMap (groupHomology.inhomogeneousChainsIso A).inv 0 ≫
          ((groupHomology.cyclesIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A) := by
  have hinv : (groupHomologyIso A 0 (Rep.barResolution k G)).inv
      = HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).inv 0 := by
    apply (cancel_epi (groupHomologyIso A 0 (Rep.barResolution k G)).hom).1
    rw [Iso.hom_inv_id, groupHomologyIso_barResolution_hom]
    unfold groupHomology Rep.barResolution
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  rw [hinv, ← Category.assoc]
  -- Realign the bar complex to `barComplex k G` (defeq to `(barResolution k G).complex`) so the
  -- `homologyπ_naturality` square with `inhomogeneousChainsIso` type-checks.
  change (HomologicalComplex.homologyπ ((barComplex k G).coinvariantsTensorObj A) 0 ≫
        HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).inv 0) ≫
      (groupHomology.H0Iso A).hom
    = HomologicalComplex.cyclesMap (groupHomology.inhomogeneousChainsIso A).inv 0 ≫
        ((groupHomology.cyclesIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A)
  rw [HomologicalComplex.homologyπ_naturality, Category.assoc]
  congr 1
  exact groupHomology.π_comp_H0Iso_hom (A := A)

open scoped Classical in
-- The `(by simpa using comm)` argument to `isoLeftDerivedObj_hom_naturality` must bridge
-- `P.π.f 0` to `P.π.f 0 ≫ 𝟙 (Rep.trivial k H k)`; `Category.comp_id` fires only once `P.π.f 0`'s
-- codomain `((single₀ _).obj _).X 0` reduces to `trivial` — the `rfl` of `single₀_obj_zero`, which
-- unfolds the plain def `HomologicalComplex.single` and its `if 0 = 0` (a `Decidable`-instance
-- step). Grant that one def implicit transparency (reducible + instances) decl-locally instead of
-- the global `respectTransparency false` override; strictly weaker than the global default.
attribute [local implicit_reducible] HomologicalComplex.single in
/-- **Resolution-independence of the degree-`n` comparison (arbitrary `P` reduces
to the bar resolution), homology side.** For a group `H`, coefficient module
`A : Rep k H`, an arbitrary projective resolution `P` of `Rep.trivial k H k`, and
an identity-covering comparison chain map
`φ : P.complex ⟶ (barResolution k H).complex` (`comm`), the inverse comparison map
for `P` factors through the one for the bar resolution via `homologyMap` of the
`coinvariantsTensor`-image of `φ`.

The mathematical content is `ProjectiveResolution.isoLeftDerivedObj_hom_naturality`
at `f = 𝟙` combined with `groupHomologyIso = groupHomologyIsoTor ≪≫ torIso`, so the
shared `groupHomologyIsoTor` factor cancels.  Note the comparison map runs
`P.complex ⟶ bar.complex` — the opposite direction to the cohomology
`linYonedaPrecomp bar P φ` — because `coinvariantsTensor` is covariant.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — resolution independence, homology -/
theorem groupHomologyIso_inv_eq_barResolution {H : Type u} [Group H]
    (A : Rep k H) (P : ProjectiveResolution (Rep.trivial k H k))
    (φ : P.complex ⟶ (Rep.barResolution k H).complex)
    (comm : φ.f 0 ≫ (Rep.barResolution k H).π.f 0 = P.π.f 0) (n : ℕ) :
    (groupHomologyIso A n P).inv =
      HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k H).obj A).mapHomologicalComplex
            (ComplexShape.down ℕ)).map φ) n ≫
        (groupHomologyIso A n (Rep.barResolution k H)).inv := by
  set F := (Rep.coinvariantsTensor k H).obj A with hF
  have hmap : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) n
      = (torIso A P n).inv ≫ (torIso A (Rep.barResolution k H) n).hom := by
    have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 (Rep.trivial k H k)) P
      (Rep.barResolution k H) φ (by simpa using comm) F n
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
    rw [Iso.eq_inv_comp]
    exact hnat.symm
  simp only [groupHomologyIso, Iso.trans_inv]
  rw [hmap, Category.assoc, Iso.hom_inv_id_assoc]

omit [DecidableEq G] in
open scoped Classical in
/-- **Degree-0 comparison glue for an arbitrary projective resolution (homology
side).** For a group `G`, coefficients `A : Rep k G`, an arbitrary projective
resolution `P` of `Rep.trivial k G k`, and an identity-covering comparison chain
map `φ : P.complex ⟶ (barResolution k G).complex` (`comm`), the
`homologyπ`-transported comparison map
`(groupHomologyIso A 0 P).inv ≫ (H0Iso A).hom` is the explicit
cycles → coinvariants map obtained by first transporting `P`-cycles along the
`coinvariantsTensor`-image of the comparison chain map and then applying the
bar-resolution degree-`0` identification.

This is the homology dual of `homologyπ_comp_groupCohomologyIso_inv_H0Iso`: it
assembles the resolution-independence step
(`groupHomologyIso_inv_eq_barResolution`) with the bar-resolution degree-`0`
computation (`barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso`) via
`homologyπ_naturality`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — general degree-0 comparison glue, homology -/
theorem homologyπ_comp_groupHomologyIso_inv_H0Iso (A : Rep k G)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (φ : P.complex ⟶ (Rep.barResolution k G).complex)
    (comm : φ.f 0 ≫ (Rep.barResolution k G).π.f 0 = P.π.f 0) :
    (P.complex.coinvariantsTensorObj A).homologyπ 0 ≫
        (groupHomologyIso A 0 P).inv ≫ (groupHomology.H0Iso A).hom
      = HomologicalComplex.cyclesMap
            ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ) 0 ≫
          (HomologicalComplex.cyclesMap (groupHomology.inhomogeneousChainsIso A).inv 0 ≫
            ((groupHomology.cyclesIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A) :
            HomologicalComplex.cycles
                ((Rep.barResolution k G).complex.coinvariantsTensorObj A) 0 ⟶
              (Rep.coinvariantsFunctor k G).obj A) := by
  rw [groupHomologyIso_inv_eq_barResolution A P φ comm 0, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  congr 1
  exact barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso A

end TateCohomology
