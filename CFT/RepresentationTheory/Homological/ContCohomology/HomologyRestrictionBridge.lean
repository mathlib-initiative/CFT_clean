/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyCoindTateShDimShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro


/-!
# The `tateRes ↔ homologyRes` bridge through `tateNegIsoHomology` (degrees `i ≤ -2`)

This file proves the homology-restriction bridge square announced in
`profinite-cohom-18-2-4-1-1-1-3-1`: for a finite group `G`, `A : Rep k G`, a
subgroup `K ≤ G`, and a degree `i = -(n+1) ≤ -2` (`n ≥ 1`), the degree-`i` Tate
restriction `TateCohomology.tateRes` corresponds, under the homology–duality
identification `Θ^{-(n+1)} ≅ Hₙ` (`tateNegIsoHomology`), to the homology-level
restriction map `homologyRes` of `profinite-cohom-18-2-4-1-1-1-3-1-1`:

    (tateNegIsoHomology A i n hmn).hom ≫ homologyRes A K n
      = tateRes A K i ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).hom.

The proof follows the scouted route:

* `tateRes A K i` factors as
  `(tateCohomologyFunctor i).map η_A ≫ (tateSh K (Rep.res K.subtype A) i).hom`
  (`TateCohomology.tateRes_eq_tateSh_comp`), with
  `η_A = (resCoindAdjunction k K.subtype).unit.app A`.
* The coefficient factor `(tateCohomologyFunctor i).map η_A` descends through
  `tateNegIsoHomology` by **coefficient** naturality over the SAME group `G`
  (`natf` below), turning it into `groupHomology.map (id G) η_A n`, exactly the
  first factor of `homologyRes`.
* The remaining **group-changing** compatibility of the two Shapiro isomorphisms
  (`tateSh` vs `homologyCoindIso`) with the negative-degree duality is the crux
  `homologyCoindIso_comp_tateNegIsoHomology`, whose proof is deferred to
  `profinite-cohom-18-2-4-1-1-1-3-1-2-1`.

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteHomologyRestrictionBridge (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (K : Subgroup G) [Finite ↥K]

/-- **Crux: group-changing compatibility of the two Shapiro isomorphisms with the
negative-degree duality** (`i = -(n+1) ≤ -2`).

The Tate-Shapiro iso `tateSh K (Res A) i` (on Tate cohomology, `G → K`) and the
homology Shapiro iso `homologyCoindIso A K n` (on group homology, `G → K`) are
compatible across the homology–duality identification `Θ^{-(n+1)} ≅ Hₙ`
(`tateNegIsoHomology`):

    (tateNegIsoHomology (Coind_K^G (Res A)) i n hmn).hom ≫ (homologyCoindIso A K n).hom
      = (tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom.

This is the group-CHANGING coherence between `tateCohomologyCoindIso`
(`CFT/Foundations/TateChangeOfGroup.lean`) and `groupHomology.indIso`, to be
established from their chain-level descriptions together with
`TateCohomology.isoGroupHomology`; model the bookkeeping on
`ContinuousCohomology.deflationTransportIso_hom_comp_tateNegIsoHomology`.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem homologyCoindIso_comp_tateNegIsoHomology
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype A)) i n hmn).hom
        ≫ (homologyCoindIso A K n).hom
      = (tateSh K (Rep.res K.subtype A) i).hom
        ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).hom := by
  -- All-degrees crux discharged by the dimension-shift induction
  -- (`homologyCoindIso_comp_tateNegIsoHomology_all`, task
  -- `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-2-2`).
  exact homologyCoindIso_comp_tateNegIsoHomology_all K A i n hmn

/-- **The `tateRes ↔ homologyRes` bridge square through `tateNegIsoHomology`**
(`profinite-cohom-18-2-4-1-1-1-3-1`, degrees `i = -(n+1) ≤ -2`).

Under the homology–duality identification `Θ^{-(n+1)} ≅ Hₙ`
(`tateNegIsoHomology`), the degree-`i` Tate restriction `TateCohomology.tateRes`
corresponds to the homology-level restriction map `homologyRes`.

The proof rewrites `tateRes` by its Shapiro factorisation
(`tateRes_eq_tateSh_comp`), descends the coefficient factor through
`tateNegIsoHomology` by coefficient naturality over `G` (`natf`), and closes with
the group-changing Shapiro/duality compatibility
`homologyCoindIso_comp_tateNegIsoHomology`.

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) -/
theorem tateNegIsoHomology_comp_homologyRes
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegIsoHomology A i n hmn).hom ≫ homologyRes A K n
      = tateRes A K i ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).hom := by
  -- Abbreviate the adjunction unit `η_A : A ⟶ Coind_K^G (Res A)`.
  set η : A ⟶ Rep.coind K.subtype (Rep.res K.subtype A) :=
    (Rep.resCoindAdjunction k K.subtype).unit.app A
  -- Coefficient naturality of `tateNegIsoHomology` in the SAME group `G`, for `η`.
  have natf : (_root_.tateCohomologyFunctor i).map η
        ≫ (tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype A)) i n hmn).hom
      = (tateNegIsoHomology A i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id G) η n := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := G) i n hmn).hom.naturality η
    simp only [groupHomology.functor_map] at h
    exact h
  -- Expand `tateRes` by its Shapiro factorisation (`tateRes_eq_tateSh_comp`) and
  -- `homologyRes` by its equation lemma; the unit appears as `η`.
  rw [homologyRes, tateRes_eq_tateSh_comp]
  -- Move the coefficient factor across `tateNegIsoHomology`, then apply the crux.
  rw [← Category.assoc, ← natf, Category.assoc,
    homologyCoindIso_comp_tateNegIsoHomology]
  -- Both sides now agree up to associativity.
  rw [Category.assoc]

end ContinuousCohomology
