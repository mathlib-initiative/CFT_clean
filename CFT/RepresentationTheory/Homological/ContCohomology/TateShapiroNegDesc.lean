/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro


/-!
# Negative-degree description of the Tate Shapiro iso `tateSh` through `tateNegIsoHomology`

This file provides the reusable, coefficient-level "normal form" description of
the Tate-Shapiro isomorphism `tateSh K (Res A) i` (`= tateCohomologyCoindIso`,
`CFT/Foundations/TateChangeOfGroup.lean`) after transport through the
negative-degree Tate/homology duality `tateNegIsoHomology`
(`= TateCohomology.isoGroupHomology`, `CFT/ProfiniteCohomology/Homology.lean`),
for degrees `i = -(n+1) ≤ -2` (`n ≥ 1`).

It is the exact counterpart, on the *Tate cohomology / complete-resolution* side,
of the bar-resolution description `homologyCoindIso_naturality`
(`CFT/ProfiniteCohomology/HomologyRestrictionShapiroDesc.lean`), and is intended
to be glued against it by the crux gluing task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3`.

* `tateNegIsoHomology_coeff_naturality` is the **coefficient naturality of
  `tateNegIsoHomology` in the same group `K`** — the `natf` idiom from the bridge
  file, packaged for reuse over the subgroup `K`.
* `tateSh_comp_tateNegIsoHomology_naturality` is the deliverable: the composite
  `(tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom` is natural
  in the `G`-representation `A`, intertwining the coinduced-restriction
  coefficient corestriction on the source `Ĥ^i(G, Coind_K^G(Res ·))` with the
  restricted-coefficient corestriction on the target `Hₙ(K, Res ·)`.  This is the
  Tate-side analogue of `homologyCoindIso_naturality`, and it holds by the
  faithful naturality of `tateSh` (`TateCohomology.tateSh_naturality`, coming
  from `tateCohomologyCoindIso_naturality`, `foundations-11-3-1-1`) composed with
  `tateNegIsoHomology_coeff_naturality`.

-- blueprint.tex foundations:shapiro (Prop 1.13); foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_TateShapiroNegDesc
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Coefficient naturality of `tateNegIsoHomology` in a fixed group `K`.**

For a finite group `K`, a `K`-representation morphism `g : X ⟶ Y`, a degree
`i = -(n+1)` (`n ≥ 1`), the negative-degree Tate/homology duality
`tateNegIsoHomology` intertwines the coefficient corestriction on Tate cohomology
with the coefficient corestriction on group homology:

    (tateCohomologyFunctor i).map g ≫ (tateNegIsoHomology Y i n hmn).hom
      = (tateNegIsoHomology X i n hmn).hom ≫ groupHomology.map (MonoidHom.id K) g n.

This is the `natf` idiom of
`ContinuousCohomology.tateNegIsoHomology_comp_homologyRes`
(`HomologyRestrictionBridge.lean`), isolated over a fixed group.

-- blueprint.tex profinite-cohom:homology (modified homology duality) -/
theorem tateNegIsoHomology_coeff_naturality {K : Type u} [Group K] [Finite K]
    {X Y : Rep k K} (g : X ⟶ Y) (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map g ≫ (tateNegIsoHomology Y i n hmn).hom
      = (tateNegIsoHomology X i n hmn).hom ≫ groupHomology.map (MonoidHom.id K) g n := by
  have h := (TateCohomology.isoGroupHomology (R := k) (G := K) i n hmn).hom.naturality g
  simp only [groupHomology.functor_map] at h
  exact h

variable (A : Rep k G) (K : Subgroup G) [Finite ↥K]

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient naturality of the transported Tate-Shapiro composite.**

For a morphism `f : A ⟶ B` of `G`-representations, subgroup `K ≤ G`, and degree
`i = -(n+1) ≤ -2` (`n ≥ 1`), the composite of the Tate-Shapiro iso with the
negative-degree homology duality,
`(tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom`, is natural
in `A`: it intertwines the coinduced-restriction coefficient corestriction on the
source `Ĥ^i(G, Coind_K^G(Res ·))` with the restricted-coefficient corestriction
on the target `Hₙ(K, Res ·)`:

    (tateCohomologyFunctor i).map
        ((coindFunctor k K.subtype).map ((resFunctor K.subtype).map f))
      ≫ ((tateSh K (Res B) i).hom ≫ (tateNegIsoHomology (Res B) i n hmn).hom)
    = ((tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom)
      ≫ groupHomology.map (MonoidHom.id K) ((resFunctor K.subtype).map f) n.

This is the Tate-cohomology / complete-resolution side counterpart of
`homologyCoindIso_naturality`; the two are identified by the gluing task `-1-3`.
It follows from the faithful naturality of `tateSh`
(`TateCohomology.tateSh_naturality`, from `tateCohomologyCoindIso_naturality`,
`foundations-11-3-1-1`) and `tateNegIsoHomology_coeff_naturality` over `K`.

-- blueprint.tex foundations:shapiro (Prop 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem tateSh_comp_tateNegIsoHomology_naturality {B : Rep k G} (f : A ⟶ B)
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map
          ((coindFunctor k K.subtype).map ((resFunctor K.subtype).map f))
        ≫ ((tateSh K (Rep.res K.subtype B) i).hom
            ≫ (tateNegIsoHomology (Rep.res K.subtype B) i n hmn).hom)
      = ((tateSh K (Rep.res K.subtype A) i).hom
            ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).hom)
        ≫ groupHomology.map (MonoidHom.id ↥K) ((resFunctor K.subtype).map f) n := by
  -- The K-module coefficient map `Res f : Res A ⟶ Res B`.
  set g : Rep.res K.subtype A ⟶ Rep.res K.subtype B := (Rep.resFunctor K.subtype).map f with hg
  -- Descend the coefficient factor across the Shapiro iso (`tateSh` naturality, over K).
  rw [← Category.assoc, tateSh_naturality K g i]
  -- Reassociate (only on the left) and descend across the homology duality.
  conv_lhs => rw [Category.assoc]
  rw [tateNegIsoHomology_coeff_naturality g i n hmn]
  rfl

end ContinuousCohomology
