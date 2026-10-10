/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup


/-!
# Bridge: the negative-degree homology Shapiro iso is the classical Shapiro iso

For a finite group `G`, `A : Rep k G`, a subgroup `K ≤ G` (finite index, so
`Rep.indCoindIso` applies), and a degree `m = -(n+1)` with `n ≥ 1`, this file
identifies the Tate-duality negative-degree homology Shapiro isomorphism
`TateCohomology.shapiroHomologyIsoNeg` (built from the Tate↔homology duality
`tateCohomologyIsoGroupHomology` and the Tate-Shapiro bridge
`tateCohomologyCoindIso`, `CFT/Foundations/TateChangeOfGroup.lean`) with Mathlib's
classical projective-resolution Shapiro iso `groupHomology.indIso`
(`Mathlib/RepresentationTheory/Homological/GroupHomology/Shapiro.lean`),
transported along the finite-index identification `Rep.indCoindIso : ind ≅ coind`
(`Mathlib/RepresentationTheory/FiniteIndex.lean`):

    (shapiroHomologyIsoNeg (Res A) m n hmn).hom
      = (groupHomology.indIso K (Res A) n).inv
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Res A)).hom n.

Equivalently `shapiroHomologyIsoNeg (Res A) m n hmn = (homologyCoindIso A K n).symm`,
where `homologyCoindIso A K n = (functor).mapIso (indCoindIso (Res A)).symm ≪≫
groupHomology.indIso K (Res A) n` (`CFT/ProfiniteCohomology/HomologyRestriction.lean`)
is exactly the classical Shapiro composite.

This is the genuine missing content underlying "route B" of the negative-degree
deflation/Shapiro square: it identifies the Tate-duality Shapiro iso with the
classical Shapiro iso so that the Ind-side compatibility square
`indIso_coinflation_corLayer_compat`
(`CFT/ProfiniteCohomology/HomologyIndIsoCoinf.lean`) can be transported to the
coind side.

## Scope note

The coefficient is `Res^G_K A` for a `G`-rep `A` (equivalently, all coefficients
of the form `Rep.res K.subtype A`).  Every downstream consumer of
`shapiroHomologyIsoNeg` uses precisely this restricted-coefficient form
(`TateCorestrictionLimit.lean` via `shapiroHomologyIsoNeg_deflationHomology_square`),
so this is the form actually needed.  A fully coefficient-generic version (for an
arbitrary `B : Rep k ↥K` not of the form `Res A`) would additionally require a
general-coefficient dimension-shifting base case for the underlying crux
`homologyCoindIso_comp_tateNegIsoHomology_all`, which is not built (its induction
deliberately stays inside `{Res A : A a G-rep}`; see
`HomologyCoindTateShDimShift.lean`).

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

/-- The `Fintype` enumerations Tate cohomology needs are supplied by `Fintype.ofFinite` (the named
replacement of a file-level `attribute [local instance] Fintype.ofFinite`). -/
noncomputable local instance instFintypeOfFiniteShapiroHomologyIsoNegBridge
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (K : Subgroup G) [Finite ↥K]

/-- **The Tate-duality Shapiro iso is the classical Shapiro iso** (`route B`).

The negative-degree homology Shapiro iso `shapiroHomologyIsoNeg` on the
restricted coefficients `Res^G_K A`, read via its `inv`, coincides with the
classical projective-resolution homology Shapiro iso
`homologyCoindIso A K n = (functor).mapIso (indCoindIso (Res A)).symm ≪≫
groupHomology.indIso K (Res A) n` read via its `hom`.

This is the crux `homologyCoindIso_comp_tateNegIsoHomology`
(`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3`) rephrased in the raw
`shapiroHomologyIsoNeg` vocabulary: unfolding `shapiroHomologyIsoNeg.inv` gives
`(tGH (Coind))⁻¹ ≫ tSh ≫ tGH` (with `tGH = tateCohomologyIsoGroupHomology =
tateNegIsoHomology` and `tSh = tateCohomologyCoindIso = tateSh`, both defeq), and
the crux says exactly that this equals `(homologyCoindIso A K n).hom`.

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:shapiro (Prop. 1.13) -/
theorem shapiroHomologyIsoNeg_inv_eq_homologyCoindIso_hom
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (shapiroHomologyIsoNeg (Rep.res K.subtype A) m n hmn).inv
      = (homologyCoindIso A K n).hom := by
  -- `tateNegIsoHomology`/`tateSh` (crux vocabulary) coincide definitionally with
  -- `tateCohomologyIsoGroupHomology`/`tateCohomologyCoindIso`
  -- (`shapiroHomologyIsoNeg` vocabulary); bridge them by cheap `rfl` rewrites
  -- (a direct `:=` coercion whnf-times-out on the whole composite).
  have h1 : tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype A)) m n hmn
      = tateCohomologyIsoGroupHomology
          (Rep.coind K.subtype (Rep.res K.subtype A)) m n hmn := rfl
  have h2 : tateNegIsoHomology (Rep.res K.subtype A) m n hmn
      = tateCohomologyIsoGroupHomology (Rep.res K.subtype A) m n hmn := rfl
  have h3 : tateSh K (Rep.res K.subtype A) m
      = tateCohomologyCoindIso (Rep.res K.subtype A) m := rfl
  -- The group-changing Shapiro/duality compatibility (the crux, now proved).
  have crux := homologyCoindIso_comp_tateNegIsoHomology A K m n hmn
  rw [h1, h2, h3] at crux
  -- Solve for `homologyCoindIso.hom`: cancel the leading duality iso.
  have e1 : (homologyCoindIso A K n).hom
      = (tateCohomologyIsoGroupHomology
            (Rep.coind K.subtype (Rep.res K.subtype A)) m n hmn).inv
        ≫ (tateCohomologyCoindIso (Rep.res K.subtype A) m).hom
          ≫ (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) m n hmn).hom := by
    rw [← crux, Iso.inv_hom_id_assoc]
  rw [e1]
  -- Unfold `shapiroHomologyIsoNeg.inv`; both sides now agree syntactically.
  simp only [shapiroHomologyIsoNeg, Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- **The Tate-duality Shapiro iso equals the classical Shapiro iso**
(`route B`, `hom` form).

    `(shapiroHomologyIsoNeg (Res A) m n hmn).hom
      = (groupHomology.indIso K (Res A) n).inv
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Res A)).hom n`

i.e. `shapiroHomologyIsoNeg (Res A) m n hmn = (homologyCoindIso A K n).symm`,
the classical projective-resolution Shapiro iso transported along
`Rep.indCoindIso : ind ≅ coind`.

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:restr-complete (Lemma 1.19) -/
theorem shapiroHomologyIsoNeg_eq_homologyCoindIso_symm
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    shapiroHomologyIsoNeg (Rep.res K.subtype A) m n hmn = (homologyCoindIso A K n).symm := by
  have hsymm : (shapiroHomologyIsoNeg (Rep.res K.subtype A) m n hmn).symm
      = homologyCoindIso A K n :=
    Iso.ext (shapiroHomologyIsoNeg_inv_eq_homologyCoindIso_hom A K m n hmn)
  rw [← Iso.symm_symm_eq (shapiroHomologyIsoNeg (Rep.res K.subtype A) m n hmn), hsymm]

open Classical in
/-- **The Tate-duality Shapiro iso equals the classical Shapiro iso**
(`route B`, `hom` form).

    `(shapiroHomologyIsoNeg (Res A) m n hmn).hom
      = (groupHomology.indIso K (Res A) n).inv
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Res A)).hom n`

the classical projective-resolution Shapiro iso transported along
`Rep.indCoindIso : ind ≅ coind`.

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:restr-complete (Lemma 1.19) -/
theorem shapiroHomologyIsoNeg_hom_eq_indIso
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (shapiroHomologyIsoNeg (Rep.res K.subtype A) m n hmn).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) n).inv
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Rep.res K.subtype A)).hom n := by
  -- From the `inv` identity, `shapiroHomologyIsoNeg (Res A) = (homologyCoindIso A K n).symm`.
  rw [shapiroHomologyIsoNeg_eq_homologyCoindIso_symm A K m n hmn, Iso.symm_hom]
  -- `(homologyCoindIso A K n).inv` is the classical Shapiro leg (its API lemma).
  exact homologyCoindIso_inv A K n

end ContinuousCohomology
