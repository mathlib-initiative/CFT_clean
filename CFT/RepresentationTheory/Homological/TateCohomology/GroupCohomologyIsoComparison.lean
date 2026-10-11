/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ExtResolutionComparison

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Bar-resolution side comparison handle for `groupCohomologyIso`

The Mathlib-side analogue of the chapter-local
`TateCohomology.homologyIsoOp_inv_eq_f_general`
(`CFT/Foundations/CompleteResolutionComparisonExplicit.lean`): the
resolution-independence isomorphism `groupCohomologyIso`, which
identifies group cohomology computed by *any* projective resolution `P` of the
trivial representation `k`, is pinned to the `homologyMap` of the precomposition
chain map `linYonedaPrecomp` of *any* identity-augmentation-covering comparison
chain map between two such resolutions.

This is exactly the bar-resolution counterpart consumed by the positive-degree
Tate–Shapiro/`coindIso` identification
(`foundations-10-2-5-2-1-1-1-1-1-1-2`): both sides of that identification are
now pinned to the `homologyMap` of an identity-covering comparison chain map, so
that the identification reduces to comparing the two comparison chain maps.

The proof is pure bookkeeping on top of
`TateCohomology.isoExt_comparison_eq_homologyMap`: unfolding
`groupCohomologyIso = groupCohomologyIsoExt ≪≫ P.isoExt` cancels the shared,
resolution-independent factor `groupCohomologyIsoExt`, leaving the `isoExt`
comparison.

Blueprint: `foundations:shapiro` (Prop. 1.13), `foundations:tate-cor-res`
(Prop. 1.20).
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Bar/projective-resolution comparison handle for `groupCohomologyIso`.**
For two projective resolutions `P Q` of the trivial representation `k` over
`Rep k G`, a chain map `φ : P.complex ⟶ Q.complex` covering the identity
augmentation (`φ.f 0 ≫ Q.π.f 0 = P.π.f 0`), a representation `A` and `n : ℕ`,
the composite of the two resolution-independence isomorphisms
`groupCohomologyIso` equals the `homologyMap` of the
precomposition chain map `linYonedaPrecomp P Q φ A`.

This is the Mathlib bar-resolution analogue of the chapter-local
`homologyIsoOp_inv_eq_f_general`.  Both sides of the Tate–Shapiro/`coindIso`
identification are thereby pinned to `homologyMap` of an identity-covering
comparison chain map.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-cor-res (Prop. 1.20) -/
theorem groupCohomologyIso_comparison_eq_homologyMap
    (A : Rep k G) (P Q : ProjectiveResolution (Rep.trivial k G k))
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    (groupCohomologyIso A n Q).inv
        ≫ (groupCohomologyIso A n P).hom
      = HomologicalComplex.homologyMap (linYonedaPrecomp P Q φ A) n := by
  rw [groupCohomologyIso, groupCohomologyIso]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  exact isoExt_comparison_eq_homologyMap P Q φ comm A n

/-- **Lift-independence of the group-cohomology resolution comparison on homology.**
For two projective resolutions `P Q` of the trivial representation `k` over
`Rep k G`, *any* two chain maps `φ ψ : P.complex ⟶ Q.complex` that both cover the
identity augmentation induce the *same* map on the homology of
`ChainComplex.linearYonedaObj`.

This is the group-cohomology specialisation of
`homologyMap_linYonedaPrecomp_eq_of_lifts_id`: both precomposition chain maps are
pinned by `groupCohomologyIso_comparison_eq_homologyMap` to the same
resolution-independent composite `(groupCohomologyIso A n Q).inv ≫
(groupCohomologyIso A n P).hom`, so the induced homology maps coincide regardless
of which identity-covering comparison lift was chosen.

This is the load-bearing handle for the std-side change-of-resolution square of the
Shapiro standard/bar matching: once the standard-side transport (via `barCmpLift`)
and the bar-side transport (via `barChangeOfGroupChainMap`) are both landed on a
common pair of projective resolutions as identity-covering comparison lifts, they
agree on homology by this lemma.
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem groupCohomologyIso_homologyMap_linYonedaPrecomp_eq_of_covers
    (A : Rep k G) (P Q : ProjectiveResolution (Rep.trivial k G k))
    (φ ψ : P.complex ⟶ Q.complex)
    (commφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (commψ : ψ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaPrecomp (R := k) P Q φ A) n
      = HomologicalComplex.homologyMap (linYonedaPrecomp (R := k) P Q ψ A) n :=
  homologyMap_linYonedaPrecomp_eq_of_lifts_id (R := k) P Q φ ψ commφ commψ A n

end TateCohomology
