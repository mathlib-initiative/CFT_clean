/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import CFT.ForMathlib.RepresentationTheory.Rep.Basic

/-!
# Projective-resolution comparison handle for `groupHomologyIso`

The homology-side analogue of the cohomology handle
`CFT.Foundations.groupCohomologyIso_comparison_eq_homologyMap`
(`CFT/Foundations/GroupCohomologyIsoComparison.lean`).

The resolution-independence isomorphism `groupHomologyIso`, which identifies
group homology computed by *any* projective resolution `P` of the trivial
representation `k` with the homology of `(A ⊗ P)_G`, is pinned to the
`homologyMap` of the `coinvariantsTensor`-image of *any*
identity-augmentation-covering comparison chain map between two such resolutions.

The proof mirrors the cohomology handle: unfolding
`groupHomologyIso = groupHomologyIsoTor ≪≫ torIso` cancels the shared,
resolution-independent factor `groupHomologyIsoTor`, leaving a `torIso`
comparison, which is the `isoLeftDerivedObj` naturality of the covariant functor
`F = (Rep.coinvariantsTensor k G).obj A`, identified via
`Functor.leftDerived_map_eq` / `isoLeftDerivedObj_hom_naturality`.

Direction note.  Because the homology functor `F` is *covariant* (unlike the
contravariant `linearYoneda` of the cohomology/Ext handle, whose `op` reverses
the arrows), for a comparison chain map `φ : P.complex ⟶ Q.complex` the
well-typed comparison identity places `P` on the `inv` side and `Q` on the `hom`
side: `(groupHomologyIso A n P).inv ≫ (groupHomologyIso A n Q).hom`.  This is the
faithful homology transpose of the cohomology handle's `Q.inv ≫ P.hom`, which
there pairs with the *reversed* precomposition map `Q ⟶ P`.

Blueprint: `foundations:shapiro` (Prop. 1.13).
-/

open CategoryTheory Limits

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- **Projective-resolution comparison handle for `groupHomologyIso`.**
For two projective resolutions `P Q` of the trivial representation `k` over
`Rep k G`, a chain map `φ : P.complex ⟶ Q.complex` covering the identity
augmentation (`φ.f 0 ≫ Q.π.f 0 = P.π.f 0`), a coefficient representation `A` and
`n : ℕ`, the composite of the two resolution-independence isomorphisms
`groupHomologyIso` equals the `homologyMap` of the `coinvariantsTensor`-image of
`φ` with coefficient `A`.

This is the homology analogue of
`groupCohomologyIso_comparison_eq_homologyMap`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_comparison_eq_homologyMap [DecidableEq G]
    (A : Rep k G) (P Q : ProjectiveResolution (Rep.trivial k G k))
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    (groupHomologyIso A n P).inv
        ≫ (groupHomologyIso A n Q).hom
      = HomologicalComplex.homologyMap
          (((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ)) n := by
  set F : Rep.{u} k G ⥤ ModuleCat k := (Rep.coinvariantsTensor k G).obj A with hF
  rw [groupHomologyIso, groupHomologyIso]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  -- `torIso A P n = P.isoLeftDerivedObj F n`, so this is `isoLeftDerivedObj` naturality
  -- for the identity morphism `𝟙 (trivial k)`, i.e. `Functor.leftDerived_map_eq`.
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 (Rep.trivial k G k)) P Q φ (by simpa using comm) F n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  -- `torIso A · n = ·.isoLeftDerivedObj F n` definitionally, so `Iso.inv_comp_eq`
  -- turns the goal into `hnat`.
  rw [Iso.inv_comp_eq]
  exact hnat

/-- **Covers engine for `groupHomologyIso` (homology-side lift independence).**
Any two identity-augmentation-covering comparison chain maps `φ ψ : P.complex ⟶ Q.complex`
between projective resolutions of the trivial representation induce the *same* homology map
of the `coinvariantsTensor`-image, because by
`groupHomologyIso_comparison_eq_homologyMap` both equal the resolution-independent
composite `(groupHomologyIso A n P).inv ≫ (groupHomologyIso A n Q).hom` (which does not
mention the lift).

This is the ℤ / homology analogue of the cohomology covers engine
`CFT.Foundations.groupCohomologyIso_homologyMap_linYonedaPrecomp_eq_of_covers`
(`CFT/Foundations/GroupCohomologyIsoComparison.lean`), and is the load-bearing handle
for the H-side change-of-resolution square in the ℤ/homology Shapiro standard/bar
matching (mirror of the ℕ template `homologyMap_ThetaStd_comp_barComparison_matching`).

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_homologyMap_coinvariantsTensor_eq_of_covers
    (A : Rep k G) (P Q : ProjectiveResolution (Rep.trivial k G k))
    (φ ψ : P.complex ⟶ Q.complex)
    (commφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (commψ : ψ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex
            (ComplexShape.down ℕ)).map φ)) n
      = HomologicalComplex.homologyMap
          (((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex
              (ComplexShape.down ℕ)).map ψ)) n := by
  classical
  rw [← groupHomologyIso_comparison_eq_homologyMap A P Q φ commφ n,
    ← groupHomologyIso_comparison_eq_homologyMap A P Q ψ commψ n]

end CFT.Foundations
