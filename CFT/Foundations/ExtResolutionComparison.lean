/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.Opposite

/-!
# Ext resolution-comparison helper

For two projective resolutions `P Q` of the *same* object `X` in an abelian,
`R`-linear category with enough projectives, and a chain map
`φ : P.complex ⟶ Q.complex` lifting the identity of `X`, the canonical
comparison of the two `Ext` computations (`ProjectiveResolution.isoExt`) is
realized by precomposition with `φ` on `ChainComplex.linearYonedaObj`.

This is the general helper consumed by the H-side of the Shapiro glue
(`foundations:shapiro`, blueprint Prop. 1.13): it lets the glue compare the two
`groupCohomologyIso`'s built on the bar resolution and the restricted bar
resolution.

The mathematical content is `ProjectiveResolution.isoLeftDerivedObj_hom_naturality`
at `f = 𝟙 X` (where `(F.leftDerived n).map (𝟙 X) = 𝟙`), for the additive functor
`F = ((linearYoneda R C).obj Y).rightOp`; the rest is `op`/`unop`/`homologyUnop`
bookkeeping to transport `F.mapHomologicalComplex` on `φ` into the `unop`'d
precomposition chain map `linYonedaPrecomp φ Y`.
-/

open CategoryTheory Limits Opposite

namespace CFT.Foundations

variable {R : Type*} [Ring R] {C : Type*} [Category C] [Abelian C] [Linear R C]
  [EnoughProjectives C]

section KeyHomologyUnop

variable {V : Type*} [Category V] [Abelian V]
  {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex Vᵒᵖ c} (ψ : K ⟶ L) (n : ι)
  [K.HasHomology n] [L.HasHomology n]
  [K.unop.HasHomology n] [L.unop.HasHomology n]

set_option backward.isDefEq.respectTransparency false in
omit [K.unop.HasHomology n] [L.unop.HasHomology n] in
/-- Naturality of `HomologicalComplex.homologyUnop`: the homology of the
`unop`'d chain map is conjugate to the `unop` of the homology map by the
`homologyUnop` isomorphisms. -/
theorem homologyMap_unopFunctor_map_op :
    HomologicalComplex.homologyMap ((HomologicalComplex.unopFunctor V c).map ψ.op) n =
      (L.homologyUnop n).hom ≫ (HomologicalComplex.homologyMap ψ n).unop ≫
        (K.homologyUnop n).inv := by
  have hop := HomologicalComplex.homologyOp_hom_naturality
      ((HomologicalComplex.unopFunctor V c).map ψ.op) n
  have hround : (HomologicalComplex.opFunctor V c.symm).map
      ((HomologicalComplex.unopFunctor V c).map ψ.op).op = ψ := rfl
  rw [hround] at hop
  apply Quiver.Hom.op_inj
  simp only [HomologicalComplex.homologyUnop, Iso.unop_hom, Iso.unop_inv]
  erw [op_comp, op_comp_unop, Quiver.Hom.op_unop, Category.assoc]
  rw [Iso.eq_inv_comp]
  exact hop.symm

end KeyHomologyUnop

section KeyHomologyOp

variable {V : Type*} [Category V] [Abelian V]
  {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex V c} (φ : K ⟶ L) (n : ι)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `HomologicalComplex.homologyOp`: the homology of the
`op`'d chain map `(opFunctor V c).map φ.op` is conjugate to the `op` of the
homology map by the `homologyOp` isomorphisms.  This is the `opFunctor`
(covariant-side) analogue of `homologyMap_unopFunctor_map_op`; it is the
reusable OUR-side op/unop conjugation handle consumed by the positive-degree
Tate–Shapiro/`coindIso` identification.

The `homologyOpNatIso` isomorphisms are used (rather than `homologyOp`
directly) so the statement type-checks against the functor-form homology of
`(opFunctor V c).obj (op K)`; naturality of that natural isomorphism at
`φ.op` supplies the conjugation. -/
theorem homologyMap_opFunctor_map_op :
    (HomologicalComplex.opFunctor V c ⋙
        HomologicalComplex.homologyFunctor Vᵒᵖ c.symm n).map φ.op =
      (HomologicalComplex.homologyOpNatIso V c n).hom.app (op L) ≫
        (HomologicalComplex.homologyFunctor V c n).op.map φ.op ≫
          (HomologicalComplex.homologyOpNatIso V c n).inv.app (op K) := by
  have hnat := (HomologicalComplex.homologyOpNatIso V c n).hom.naturality φ.op
  rw [← Category.assoc, ← hnat, Category.assoc]
  simp

end KeyHomologyOp

variable {X : C} (P Q : ProjectiveResolution X)

/-- The contravariant precomposition chain map on `linearYonedaObj` induced by a
chain map `φ : P.complex ⟶ Q.complex`: in degree `i` it sends `g : Q.complex.X i ⟶ Y`
to `φ.f i ≫ g`. It is the complex-variable functoriality of
`ChainComplex.linearYonedaObj`, namely `((linearYoneda R C).obj Y).rightOp`
applied by `mapHomologicalComplex` to `φ` and then `unop`'d. -/
noncomputable def linYonedaPrecomp (φ : P.complex ⟶ Q.complex) (Y : C) :
    Q.complex.linearYonedaObj R Y ⟶ P.complex.linearYonedaObj R Y :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map φ).op

omit [EnoughProjectives C] in
/-- `homologyMap` of `linYonedaPrecomp` expressed through `homologyUnop`, ready
to be combined with `isoLeftDerivedObj` naturality. -/
theorem homologyMap_linYonedaPrecomp (φ : P.complex ⟶ Q.complex) (Y : C) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaPrecomp P Q φ Y) n =
      (((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex
            (ComplexShape.down ℕ)).obj Q.complex).homologyUnop n).hom ≫
        (HomologicalComplex.homologyMap
          ((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex
            (ComplexShape.down ℕ)).map φ) n).unop ≫
        (((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex).homologyUnop n).inv :=
  homologyMap_unopFunctor_map_op _ n

set_option backward.isDefEq.respectTransparency false in
/-- **Ext resolution-comparison helper.** For two projective resolutions `P Q`
of the same object `X`, a chain map `φ : P.complex ⟶ Q.complex` lifting the
identity of `X`, an object `Y` and `n : ℕ`, the canonical comparison of the two
`Ext` computations equals `homologyMap` of the precomposition chain map
`linYonedaPrecomp φ Y`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext resolution comparison -/
theorem isoExt_comparison_eq_homologyMap (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (Y : C) (n : ℕ) :
    (Q.isoExt (R := R) n Y).inv ≫ (P.isoExt (R := R) n Y).hom =
      HomologicalComplex.homologyMap (linYonedaPrecomp P Q φ Y) n := by
  rw [homologyMap_linYonedaPrecomp]
  rw [ProjectiveResolution.isoExt, ProjectiveResolution.isoExt]
  set F := ((linearYoneda R C).obj Y).rightOp with hF
  have hkey : (P.isoLeftDerivedObj F n).inv ≫ (Q.isoLeftDerivedObj F n).hom =
      (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ := by
    have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 X) P Q φ
      (comm.trans (Category.comp_id _).symm) F n
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    rw [Iso.inv_comp_eq]
    exact h
  have hkey' : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) n
      = (P.isoLeftDerivedObj F n).inv ≫ (Q.isoLeftDerivedObj F n).hom := hkey.symm
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.unop_hom, Iso.unop_inv,
    Category.assoc]
  congr 1
  rw [← Category.assoc]
  congr 1
  rw [hkey']
  exact unop_comp.symm

/-- **Lift-independence of the `Ext` resolution comparison on homology.**  For two
projective resolutions `P Q` of the same object `X`, *any* two chain maps
`φ ψ : P.complex ⟶ Q.complex` that both lift the identity of `X` induce the *same*
map on the homology of `ChainComplex.linearYonedaObj`.

This is the resolution-independence engine in its lift-choice-free form: both
precomposition chain maps are pinned by `isoExt_comparison_eq_homologyMap` to the
same resolution-independent composite `(Q.isoExt n Y).inv ≫ (P.isoExt n Y).hom`, so
the homology maps coincide regardless of which identity-covering lift was used.
Mathematically this is the homotopy-uniqueness of comparison lifts
(`ProjectiveResolution.liftHomotopy`) transported through the contravariant
`Hom(-, Y)` functor and read off on homology.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext lift-independence on homology -/
theorem homologyMap_linYonedaPrecomp_eq_of_lifts_id
    (φ ψ : P.complex ⟶ Q.complex)
    (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (hψ : ψ.f 0 ≫ Q.π.f 0 = P.π.f 0)
    (Y : C) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaPrecomp (R := R) P Q φ Y) n
      = HomologicalComplex.homologyMap (linYonedaPrecomp (R := R) P Q ψ Y) n := by
  rw [← isoExt_comparison_eq_homologyMap (R := R) P Q φ hφ Y n,
    ← isoExt_comparison_eq_homologyMap (R := R) P Q ψ hψ Y n]

end CFT.Foundations
