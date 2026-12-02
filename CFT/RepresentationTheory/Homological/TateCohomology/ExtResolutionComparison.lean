/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.Opposite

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

@[expose] public section

open CategoryTheory Limits Opposite

namespace TateCohomology

universe v

variable {R : Type*} [Ring R] {C : Type*} [Category.{v} C] [Abelian C] [Linear R C]
  [EnoughProjectives C] [HasExt.{v} C]

section KeyHomologyUnop

variable {V : Type*} [Category V] [Abelian V]
  {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex Vᵒᵖ c} (ψ : K ⟶ L) (n : ι)
  [K.HasHomology n] [L.HasHomology n]
  [K.unop.HasHomology n] [L.unop.HasHomology n]

omit [K.unop.HasHomology n] [L.unop.HasHomology n] in
/-- Naturality of `HomologicalComplex.homologyUnop`: the homology of the
`unop`'d chain map is conjugate to the `unop` of the homology map by the
`homologyUnop` isomorphisms. -/
theorem homologyMap_unopFunctor_map_op :
    HomologicalComplex.homologyMap ((HomologicalComplex.unopFunctor V c).map ψ.op) n =
      (L.homologyUnop n).hom ≫ (HomologicalComplex.homologyMap ψ n).unop ≫
        (K.homologyUnop n).inv :=
  ((Iso.eq_comp_inv _).2 (congrArg Quiver.Hom.unop
    (HomologicalComplex.homologyOp_hom_naturality
      ((HomologicalComplex.unopFunctor V c).map ψ.op) n)).symm).trans (Category.assoc _ _ _)

end KeyHomologyUnop

section KeyHomologyOp

variable {V : Type*} [Category V] [Abelian V]
  {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex V c} (φ : K ⟶ L) (n : ι)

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
          (HomologicalComplex.homologyOpNatIso V c n).inv.app (op K) :=
  (NatIso.naturality_2 _ _).symm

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

omit [EnoughProjectives C] [HasExt.{v} C] in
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

omit [EnoughProjectives C] in
set_option backward.isDefEq.respectTransparency false in
/-- **Ext resolution-comparison helper.** For two projective resolutions `P Q`
of the same object `X`, a chain map `φ : P.complex ⟶ Q.complex` lifting the
identity of `X`, an object `Y` and `n : ℕ`, the canonical comparison of the two
`Ext` computations equals `homologyMap` of the precomposition chain map
`linYonedaPrecomp φ Y`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext resolution comparison -/
theorem isoExt_comparison_eq_homologyMap (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (Y : C) (n : ℕ) :
    (Q.extIsoHomologyLinearYonedaObj (R := R) Y n).inv ≫
        (P.extIsoHomologyLinearYonedaObj (R := R) Y n).hom =
      HomologicalComplex.homologyMap (linYonedaPrecomp P Q φ Y) n := by
  rw [Iso.inv_comp_eq]
  have hPhom : (P.extIsoHomologyLinearYonedaObj (R := R) Y n).hom =
      P.extLinearEquivCohomologyClass.toModuleIso.hom ≫
        (P.complex.linearYonedaObjHomologyIso R Y n n).inv := rfl
  have hQhom : (Q.extIsoHomologyLinearYonedaObj (R := R) Y n).hom =
      Q.extLinearEquivCohomologyClass.toModuleIso.hom ≫
        (Q.complex.linearYonedaObjHomologyIso R Y n n).inv := rfl
  rw [hPhom, hQhom]
  refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
  obtain ⟨f, hf, rfl⟩ := Q.extMk_surjective α (n + 1) rfl
  obtain ⟨φhom, hφhom⟩ : {h : ProjectiveResolution.Hom P Q (𝟙 X) // h.hom = φ} :=
    ⟨⟨φ, by simpa using comm⟩, rfl⟩
  have key : Q.extMk f (n + 1) rfl hf =
      P.extMk (φhom.hom.f n ≫ f) (n + 1) rfl (by simp [← φhom.hom.comm_assoc, hf]) := by
    simpa only [Abelian.Ext.mk₀_id_comp] using
      ProjectiveResolution.mk₀_comp_extMk (R := Q) (f := f) (m := n + 1)
        (hm := rfl) (hf := hf) (φ := φhom)
  conv_lhs => rw [key]
  have bridge : ∀ {M : ProjectiveResolution X} (g : M.complex.X n ⟶ Y)
      (hg : M.complex.d (n + 1) n ≫ g = 0),
      (M.extLinearEquivCohomologyClass (R₀ := R) (M.extMk g (n + 1) rfl hg)) =
        M.extEquivCohomologyClass (M.extMk g (n + 1) rfl hg) := fun _ _ => rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom]
  erw [bridge, bridge, ProjectiveResolution.extEquivCohomologyClass_extMk,
    ProjectiveResolution.extEquivCohomologyClass_extMk]
  simp only [ChainComplex.linearYonedaObjHomologyIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
  conv_rhs => rw [← ModuleCat.comp_apply, ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ModuleCat.comp_apply]
  congr 1
  -- Remaining goal (NAT3): the `extendLinearYonedaObjIso`/`linearLeftHomologyData'` homology
  -- isomorphisms are compatible with precomposition by `φ`, at the level of cocycles.
  -- Layer 3: `linearLeftHomologyData'.homologyIso.inv (mk c) = homologyπ (cyclesIso.inv c)`.
  have key3 : ∀ {K : CochainComplex C ℤ}
      (c : CochainComplex.HomComplex.Cocycle K ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)),
      (ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).homologyIso.inv)
          (CochainComplex.HomComplex.CohomologyClass.mk c) =
        (ModuleCat.Hom.hom ((CochainComplex.linearHomComplex R K
              ((CochainComplex.singleFunctor C 0).obj Y)).homologyπ (n : ℤ)))
          ((ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso.inv) c) := by
    intro K c
    have hpi := (CochainComplex.HomComplex.linearLeftHomologyData' R K
      ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
      ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).π_comp_homologyIso_inv
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ c) hpi
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h2
  erw [key3, key3]
  -- Layer 2: `homologyMap ψ (homologyπ z) = homologyπ (cyclesMap ψ z)`.
  have hnat : ∀ {A B : CochainComplex (ModuleCat R) ℤ} (ψ : A ⟶ B) (z : (A.cycles (n : ℤ))),
      (ModuleCat.Hom.hom (HomologicalComplex.homologyMap ψ (n : ℤ)))
          ((ModuleCat.Hom.hom (A.homologyπ (n : ℤ))) z) =
        (ModuleCat.Hom.hom (B.homologyπ (n : ℤ)))
          ((ModuleCat.Hom.hom (HomologicalComplex.cyclesMap ψ (n : ℤ))) z) := by
    intro A B ψ z
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (HomologicalComplex.homologyπ_naturality ψ (n : ℤ))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  rw [hnat, hnat, hnat]
  congr 1
  -- Reduce the cycles equation by injectivity of `iCycles`.
  have hci : ∀ {A B : CochainComplex (ModuleCat R) ℤ} (ψ : A ⟶ B) (x : (A.cycles (n : ℤ))),
      (ModuleCat.Hom.hom (B.iCycles (n : ℤ))) ((ModuleCat.Hom.hom
          (HomologicalComplex.cyclesMap ψ (n : ℤ))) x) =
        (ModuleCat.Hom.hom (ψ.f (n : ℤ))) ((ModuleCat.Hom.hom (A.iCycles (n : ℤ))) x) := by
    intro A B ψ x
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ x)
      (HomologicalComplex.cyclesMap_i ψ (n : ℤ))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  have hcyc : ∀ {K : CochainComplex C ℤ}
      (c : CochainComplex.HomComplex.Cocycle K ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)),
      (ModuleCat.Hom.hom ((CochainComplex.linearHomComplex R K
            ((CochainComplex.singleFunctor C 0).obj Y)).iCycles (n : ℤ)))
          ((ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso.inv) c) =
        (CochainComplex.HomComplex.Cocycle.toCochainLinearMap R K
          ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) c := by
    intro K c
    have hii := (CochainComplex.HomComplex.linearLeftHomologyData' R K
      ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
      ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso_inv_comp_iCycles
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ c) hii
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.HomComplex.linearLeftHomologyData'_i, ModuleCat.hom_ofHom] at h2
    exact h2
  have hmono := (ModuleCat.mono_iff_injective
    (((P.complex.linearYonedaObj R Y).extend ComplexShape.embeddingUpNat).iCycles (n : ℤ))).1
    inferInstance
  refine hmono ?_
  rw [hci, hci, hci, hcyc, hcyc]
  have hfn : ComplexShape.embeddingUpNat.f n = (↑n : ℤ) := rfl
  have hsmul : ∀ {M N : ModuleCat.{v} R} (m : M ⟶ N) (σ : ℤˣ) (x : M),
      ModuleCat.Hom.hom m (σ • x) = σ • ModuleCat.Hom.hom m x := by
    intro M N m σ x
    simp only [Units.smul_def]
    exact map_zsmul (ModuleCat.Hom.hom m) (σ : ℤ) x
  have hC_gen : ∀ (K : ChainComplex C ℕ)
      (hfn' : ComplexShape.embeddingUpNat.f n = (↑n : ℤ)) (g : K.X n ⟶ Y),
      ModuleCat.Hom.hom ((K.extendLinearYonedaObjIso R Y).inv.f (↑n : ℤ))
          (CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0)) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
            ComplexShape.embeddingUpNat hfn').inv g := by
    intro K hfn' g
    have key_hom : ModuleCat.Hom.hom ((K.extendLinearYonedaObjIso R Y).hom.f (↑n : ℤ))
          (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
            ComplexShape.embeddingUpNat hfn').inv g) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0) := by
      have hmorph : (K.extendLinearYonedaObjIso R Y).hom.f (↑n : ℤ) =
          (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
              ComplexShape.embeddingUpNat hfn').hom ≫
            (K.linearYonedaObjXIso R Y (↑n) n rfl).hom := by
        rw [ChainComplex.extendLinearYonedaObjIso]
        simp only [Iso.trans_hom, HomologicalComplex.comp_f, Functor.mapIso_hom, asIso_hom,
          ComplexShape.Embedding.extendFunctor_map]
        rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hfn',
          HomologicalComplex.ιStupidTrunc_f,
          HomologicalComplex.ιStupidTruncf'_eq _ ComplexShape.embeddingUpNat hfn']
        simp only [ChainComplex.linearYonedaObjIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
          Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.restrictionXIso]
        simp
      have hinner : ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
            ComplexShape.embeddingUpNat hfn').hom
            (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
              ComplexShape.embeddingUpNat hfn').inv g) = g := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
          LinearMap.id_apply]
      rw [hmorph, ModuleCat.hom_comp, LinearMap.comp_apply, hinner]
      erw [K.linearYonedaObjXIso_hom_apply R Y (-↑n) (↑n) n g (by simp) (by simp)]
    have hcancel : ModuleCat.Hom.hom ((K.extendLinearYonedaObjIso R Y).inv.f (↑n:ℤ))
        (ModuleCat.Hom.hom ((K.extendLinearYonedaObjIso R Y).hom.f (↑n:ℤ))
          (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
            ComplexShape.embeddingUpNat hfn').inv g)) =
        ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
            ComplexShape.embeddingUpNat hfn').inv g := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
        Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    have hk2 : CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          ModuleCat.Hom.hom ((K.extendLinearYonedaObjIso R Y).hom.f (↑n : ℤ))
            (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (K.linearYonedaObj R Y)
              ComplexShape.embeddingUpNat hfn').inv g) := by
      rw [key_hom, smul_smul, Int.units_mul_self, one_smul]
    rw [hk2, hsmul, hcancel]
  have hLYP : ∀ (g : Q.complex.X n ⟶ Y),
      ModuleCat.Hom.hom ((linYonedaPrecomp (R := R) P Q φ Y).f n) g = φ.f n ≫ g := by
    intro g
    simp only [linYonedaPrecomp, HomologicalComplex.unopFunctor_map_f,
      Functor.mapHomologicalComplex_map_f, Functor.rightOp_map, Quiver.Hom.unop_op]
    rfl
  have hinnerQ : ModuleCat.Hom.hom (HomologicalComplex.extendXIso (Q.complex.linearYonedaObj R Y)
        ComplexShape.embeddingUpNat hfn).hom
        (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (Q.complex.linearYonedaObj R Y)
          ComplexShape.embeddingUpNat hfn).inv f) = f := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  simp only [CochainComplex.HomComplex.Cocycle.toCochainLinearMap_apply,
    CochainComplex.HomComplex.Cocycle.toSingleMk_coe,
    ProjectiveResolution.cochainComplexXIso]
  rw [hC_gen P.complex hfn (φhom.hom.f n ≫ f), hC_gen Q.complex hfn f, hsmul,
    HomologicalComplex.extendMap_f (linYonedaPrecomp (R := R) P Q φ Y)
      ComplexShape.embeddingUpNat hfn,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    hinnerQ, hLYP]
  rw [hφhom]

omit [EnoughProjectives C] in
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

end TateCohomology
