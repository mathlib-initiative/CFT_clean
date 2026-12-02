/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ExtResolutionComparison


/-!
# Foundations: Shapiro glue

This file collects the resolution/`linearYonedaObj`-level glue used to prove the
`res` correspondence for Shapiro's lemma
(`TateCohomology.res_eq_sh_comp`, blueprint `foundations:shapiro`, Prop. 1.13).
It has two halves.

## G-side (identity group map) compatibility

The compatibility between the two functorialities of group cohomology in the
coefficient module:

* the inhomogeneous-cochain functoriality `groupCohomology.map (id) f n =
  homologyMap (cochainsMap (id) f) n` (`.../GroupCohomology/Functoriality.lean`),
  and
* the `groupCohomologyIso`/`linearYonedaObj` picture built from an arbitrary
  projective resolution `P` of the trivial representation
  (`groupCohomologyIso`, `.../GroupCohomology/Basic.lean`).

The main result `TateCohomology.map_eq_groupCohomologyIso` states, for any group
`G`, any projective resolution `P` of `Rep.trivial k G k`, coefficient
representations `A B : Rep k G` and a morphism `f : A ⟶ B`:
```
groupCohomology.map (id) f n =
  (groupCohomologyIso A n P).hom ≫
    homologyMap (linYonedaMap P.complex f) n ≫
    (groupCohomologyIso B n P).inv
```
It is assembled from two naturality squares — the `isoExt` square and the
`groupCohomologyIsoExt` square — whose proofs are deferred to
`foundations-11-1-2-1-1-1` and `foundations-11-1-2-1-1-2`.

`linYonedaMap` (the coefficient-functoriality of `ChainComplex.linearYonedaObj`)
is defined here so that `CFT/Foundations/Shapiro.lean` can import it.

## H-side (subgroup-inclusion) glue

The subgroup-inclusion half relates the restriction map (= `TateCohomology.res`)
to the resolution/`linearYonedaObj` picture that `groupCohomology.coindIso` is
built on.  The mediating chain map is the **restriction of homs**
`resHomChainMap`, which in degree `i` sends a `G`-hom `g : Pᵢ ⟶ B` (with
`Pᵢ = free k G (Fin i → G)` the bar resolution) to
`(resFunctor H.subtype).map g : Res Pᵢ ⟶ Res B`.  The resolution `shRes H` (the
restricted bar resolution, resolving the trivial `H`-representation) also lives
here and is reused by `CFT/Foundations/Shapiro.lean`.

## Reuse

Per `skeleton.md` the node `foundations:shapiro` is
`reuse: groupCohomology.coindIso`; the objects here are the coefficient/group
functoriality of `ChainComplex.linearYonedaObj` (also under `resFunctor`), which
Mathlib does not package.
-/

@[expose] public section

open CategoryTheory Rep

namespace TateCohomology

universe u v

variable {k G : Type u} [CommRing k] [Group G]

lemma HomologicalComplex.unop_op {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} [CategoryWithHomology V]
    {K : HomologicalComplex Vᵒᵖ c} : K.unop.op = K := rfl

lemma HomologicalComplex.op_unop {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} [CategoryWithHomology V]
    {K : HomologicalComplex V c} : K.op.unop = K := rfl

/-- Postcomposition map on a `linearYonedaObj` complex induced by a coefficient
morphism `f : A ⟶ B`. On degree `i` it sends `g : Xᵢ ⟶ A` to `g ≫ f`.

This is the coefficient-functoriality of `ChainComplex.linearYonedaObj` that
Mathlib does not package as a functor; it is the intermediate map appearing in
the naturality squares for Shapiro's lemma. -/
noncomputable def linYonedaMap {H : Type u} [Group H]
    (X : ChainComplex (Rep k H) ℕ) {A B : Rep.{u} k H} (f : A ⟶ B) :
    X.linearYonedaObj k A ⟶ X.linearYonedaObj k B where
  f i := ModuleCat.ofHom <| Linear.rightComp _ _ f
  comm' i j _ := by
    ext
    simp [Linear.leftComp_apply _, Linear.rightComp_apply _]

-- Transparent wrapper: `linYonedaMap` is levelwise `Linear.rightComp _ _ f`, i.e. a relabelling
-- of postcomposition on the linear-Yoneda complex; tagging it removes the defeq seam in its
-- consumers (`TateCohomology.Shapiro.shPhi_naturality`) (PORT_STANDARD.md §5).
attribute [implicit_reducible] linYonedaMap

/-- Naturality of `HomologicalComplex.homologyUnop` in the complex: a chain map
`φ` in the opposite category induces, on homology, the `unop` of `homologyMap φ`
compatibly with the `homologyUnop` identifications. -/
lemma homologyUnop_hom_naturality {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} [CategoryWithHomology V]
    {K L : HomologicalComplex Vᵒᵖ c} (μ : K ⟶ L) (n : ι) :
    HomologicalComplex.homologyMap ((HomologicalComplex.unopFunctor V c).map μ.op) n ≫
        (K.homologyUnop n).hom
      = (L.homologyUnop n).hom ≫ (HomologicalComplex.homologyMap μ n).unop := by
  have hψμ : (HomologicalComplex.opFunctor V c.symm).map
      ((HomologicalComplex.unopFunctor V c).map μ.op).op = μ := by ext; simp
  have H := HomologicalComplex.homologyOp_hom_naturality
      ((HomologicalComplex.unopFunctor V c).map μ.op) n
  rw [hψμ] at H
  rw! (castMode := .all) [HomologicalComplex.unopFunctor_obj V c (Opposite.op K)] at H ⊢ --works
  simpa [HomologicalComplex.unopFunctor, HomologicalComplex.homologyUnop,
    HomologicalComplex.homologyOp, Iso.unop] using congr(Quiver.Hom.unop $H).symm

/-- The projective resolution of the trivial `k`-linear `H`-representation `k`
obtained by restricting the bar resolution of `k` over `G` along `H ⊆ G`. This is
the resolution `groupCohomology.coindIso` (Shapiro's lemma) is built on.
`CFT/Foundations/Shapiro.lean` imports this file and reuses `shRes`. -/
noncomputable def shRes (H : Subgroup G) :
    ProjectiveResolution (Rep.trivial k H k) :=
  (resFunctor H.subtype).mapProjectiveResolution (barResolution k G)

-- Transparent wrapper: `shRes` is a one-term functor image of the bar resolution; tagging it
-- removes the defeq seams in its consumers in `CFT/Foundations/Shapiro.lean`
-- (`sh_zero`, `shPhi_naturality`) (PORT_STANDARD.md §5).
attribute [implicit_reducible] shRes

/-- **Restriction of homs.** The chain map
`(barResolution k G).complex.linearYonedaObj k B ⟶
  (shRes H).complex.linearYonedaObj k (Rep.res H.subtype B)`
sending, in degree `i`, a `G`-hom `g : Pᵢ ⟶ B` to
`(resFunctor H.subtype).map g : Res Pᵢ ⟶ Res B`.

Here `(shRes H).complex = (resFunctor H.subtype).mapHomologicalComplex _ ⬝` the
bar resolution complex, so its degree-`i` object is `Res Pᵢ` and its coefficient
target is `Res B = (resFunctor H.subtype).obj B`; `resHomChainMap` is the
levelwise action of `resFunctor H.subtype` on hom-modules. Commutativity is the
functoriality of `resFunctor H.subtype` applied to `d ≫ g`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — restriction-of-homs chain map -/
noncomputable def resHomChainMap (H : Subgroup G) (B : Rep k G) :
    (barResolution k G).complex.linearYonedaObj k B ⟶
      (shRes H).complex.linearYonedaObj k (Rep.res H.subtype B) where
  f i := ModuleCat.ofHom
    { toFun := fun g => (resFunctor H.subtype).map g
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  comm' i j _ := by
    ext g
    exact ((resFunctor H.subtype).map_comp _ _).symm

-- Transparent wrapper: `resHomChainMap` is the levelwise action of `resFunctor H.subtype` on
-- hom-modules (a `where`-structure whose `f i` is `ModuleCat.ofHom` of `(resFunctor _).map`);
-- tagging it removes the defeq seam in its consumers (PORT_STANDARD.md §5).
attribute [implicit_reducible] resHomChainMap

/-- **`groupCohomologyIsoExt`, unfolded.** Its defining equation: `isoOfQuasiIsoAt` of
`inhomogeneousCochainsIso A`, followed by the inverse of `barResolution.extIso`, typed through
`groupCohomology A n` like the left side.

Mathlib's body of `groupCohomologyIsoExt` carries its own abstracted `EnoughProjectives` proof
inside `Ext`, and the kernel reconciles it with the declared `Ext` by unfolding both sides. Stating
the equation once here makes the kernel pay for that once; the proofs below rewrite with this lemma
instead of unfolding the definition themselves. -/
theorem groupCohomologyIsoExt_eq_trans (A : Rep k G) (n : ℕ) :
    groupCohomologyIsoExt A n =
      (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n ≪≫
        (Rep.barResolution.extIso k G A n).symm : groupCohomology A n ≅ _) := by
  rw [groupCohomologyIsoExt]
  rfl

/-- **`groupCohomologyIso`, unfolded.** Its defining equation: `groupCohomologyIsoExt` followed
by `P.isoExt`. As for `groupCohomologyIsoExt_eq_trans`, the kernel's comparison of Mathlib's body
with the declared type is paid once here rather than in every proof that unfolds the definition. -/
theorem groupCohomologyIso_eq_trans (A : Rep k G) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    groupCohomologyIso A n P = groupCohomologyIsoExt A n ≪≫
      P.extIsoHomologyLinearYonedaObj A n := by
  rw [groupCohomologyIso]

set_option backward.isDefEq.respectTransparency false in
/-- **G-side cancellation.** For the *bar* resolution the two comparison isos to
`Ext` (`groupCohomologyIsoExt`'s `barResolution.extIso` and
`groupCohomologyIso`'s `ProjectiveResolution.isoExt`) coincide, so
`groupCohomologyIso B n (barResolution k G)` is simply the homology map of
`inhomogeneousCochainsIso`. This is the ingredient that lets the `G`-side of the
glue collapse to a purely cochain-level comparison (no resolution comparison on
the `G` side).
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupCohomologyIso_barResolution_hom (B : Rep k G) (n : ℕ) :
    (groupCohomologyIso B n (barResolution k G)).hom =
      HomologicalComplex.homologyMap
        (groupCohomology.inhomogeneousCochainsIso B).hom n := by
  rw [groupCohomologyIso_eq_trans, groupCohomologyIsoExt_eq_trans]
  simp only [Rep.barResolution.extIso, Iso.trans_hom, Iso.symm_hom, isoOfQuasiIsoAt_hom,
    Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

section IsoExtNaturalityLinear

variable (R : Type*) [CommRing R] {C : Type*} [Category.{v} C] [Abelian C] [Linear R C]
  [EnoughProjectives C] [HasExt.{v} C]

omit [EnoughProjectives C] in
set_option backward.isDefEq.respectTransparency false in
/-- **`extIsoHomologyLinearYonedaObj` naturality in the coefficient, any `R`-linear abelian
category.** For a projective resolution `P` of `X` and `f : A ⟶ B`, any chain map `φ` equal to
the postcomposition map `Hom(P, A) ⟶ Hom(P, B)` (in its `unopFunctor`/`mapHomologicalComplex`
spelling) corresponds, across the inverses of `P.extIsoHomologyLinearYonedaObj`, to the action
of the `Ext`-bifunctor in its second variable (`Abelian.linearExtFunctor`).
`isoExt_inv_naturality_general` instantiates it at `Rep k G`. -/
theorem isoExt_inv_naturality_linear {X : C} (P : ProjectiveResolution X) {A B : C}
    (f : A ⟶ B) (n : ℕ) (φ : P.complex.linearYonedaObj R A ⟶ P.complex.linearYonedaObj R B)
    (hφ : φ = (HomologicalComplex.unopFunctor (ModuleCat R) (ComplexShape.down ℕ)).map
        ((NatTrans.mapHomologicalComplex (NatTrans.rightOp ((linearYoneda R C).map f))
            (ComplexShape.down ℕ)).app P.complex).op) :
    HomologicalComplex.homologyMap φ n ≫ (P.extIsoHomologyLinearYonedaObj B n).inv =
      (P.extIsoHomologyLinearYonedaObj A n).inv ≫
        ((Abelian.linearExtFunctor R C n).obj (Opposite.op X)).map f := by
  -- Transpose to the `.hom` form: `iA.hom ≫ homologyMap φ n = Emap ≫ iB.hom`.
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have hAhom : (P.extIsoHomologyLinearYonedaObj (R := R) A n).hom =
      P.extLinearEquivCohomologyClass.toModuleIso.hom ≫
        (P.complex.linearYonedaObjHomologyIso R A n n).inv := rfl
  have hBhom : (P.extIsoHomologyLinearYonedaObj (R := R) B n).hom =
      P.extLinearEquivCohomologyClass.toModuleIso.hom ≫
        (P.complex.linearYonedaObjHomologyIso R B n n).inv := rfl
  rw [hAhom, hBhom]
  refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
  obtain ⟨g, hg, rfl⟩ := P.extMk_surjective α (n + 1) rfl
  have bridge : ∀ {Y' : C} (g' : P.complex.X n ⟶ Y')
      (hg' : P.complex.d (n + 1) n ≫ g' = 0),
      (P.extLinearEquivCohomologyClass (R₀ := R) (P.extMk g' (n + 1) rfl hg')) =
        P.extEquivCohomologyClass (P.extMk g' (n + 1) rfl hg') := fun _ _ => rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, Abelian.linearExtFunctor_obj, Abelian.linearExtFunctorObj_map,
    Abelian.Ext.postcompOfLinear, LinearMap.flip_apply,
    Abelian.Ext.bilinearCompOfLinear_apply_apply]
  rw [P.extMk_comp_mk₀]
  erw [bridge, bridge, ProjectiveResolution.extEquivCohomologyClass_extMk,
    ProjectiveResolution.extEquivCohomologyClass_extMk]
  simp only [ChainComplex.linearYonedaObjHomologyIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
  conv_lhs => rw [← ModuleCat.comp_apply, ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ModuleCat.comp_apply]
  congr 1
  -- Layer 3: `linearLeftHomologyData'.homologyIso.inv (mk c) = homologyπ (cyclesIso.inv c)`.
  have key3 : ∀ {Y' : C} {K : CochainComplex C ℤ}
      (c : CochainComplex.HomComplex.Cocycle K ((CochainComplex.singleFunctor C 0).obj Y') (n : ℤ)),
      (ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y') ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).homologyIso.inv)
          (CochainComplex.HomComplex.CohomologyClass.mk c) =
        (ModuleCat.Hom.hom ((CochainComplex.linearHomComplex R K
              ((CochainComplex.singleFunctor C 0).obj Y')).homologyπ (n : ℤ)))
          ((ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y') ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso.inv) c) := by
    intro Y' K c
    have hpi := (CochainComplex.HomComplex.linearLeftHomologyData' R K
      ((CochainComplex.singleFunctor C 0).obj Y') ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
      ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).π_comp_homologyIso_inv
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ c) hpi
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h2
  erw [key3, key3]
  -- Layer 2: `homologyMap ψ (homologyπ z) = homologyπ (cyclesMap ψ z)`.
  have hnat : ∀ {K L : CochainComplex (ModuleCat R) ℤ} (ψ : K ⟶ L) (z : (K.cycles (n : ℤ))),
      (ModuleCat.Hom.hom (HomologicalComplex.homologyMap ψ (n : ℤ)))
          ((ModuleCat.Hom.hom (K.homologyπ (n : ℤ))) z) =
        (ModuleCat.Hom.hom (L.homologyπ (n : ℤ)))
          ((ModuleCat.Hom.hom (HomologicalComplex.cyclesMap ψ (n : ℤ))) z) := by
    intro K L ψ z
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (HomologicalComplex.homologyπ_naturality ψ (n : ℤ))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  rw [hnat, hnat, hnat]
  congr 1
  -- Reduce the cycles equation by injectivity of `iCycles`.
  have hci : ∀ {K L : CochainComplex (ModuleCat R) ℤ} (ψ : K ⟶ L) (x : (K.cycles (n : ℤ))),
      (ModuleCat.Hom.hom (L.iCycles (n : ℤ))) ((ModuleCat.Hom.hom
          (HomologicalComplex.cyclesMap ψ (n : ℤ))) x) =
        (ModuleCat.Hom.hom (ψ.f (n : ℤ))) ((ModuleCat.Hom.hom (K.iCycles (n : ℤ))) x) := by
    intro K L ψ x
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ x)
      (HomologicalComplex.cyclesMap_i ψ (n : ℤ))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  have hcyc : ∀ {Y' : C} {K : CochainComplex C ℤ}
      (c : CochainComplex.HomComplex.Cocycle K ((CochainComplex.singleFunctor C 0).obj Y') (n : ℤ)),
      (ModuleCat.Hom.hom ((CochainComplex.linearHomComplex R K
            ((CochainComplex.singleFunctor C 0).obj Y')).iCycles (n : ℤ)))
          ((ModuleCat.Hom.hom (CochainComplex.HomComplex.linearLeftHomologyData' R K
            ((CochainComplex.singleFunctor C 0).obj Y') ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
            ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso.inv) c) =
        (CochainComplex.HomComplex.Cocycle.toCochainLinearMap R K
          ((CochainComplex.singleFunctor C 0).obj Y') (n : ℤ)) c := by
    intro Y' K c
    have hii := (CochainComplex.HomComplex.linearLeftHomologyData' R K
      ((CochainComplex.singleFunctor C 0).obj Y') ((ComplexShape.up ℤ).prev (n : ℤ)) (n : ℤ)
      ((ComplexShape.up ℤ).next (n : ℤ)) (by simp) (by simp)).cyclesIso_inv_comp_iCycles
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ c) hii
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.HomComplex.linearLeftHomologyData'_i, ModuleCat.hom_ofHom] at h2
    exact h2
  have hmono := (ModuleCat.mono_iff_injective
    (((P.complex.linearYonedaObj R B).extend ComplexShape.embeddingUpNat).iCycles (n : ℤ))).1
    inferInstance
  refine hmono ?_
  rw [hci, hci, hci, hcyc, hcyc]
  have hfn : ComplexShape.embeddingUpNat.f n = (↑n : ℤ) := rfl
  have hsmul : ∀ {M N : ModuleCat.{v} R} (m : M ⟶ N) (σ : ℤˣ) (x : M),
      ModuleCat.Hom.hom m (σ • x) = σ • ModuleCat.Hom.hom m x := by
    intro M N m σ x
    simp only [Units.smul_def]
    exact map_zsmul (ModuleCat.Hom.hom m) (σ : ℤ) x
  have hC_gen : ∀ (Y' : C)
      (hfn' : ComplexShape.embeddingUpNat.f n = (↑n : ℤ)) (g : P.complex.X n ⟶ Y'),
      ModuleCat.Hom.hom ((P.complex.extendLinearYonedaObjIso R Y').inv.f (↑n : ℤ))
          (CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso P.complex ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0)) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
            ComplexShape.embeddingUpNat hfn').inv g := by
    intro Y' hfn' g
    have key_hom : ModuleCat.Hom.hom ((P.complex.extendLinearYonedaObjIso R Y').hom.f (↑n : ℤ))
          (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
            ComplexShape.embeddingUpNat hfn').inv g) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso P.complex ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0) := by
      have hmorph : (P.complex.extendLinearYonedaObjIso R Y').hom.f (↑n : ℤ) =
          (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
              ComplexShape.embeddingUpNat hfn').hom ≫
            (P.complex.linearYonedaObjXIso R Y' (↑n) n rfl).hom := by
        rw [ChainComplex.extendLinearYonedaObjIso]
        simp only [Iso.trans_hom, HomologicalComplex.comp_f, Functor.mapIso_hom, asIso_hom,
          ComplexShape.Embedding.extendFunctor_map]
        rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hfn',
          HomologicalComplex.ιStupidTrunc_f,
          HomologicalComplex.ιStupidTruncf'_eq _ ComplexShape.embeddingUpNat hfn']
        simp only [ChainComplex.linearYonedaObjIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
          Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.restrictionXIso]
        simp
      have hinner : ModuleCat.Hom.hom
            (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
            ComplexShape.embeddingUpNat hfn').hom
            (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
              ComplexShape.embeddingUpNat hfn').inv g) = g := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
          LinearMap.id_apply]
      rw [hmorph, ModuleCat.hom_comp, LinearMap.comp_apply, hinner]
      erw [P.complex.linearYonedaObjXIso_hom_apply R Y' (-↑n) (↑n) n g (by simp) (by simp)]
    have hcancel : ModuleCat.Hom.hom ((P.complex.extendLinearYonedaObjIso R Y').inv.f (↑n:ℤ))
        (ModuleCat.Hom.hom ((P.complex.extendLinearYonedaObjIso R Y').hom.f (↑n:ℤ))
          (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
            ComplexShape.embeddingUpNat hfn').inv g)) =
        ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
            ComplexShape.embeddingUpNat hfn').inv g := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
        Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    have hk2 : CochainComplex.HomComplex.Cochain.toSingleMk
            ((HomologicalComplex.extendXIso P.complex ComplexShape.embeddingDownNat
              (i := n) (i' := (-↑n : ℤ)) (by simp)).hom ≫ g)
            (by simp : (-↑n) + (↑n : ℤ) = 0) =
        (↑n * (↑n + 1) / 2 : ℤ).negOnePow •
          ModuleCat.Hom.hom ((P.complex.extendLinearYonedaObjIso R Y').hom.f (↑n : ℤ))
            (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R Y')
              ComplexShape.embeddingUpNat hfn').inv g) := by
      rw [key_hom, smul_smul, Int.units_mul_self, one_smul]
    rw [hk2, hsmul, hcancel]
  have hLYP : ∀ (g : P.complex.X n ⟶ A), ModuleCat.Hom.hom (φ.f n) g = g ≫ f := by
    intro g
    rw [hφ]
    simp only [HomologicalComplex.unopFunctor_map_f, Quiver.Hom.unop_op]
    rfl
  have hinnerA : ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R A)
        ComplexShape.embeddingUpNat hfn).hom
        (ModuleCat.Hom.hom (HomologicalComplex.extendXIso (P.complex.linearYonedaObj R A)
          ComplexShape.embeddingUpNat hfn).inv g) = g := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  simp only [CochainComplex.HomComplex.Cocycle.toCochainLinearMap_apply,
    CochainComplex.HomComplex.Cocycle.toSingleMk_coe,
    ProjectiveResolution.cochainComplexXIso]
  rw [hC_gen A hfn g, hC_gen B hfn (g ≫ f), hsmul,
    HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat hfn,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    hinnerA, hLYP]

end IsoExtNaturalityLinear

/-- **Sub-square (isoExt naturality), general resolution.** For an arbitrary
projective resolution `P` of the trivial representation `Rep.trivial k G k`,
`ProjectiveResolution.isoExt` computing `Extⁿ(k, -)` from `P` is natural in the
coefficient object: the postcomposition map `linYonedaMap` on
`Hom(P, -)` corresponds, across the inverse isomorphisms, to the action of the
`Ext`-bifunctor in its second variable.

This is the arbitrary-`P` generalisation of `isoExt_inv_naturality` (Shapiro.lean).
blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality (isoExt square) -/
theorem isoExt_inv_naturality_general (P : ProjectiveResolution (Rep.trivial k G k))
    {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaMap P.complex f) n ≫
        (P.extIsoHomologyLinearYonedaObj B n).inv =
      (P.extIsoHomologyLinearYonedaObj A n).inv ≫
        ((Abelian.linearExtFunctor k (Rep k G) n).obj (Opposite.op (Rep.trivial k G k))).map f := by
  have hL : linYonedaMap P.complex f =
      (HomologicalComplex.unopFunctor (ModuleCat k) (ComplexShape.down ℕ)).map
        ((NatTrans.mapHomologicalComplex (NatTrans.rightOp ((linearYoneda k (Rep k G)).map f))
            (ComplexShape.down ℕ)).app P.complex).op := rfl
  exact isoExt_inv_naturality_linear k P f n _ hL

/-- **Chain-level naturality square (a).** The complex isomorphism
`inhomogeneousCochainsIso A : inhomogeneousCochains A ≅ (barComplex).linearYonedaObj A`
is natural in the coefficient module `A`: the coefficient-functorial cochain map
`cochainsMap (id) f` corresponds, across the isomorphisms, to postcomposition by
`f` (`linYonedaMap`) on `Hom(barComplex, -)`. This is the cochain-level content of
square (a) feeding `groupCohomologyIsoExt_inv_naturality`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — inhomogeneousCochainsIso naturality -/
theorem cochainsMap_comp_inhomogeneousCochainsIso_hom {H : Type u} [Group H]
    {A B : Rep k H} (f : A ⟶ B) :
    groupCohomology.cochainsMap (MonoidHom.id H) f ≫
        (groupCohomology.inhomogeneousCochainsIso B).hom =
      (groupCohomology.inhomogeneousCochainsIso A).hom ≫
        linYonedaMap (Rep.barComplex k H) f := by
  ext i (x : (Fin i → H) → A)
  -- Evaluation of a component of `inhomogeneousCochainsIso.hom` (a `freeLift` morphism) on the
  -- standard generator recovers the defining function.
  have eval : ∀ (C : Rep k H) (y : (Fin i → H) → C) (j : Fin i → H),
      Rep.Hom.hom
          (ModuleCat.Hom.hom ((groupCohomology.inhomogeneousCochainsIso C).hom.f i) y)
          (Finsupp.single j (MonoidAlgebra.single 1 1)) = y j :=
    fun C y j =>
      congrFun (LinearEquiv.apply_symm_apply (Rep.freeLiftLEquiv k H (Fin i → H) C) y) j
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, linYonedaMap]
  apply Rep.free_ext
  intro j
  rw [groupCohomology.cochainsMap_id_f_hom_eq_compLeft]
  rw [eval B ((Hom.hom f).compLeft (Fin i → H) x) j, LinearMap.compLeft_apply,
    Function.comp_apply]
  change _ =
    ((groupCohomology.inhomogeneousCochainsIso A).hom.f i x ≫ f)
      (Finsupp.single j (MonoidAlgebra.single 1 1))
  rw [Rep.comp_apply, eval A x j]
  rfl

/-- **`isoExt` naturality for an arbitrary projective resolution.**
`ProjectiveResolution.isoExt` computing `Extⁿ(k, -)` from a fixed projective
resolution `P` of the trivial module is natural in the coefficient object: the
postcomposition map `linYonedaMap` on `Hom(P, -)` corresponds, across the inverse
isomorphisms, to the action of the `Ext`-bifunctor in its second variable. This is
the general form of `isoExt_inv_naturality` (stated there for `shRes H`); it is
`isoExt_inv_naturality_general` for the group `H`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext functoriality (isoExt naturality in Y) -/
theorem projRes_isoExt_inv_naturality {H : Type u} [Group H]
    (P : ProjectiveResolution (Rep.trivial k H k)) {A B : Rep k H} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaMap P.complex f) n ≫
        (P.extIsoHomologyLinearYonedaObj B n).inv =
      (P.extIsoHomologyLinearYonedaObj A n).inv ≫
        ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f :=
  isoExt_inv_naturality_general P f n

/-- **Ext functoriality over the bar resolution (square b).** The comparison
`barResolution.extIso : Extⁿ(k, -) ≅ Hⁿ(Hom(barComplex, -))` is natural in the
coefficient module: the `Ext`-bifunctor action in its second variable corresponds
to `homologyMap` of postcomposition (`linYonedaMap`) on `Hom(barComplex, -)`.
This is `Ext` functoriality in the second variable transported across
`ProjectiveResolution.isoExt` for the bar resolution.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext functoriality (isoExt naturality in Y) -/
theorem barResolution_extIso_hom_naturality {H : Type u} [Group H]
    {A B : Rep k H} (f : A ⟶ B) (n : ℕ) :
    ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f ≫
        (Rep.barResolution.extIso k H B n).hom =
      (Rep.barResolution.extIso k H A n).hom ≫
        HomologicalComplex.homologyMap (linYonedaMap (Rep.barComplex k H) f) n := by
  -- The `.inv` form for the bar resolution is the general `isoExt` naturality; transpose
  -- it to the `.hom` form asserted here.
  have hinv :
      HomologicalComplex.homologyMap (linYonedaMap (Rep.barComplex k H) f) n ≫
          (Rep.barResolution.extIso k H B n).inv =
        (Rep.barResolution.extIso k H A n).inv ≫
          ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f :=
    projRes_isoExt_inv_naturality (Rep.barResolution k H) f n
  -- Transpose: from `L ≫ iB.inv = iA.inv ≫ E` deduce `E ≫ iB.hom = iA.hom ≫ L`.
  calc ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f ≫
          (Rep.barResolution.extIso k H B n).hom
      = ((Rep.barResolution.extIso k H A n).hom ≫ (Rep.barResolution.extIso k H A n).inv) ≫
          ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f ≫
            (Rep.barResolution.extIso k H B n).hom := by
        rw [Iso.hom_inv_id, Category.id_comp]
    _ = (Rep.barResolution.extIso k H A n).hom ≫
          ((Rep.barResolution.extIso k H A n).inv ≫
            ((Abelian.linearExtFunctor k (Rep k H) n).obj
                (Opposite.op (Rep.trivial k H k))).map f) ≫
            (Rep.barResolution.extIso k H B n).hom := by
        simp only [Category.assoc]
    _ = (Rep.barResolution.extIso k H A n).hom ≫
          (HomologicalComplex.homologyMap (linYonedaMap (Rep.barComplex k H) f) n ≫
            (Rep.barResolution.extIso k H B n).inv) ≫
            (Rep.barResolution.extIso k H B n).hom := by
        rw [← hinv]
    _ = (Rep.barResolution.extIso k H A n).hom ≫
          HomologicalComplex.homologyMap (linYonedaMap (Rep.barComplex k H) f) n := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **General Ext-comparison naturality (isoExt-Ext square) over the bar resolution.**
The comparison `groupCohomologyIsoExt : Hⁿ(H, -) ≅ Extⁿ(k, -)` is natural in the
coefficient module. Stated for a plain group `H`. Assembled from the chain-level
square (a) `cochainsMap_comp_inhomogeneousCochainsIso_hom` and the Ext-functoriality
square (b) `barResolution_extIso_hom_naturality`, using
`groupCohomologyIsoExt = isoOfQuasiIsoAt … ≪≫ (barResolution.extIso …).symm`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality (isoExt-Ext square) -/
theorem groupCohomologyIsoExt_inv_naturality' {H : Type u} [Group H] {A B : Rep k H}
    (f : A ⟶ B) (n : ℕ) :
    ((Abelian.linearExtFunctor k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f ≫
        (groupCohomologyIsoExt B n).inv =
      (groupCohomologyIsoExt A n).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n := by
  set eA := Rep.barResolution.extIso k H A n with hEA
  set eB := Rep.barResolution.extIso k H B n with hEB
  set Hcm := HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id H) f) n
    with hHcm
  set HLY := HomologicalComplex.homologyMap (linYonedaMap (Rep.barComplex k H) f) n with hHLY
  set qA := isoOfQuasiIsoAt
    (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n with hqA
  set qB := isoOfQuasiIsoAt
    (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso B)).hom n with hqB
  have qhomA : qA.hom =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).hom n := rfl
  have qhomB : qB.hom =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso B).hom n := rfl
  have sqa : Hcm ≫ qB.hom = qA.hom ≫ HLY := by
    rw [qhomA, qhomB, hHcm, hHLY, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, cochainsMap_comp_inhomogeneousCochainsIso_hom]
  have hgA : (groupCohomologyIsoExt A n).inv = eA.hom ≫ qA.inv := by
    rw [groupCohomologyIsoExt_eq_trans, ← hqA, ← hEA]
    simp
  have hgB : (groupCohomologyIsoExt B n).inv = eB.hom ≫ qB.inv := by
    rw [groupCohomologyIsoExt_eq_trans, ← hqB, ← hEB]
    simp
  have step : qA.inv ≫ Hcm = HLY ≫ qB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← sqa, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- square (b), then square (a) in its `inv` form
  rw [hgA, hgB, reassoc_of% (barResolution_extIso_hom_naturality (k := k) (H := H) f n),
    Category.assoc, step]
/-- **Sub-square (groupCohomologyIsoExt naturality).** The comparison
`groupCohomologyIsoExt : Hⁿ(G, -) ≅ Extⁿ(k, -)` is natural in the coefficient
module: the `Ext`-bifunctor action in its second variable corresponds, across
the inverse isomorphisms, to the coefficient-functorial map `cochainsMap (id) f`
on `Hⁿ(G, -)`.

This is the arbitrary-group form of `groupCohomologyIsoExt_inv_naturality`
(Shapiro.lean).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality (isoExt-Ext square) -/
theorem groupCohomologyIsoExt_inv_naturality_general {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    ((Abelian.linearExtFunctor k (Rep k G) n).obj (Opposite.op (Rep.trivial k G k))).map f ≫
        (groupCohomologyIsoExt B n).inv =
      (groupCohomologyIsoExt A n).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n :=
  groupCohomologyIsoExt_inv_naturality' f n

/-- **General `groupCohomologyIso` naturality.** `groupCohomologyIso` for an
arbitrary projective resolution `P` is natural in the coefficient module `A`: the
postcomposition map `linYonedaMap` on `Hom(P, -)` corresponds, across the inverse
isomorphisms, to the coefficient-functorial map `cochainsMap (id) f` on `Hⁿ(G, -)`.
Assembled from the two constituent squares via
`groupCohomologyIso = groupCohomologyIsoExt ≪≫ isoExt`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality -/
theorem groupCohomologyIso_inv_naturality_general
    (P : ProjectiveResolution (Rep.trivial k G k)) {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaMap P.complex f) n ≫
        (groupCohomologyIso B n P).inv =
      (groupCohomologyIso A n P).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n := by
  have hii := isoExt_inv_naturality_general P f n
  have hi := groupCohomologyIsoExt_inv_naturality_general f n
  simp only [groupCohomologyIso_eq_trans, Iso.trans_inv, Category.assoc]
  rw [reassoc_of% hii]
  rw [hi]

/-- **G-side glue (identity group map), general resolution.** For any group `G`,
any projective resolution `P` of the trivial representation, coefficient
representations `A B : Rep k G` and `f : A ⟶ B`, the coefficient functoriality
`groupCohomology.map (id) f n` on inhomogeneous cochains is transported by
`groupCohomologyIso A/B n P` into the `linearYonedaObj` postcomposition
`linYonedaMap P.complex f`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem map_eq_groupCohomologyIso (P : ProjectiveResolution (Rep.trivial k G k))
    {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) f n =
      (groupCohomologyIso A n P).hom ≫
        HomologicalComplex.homologyMap (linYonedaMap P.complex f) n ≫
        (groupCohomologyIso B n P).inv := by
  have h := groupCohomologyIso_inv_naturality_general P f n
  -- `groupCohomology.map (id) f n = homologyMap (cochainsMap (id) f) n` definitionally.
  rw [← Iso.inv_comp_eq, h]

/-- The coefficient functor `A ↦ (shRes H).complex.linearYonedaObj k A` packaged as a
genuine functor `Rep k H ⥤ CochainComplex (ModuleCat k) ℕ`. Its action on morphisms is
`linYonedaMap (shRes H).complex` (postcomposition `g ↦ g ≫ f`). The functor laws are the
unit/associativity laws for composition of `H`-homs out of the resolution terms.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coefficient functor of the
-- restricted-resolution `linearYonedaObj` (the coefficient side of `shPhi`) -/
noncomputable def shResLinYonedaFunctor (H : Subgroup G) :
    Rep k H ⥤ CochainComplex (ModuleCat k) ℕ where
  obj A := (shRes H).complex.linearYonedaObj k A
  map f := linYonedaMap (shRes H).complex f
  map_id A := by ext i g; change g ≫ 𝟙 A = g; simp
  map_comp f g := by ext i h; change h ≫ (f ≫ g) = (h ≫ f) ≫ g; simp

-- Transparent wrapper: `shResLinYonedaFunctor` only packages the already-defined data
-- `A ↦ (shRes H).complex.linearYonedaObj k A` / `f ↦ linYonedaMap (shRes H).complex f` as a
-- functor; tagging it removes the defeq seams in its consumers (PORT_STANDARD.md §5).
attribute [implicit_reducible] shResLinYonedaFunctor

/-- `shResLinYonedaFunctor H` is additive (postcomposition is additive), hence preserves
zero morphisms; this is what lets us `map` short complexes through it. -/
instance shResLinYonedaFunctor_additive (H : Subgroup G) :
    (shResLinYonedaFunctor (k := k) H).Additive where
  map_add := by intro A B f g; ext i h; change h ≫ (f + g) = h ≫ f + h ≫ g; simp

/-- **Restricted-resolution `linearYonedaObj` preserves short exactness.** For a short
exact sequence `Y` of `H`-modules, applying the coefficient functor
`A ↦ (shRes H).complex.linearYonedaObj k A` degreewise yields a short exact sequence of
cochain complexes.

We reduce to degreewise short-exactness via
`HomologicalComplex.shortExact_of_degreewise_shortExact`. In each degree `i` the functor is
`A ↦ Hom((shRes H).complex.X i, A)`; since `(shRes H).complex.X i` is a projective object
(`(shRes H).projective i`), this Hom functor is left exact (preserves the mono `Y.f` and is
exact in the middle) and preserves the epi `Y.g` (projective lifting,
`Projective.factorThru`). We assemble the three ModuleCat facts directly through
`ModuleCat.shortComplex_shortExact`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — SES of resolution `linearYonedaObj`
-- complexes, the target of the chain-level Shapiro map `shPhi` -/
theorem shRes_linearYonedaObj_map_shortExact (H : Subgroup G)
    {Y : ShortComplex (Rep k H)} (hY : Y.ShortExact) :
    (Y.map (shResLinYonedaFunctor H)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  rw [← ShortComplex.map_comp]
  have := hY.mono_f
  have := hY.epi_g
  have : Projective ((shRes (k := k) H).complex.X i) := (shRes (k := k) H).projective i
  apply ModuleCat.shortComplex_shortExact
  · -- exactness in the middle: `φ ≫ Y.g = 0 ↔ φ` factors through `Y.f`
    intro φ
    constructor
    · intro hφ
      exact ⟨hY.exact.lift φ hφ, hY.exact.lift_f φ hφ⟩
    · rintro ⟨ψ, rfl⟩
      change (ψ ≫ Y.f) ≫ Y.g = 0
      rw [Category.assoc, Y.zero, Limits.comp_zero]
  · -- injectivity of postcomposition by the mono `Y.f`
    intro a b hab
    exact (cancel_mono Y.f).1 hab
  · -- surjectivity of postcomposition by the epi `Y.g`, via projective lifting
    intro φ
    exact ⟨Projective.factorThru φ Y.g, Projective.factorThru_comp φ Y.g⟩

open Finsupp in
/-- The degree-`i` component of the change-of-group chain map on the bar
resolution: the `Rep k ↥H`-morphism `free k ↥H (Fin i → ↥H) ⟶ Res (free k G (Fin i → G))`
sending the basis element `g : Fin i → ↥H` to the generator `H.subtype ∘ g` of
`free k G (Fin i → G)`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
noncomputable def barChangeOfGroupComp (H : Subgroup G) (i : ℕ) :
    Rep.free k ↥H (Fin i → ↥H) ⟶ Rep.res H.subtype (Rep.free k G (Fin i → G)) :=
  (Rep.freeLiftLEquiv k ↥H (Fin i → ↥H)
      (Rep.res H.subtype (Rep.free k G (Fin i → G)))).symm
    (fun g : Fin i → ↥H => single (⇑H.subtype ∘ g) (MonoidAlgebra.single (1 : G) (1 : k)))

open Finsupp in
/-- Value of `barChangeOfGroupComp` on a general generator `single c (single h r)`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
lemma barChangeOfGroupComp_gen (H : Subgroup G) (i : ℕ) (g : Fin i → ↥H) :
    (barChangeOfGroupComp H i).hom (single g (MonoidAlgebra.single (1 : ↥H) (1 : k))) =
      single (⇑H.subtype ∘ g) (MonoidAlgebra.single (1 : G) (1 : k)) := by
  have key : Rep.freeLiftLEquiv k ↥H (Fin i → ↥H)
      (Rep.res H.subtype (Rep.free k G (Fin i → G))) (barChangeOfGroupComp H i) g
      = single (⇑H.subtype ∘ g) (MonoidAlgebra.single (1 : G) (1 : k)) :=
    congrFun ((Rep.freeLiftLEquiv k ↥H (Fin i → ↥H)
      (Rep.res H.subtype (Rep.free k G (Fin i → G)))).apply_symm_apply _) g
  simp only [Rep.freeLiftLEquiv, LinearEquiv.trans_apply,
    Representation.freeLiftLEquiv_apply] at key
  exact key

open Finsupp in
/-- Value of `barChangeOfGroupComp` on a general generator `single c (single h r)`,
derived from the generator formula via `H`-equivariance (`hom_comm_apply`).
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
lemma barChangeOfGroupComp_apply (H : Subgroup G) (i : ℕ) (c : Fin i → ↥H)
    (h : ↥H) (r : k) :
    (barChangeOfGroupComp H i).hom (single c (MonoidAlgebra.single h r)) =
      single (⇑H.subtype ∘ c) (MonoidAlgebra.single (H.subtype h) r) := by
  have hsplit : (single c (MonoidAlgebra.single h r) :
        (Fin i → ↥H) →₀ MonoidAlgebra k ↥H)
      = r • (Rep.free k ↥H (Fin i → ↥H)).ρ h
          (single c (MonoidAlgebra.single (1 : ↥H) (1 : k))) := by
    rw [show (Rep.free k ↥H (Fin i → ↥H)).ρ = Representation.free k ↥H (Fin i → ↥H) from rfl,
      Representation.free_single_single, mul_one, Finsupp.smul_single,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsplit, map_smul, hom_comm_apply, barChangeOfGroupComp_gen,
    Rep.coe_res_obj_ρ',
    show (Rep.free k G (Fin i → G)).ρ = Representation.free k G (Fin i → G) from rfl,
    Representation.free_single_single, mul_one, Finsupp.smul_single,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

open Finsupp in
attribute [local implicit_reducible]
  CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution in
/-- **Commutativity of the change-of-group components with the bar differential.**
This is the naturality of the bar differential formula (`Rep.barComplex.d_single`)
under the monoid hom `H.subtype`: `H.subtype` is multiplicative (so commutes with
`Fin.contractNth (· * ·)` by `Fin.comp_contractNth`), commutes with the
`Fin.succ`-reindex shift, and sends `1 ↦ 1`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
lemma barChangeOfGroupComp_comm (H : Subgroup G) (j : ℕ) :
    barChangeOfGroupComp H (j + 1) ≫ (shRes H).complex.d (j + 1) j
      = (Rep.barResolution k ↥H).complex.d (j + 1) j ≫ barChangeOfGroupComp H j := by
  have hbarG : (Rep.barResolution k G).complex.d (j + 1) j = Rep.barComplex.d k G j := by
    unfold Rep.barResolution
    exact Rep.barComplex.d_def k G
  have hbarH : (Rep.barResolution k ↥H).complex.d (j + 1) j = Rep.barComplex.d k ↥H j := by
    unfold Rep.barResolution
    exact Rep.barComplex.d_def k ↥H
  have hs : (shRes H).complex.d (j + 1) j
      = (resFunctor H.subtype).map (Rep.barComplex.d k G j) := by
    rw [← hbarG]; rfl
  rw [hs, hbarH]
  apply Rep.free_ext
  intro x
  rw [Rep.hom_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply,
    barChangeOfGroupComp_gen]
  -- `((resFunctor H.subtype).map d).hom z = d.hom z` definitionally.
  change (Rep.barComplex.d k G j).hom
        (single (⇑H.subtype ∘ x) (MonoidAlgebra.single 1 1))
      = (barChangeOfGroupComp H j).hom
          ((Rep.barComplex.d k ↥H j).hom (single x (MonoidAlgebra.single 1 1)))
  rw [Rep.barComplex.d_single, Rep.barComplex.d_single, map_add, map_sum,
    barChangeOfGroupComp_apply]
  congr 1
  -- tail sum: `contractNth` commutes with `H.subtype`; `H.subtype 1 = 1`
  -- (the head term is closed definitionally by `congr`).
  apply Finset.sum_congr rfl
  intro l _
  rw [barChangeOfGroupComp_apply, map_one]
  congr 1
  exact (Fin.comp_contractNth (· * ·) (· * ·)
    (fun a b => map_mul H.subtype a b) l x).symm

open Finsupp in
/-- **Change-of-group chain map on the bar resolution.** The chain map
`(Rep.barResolution k ↥H).complex ⟶ (shRes H).complex` induced by the subgroup
inclusion `H.subtype : ↥H →* G`, degree-`i` component `barChangeOfGroupComp H i`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
noncomputable def barChangeOfGroupChainMap (H : Subgroup G) :
    (Rep.barResolution k ↥H).complex ⟶ (shRes H).complex where
  f i := barChangeOfGroupComp H i
  comm' i j hij := by
    have hji : i = j + 1 := hij.symm
    subst hji
    exact barChangeOfGroupComp_comm H j

-- Transparent wrapper: `barChangeOfGroupChainMap` packages the already-defined degreewise maps
-- `barChangeOfGroupComp H i` as a chain map; tagging it removes the defeq seam in its consumers
-- (PORT_STANDARD.md §5).
attribute [implicit_reducible] barChangeOfGroupChainMap

open Finsupp in
/-- The explicit generator formula for `barChangeOfGroupChainMap`: on the basis
element `g : Fin i → ↥H` of the bar resolution it returns the generator
`H.subtype ∘ g` of the restricted bar resolution.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem barChangeOfGroupChainMap_gen (H : Subgroup G) (i : ℕ) (g : Fin i → ↥H) :
    ((barChangeOfGroupChainMap H).f i).hom
        (Finsupp.single g (MonoidAlgebra.single (1 : ↥H) (1 : k)))
      = Finsupp.single (H.subtype ∘ g) (MonoidAlgebra.single (1 : G) (1 : k)) := by
  exact barChangeOfGroupComp_gen H i g

section Augmentation

variable {G' : Type u} [Group G']

open Finsupp in
/-- Evaluation of the isomorphism `(diagonalSuccIsoFree k G' 0).inv` on the
degree-0 bar generator: it sends `single c (single 1 1)` to the diagonal
generator `single (fun _ => 1) 1`. This unfolds the monoidal linearization blob
(`linearizeOfMulActionIso`, `linearizeMap`, `Action.diagonalSuccIsoTensorTrivial`,
`LaxMonoidal.μ`) underlying `diagonalSuccIsoFree`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem diagonalSuccIsoFree_inv_single_gen (c : Fin 0 → G') :
    (Rep.diagonalSuccIsoFree k G' 0).inv.hom
        (single c (MonoidAlgebra.single (1 : G') (1 : k)))
      = MonoidAlgebra.single (fun _ : Fin 1 => (1 : G')) (1 : k) := by
  -- The generator formula for `(diagonalSuccIsoFree _ _ m).inv`; this is the argument Mathlib
  -- runs inline (as the local `have H`) in `Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`
  -- (`Mathlib/RepresentationTheory/Homological/Resolution.lean`), specialized to `m = 0`.
  have key : (Rep.diagonalSuccIsoFree k G' 0).inv.hom
        (single c (MonoidAlgebra.single (1 : G') (1 : k)))
      = MonoidAlgebra.single ((1 : G') • Fin.partialProd c) (1 : k) := by
    simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    -- in-context `have`: at `Action` carriers, only locally re-elaborated statements key-match
    have step1 : (Rep.Hom.hom (Rep.leftRegularTensorTrivialIsoFree k G' (Fin 0 → G')).inv)
          (single c (MonoidAlgebra.single (1 : G') (1 : k)))
        = MonoidAlgebra.single (1 : G') (1 : k) ⊗ₜ[k] MonoidAlgebra.single c (1 : k) :=
      Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single c 1 1
    rw [step1]
    simp only [Action.tensorObj_V, tensor_V, tensor_ρ]
    have key₁ := Representation.linearizeMap_single (k := k)
      (Action.diagonalSuccIsoTensorTrivial G' 0).inv ((1 : G'), c) ((1 : k) * 1)
    have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
      (X := Action.leftRegular G') (Y := Action.trivial G' (Fin 0 → G')) (1 : G') c 1 1
    have hinv := Action.diagonalSuccIsoTensorTrivial_inv_hom_apply (G := G') (n := 0) (1 : G') c
    exact ((congrArg (fun z => (Representation.linearizeMap
      (Action.diagonalSuccIsoTensorTrivial G' 0).inv) z) key₂).trans key₁).trans (by simp [hinv])
  rw [key]
  congr 1
  funext i
  fin_cases i
  simp [Fin.partialProd]

open Finsupp in
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 augmentation on the bar resolution.** The augmentation
`(barResolution k G').π.f 0` sends the bar generator `single c (single 1 1)` to
`1 : k` (the counit `∑ nᵢgᵢ ↦ ∑ nᵢ`). Here
`barResolution.π = isoStandardComplex.hom ≫ εToSingle₀`, and
`εToSingle₀.f 0 = standardComplex.ε = Finsupp.linearCombination k (fun _ => 1)`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem barResolution_augmentation_single (c : Fin 0 → G') :
    ((Rep.barResolution k G').π.f 0).hom
        (single c (MonoidAlgebra.single (1 : G') (1 : k))) = (1 : k) := by
  rw [show (Rep.barResolution k G').π.f 0
      = (Rep.barComplex.isoStandardComplex k G').hom.f 0
          ≫ (Rep.standardComplex.εToSingle₀ k G').f 0 from rfl,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  simp only [Rep.barComplex.isoStandardComplex, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.symm_hom]
  erw [diagonalSuccIsoFree_inv_single_gen]
  have hεf : (Rep.standardComplex.εToSingle₀ k G').f 0 = Rep.standardComplex.ε k G' :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  -- `ε` now factors through `MonoidAlgebra.coeffLinearEquiv`, so `linearCombination_single`
  -- only fires after `coeff_single`; `simp` with `ε` unfolded does both.
  rw [hεf, Rep.standardComplex.ε]
  erw [Finsupp.linearCombination_single]
  simp

end Augmentation

open Finsupp in
/-- **The change-of-group chain map lifts the identity.** In degree 0 the
augmentations are compatible: `(barChangeOfGroupChainMap H).f 0 ≫ (shRes H).π.f 0
= (barResolution k ↥H).π.f 0`. Both sides send the bar generator to the
augmentation value `1 : k` (see `barResolution_augmentation_single`); the change
of group only reindexes the generator along `H.subtype`, which the augmentation
forgets. This is the `comm` hypothesis of `isoExt_comparison_eq_homologyMap`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem barChangeOfGroupChainMap_lifts_id (H : Subgroup G) :
    (barChangeOfGroupChainMap H).f 0 ≫ (shRes H).π.f 0
      = (Rep.barResolution k ↥H).π.f 0 := by
  apply Rep.free_ext
  intro x
  change ((shRes H).π.f 0).hom
        ((barChangeOfGroupComp H 0).hom (single x (MonoidAlgebra.single 1 1)))
      = ((Rep.barResolution k ↥H).π.f 0).hom (single x (MonoidAlgebra.single 1 1))
  rw [barChangeOfGroupComp_gen]
  simp only [shRes, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f]
  simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  -- the `resFunctor`/`singleObjXSelf` wrappers are identities up to defeq
  change ((Rep.barResolution k G).π.f 0).hom
        (single (⇑H.subtype ∘ x) (MonoidAlgebra.single 1 1))
      = ((Rep.barResolution k ↥H).π.f 0).hom (single x (MonoidAlgebra.single 1 1))
  rw [barResolution_augmentation_single, barResolution_augmentation_single]

/-- **The covariant `Ext`-level connecting map `δ^Ext`.** For a short exact
sequence `Y` of `H`-modules, this is the genuine covariant connecting map of the
`ModuleCat`-valued bifunctor `Ext k (Rep k H) n` (computed with the fixed
projective resolution `shRes H` of the trivial representation), in the second
(coefficient) variable:
```
δ^Ext :
  ((Abelian.linearExtFunctor k (Rep k H) n).obj (op (trivial k H k))).obj Y.X₃
    ⟶ ((Abelian.linearExtFunctor k (Rep k H) (n+1)).obj (op (trivial k H k))).obj Y.X₁.
```
Mathlib packages no `ModuleCat`-level connecting map for `Abelian.Ext`, so we
build it as the homology connecting map `HomologySequence.δ` of the short exact
sequence of `linearYonedaObj` cochain complexes
(`shRes_linearYonedaObj_map_shortExact`), conjugated across the resolution
comparison isomorphism `ProjectiveResolution.extIsoHomologyLinearYonedaObj`.
Resolution-independence of this map is precisely what
`foundations-11-2-3-2-3-2-2` then proves.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — covariant Ext connecting map δ^Ext -/
noncomputable def extδ (H : Subgroup G) {Y : ShortComplex (Rep k ↥H)}
    (hY : Y.ShortExact) (n : ℕ) :
    ((Abelian.linearExtFunctor k (Rep k ↥H) n).obj (Opposite.op (Rep.trivial k ↥H k))).obj Y.X₃ ⟶
      ((Abelian.linearExtFunctor k (Rep k ↥H) (n + 1)).obj
          (Opposite.op (Rep.trivial k ↥H k))).obj Y.X₁ :=
  -- `(by simp)`, not `rfl`: `rfl` would unify the degree through `ComplexShape.up`, spelling the
  -- `n + 1` of the last factor unlike the declared type, which costs a kernel `Ext` comparison.
  ((shRes H).extIsoHomologyLinearYonedaObj Y.X₃ n).hom ≫
    (shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) (by simp) ≫
      ((shRes H).extIsoHomologyLinearYonedaObj Y.X₁ (n + 1)).inv

-- The statement composes `(shRes H).extIsoHomologyLinearYonedaObj Y.X₃ n` (codomain spelled with
-- `(shRes H).complex.linearYonedaObj k Y.X₃`) with the connecting map of
-- `Y.map (shResLinYonedaFunctor H)`; the two spellings agree once `shResLinYonedaFunctor`
-- unfolds, which is now global (`attribute [implicit_reducible] shResLinYonedaFunctor` at the
-- definition), so no local reducibility change is needed here.
/-- **Homology-LES compatibility of `δ^Ext`.** Transported back across the
resolution-comparison isomorphisms, `extδ` is the homology connecting map
`HomologySequence.δ` of the short exact sequence of `linearYonedaObj` complexes.
This is the bridge that lets downstream δ-squares compute with the homology long
exact sequence machinery (`homology_exact₁/₂/₃`, `δ_comp`, `comp_δ`).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ^Ext vs homology connecting map -/
@[reassoc]
theorem isoExt_inv_extδ (H : Subgroup G) {Y : ShortComplex (Rep k ↥H)}
    (hY : Y.ShortExact) (n : ℕ) :
    ((shRes H).extIsoHomologyLinearYonedaObj Y.X₃ n).inv ≫ extδ H hY n =
      (shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) rfl ≫
        ((shRes H).extIsoHomologyLinearYonedaObj Y.X₁ (n + 1)).inv := by
  unfold extδ
  -- `h` is the statement's right-hand side, with the degree `n + 1` unified through
  -- `ComplexShape.up_Rel` exactly as the statement's `rfl` unifies it, so the kernel relates
  -- the unfolded `extδ` to the statement without extra `Ext`-object comparisons.
  exact Iso.inv_hom_id_assoc _
    ((shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1)
      (Eq.mpr (ComplexShape.up_Rel ℕ n _) rfl) ≫
        ((shRes H).extIsoHomologyLinearYonedaObj Y.X₁ (n + 1)).inv)

/-- Application formula for `linYonedaPrecomp`: on a degree-`i` element (a hom
`g : Q.complex.X i ⟶ Y` out of the resolution) it is precomposition with `φ.f i`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
lemma linYonedaPrecomp_f_hom_apply {H' : Type u} [Group H']
    {X : Rep k H'} (P Q : ProjectiveResolution X)
    (φ : P.complex ⟶ Q.complex) (Y : Rep k H') (i : ℕ)
    (g : Q.complex.X i ⟶ Y) :
    ((linYonedaPrecomp (R := k) P Q φ Y).f i).hom g = φ.f i ≫ g := rfl

open Finsupp in
/-- **Chain-level H-side identity.** The change-of-group cochain map
`cochainsMap H.subtype 𝟙` (the chain-level restriction along `H ⊆ G`) is
identified, across the inhomogeneous-cochain isomorphisms, with the composite of
the restriction-of-homs chain map `resHomChainMap H B` and the precomposition
chain map `linYonedaPrecomp` for the bar change-of-group chain map
`barChangeOfGroupChainMap H`.  Concretely, both sides send a cochain
`x : (Fin i → G) → B`, in degree `i`, to the reindexed cochain
`g ↦ x (H.subtype ∘ g)`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — H-side chain-level square -/
theorem cochainsMap_subtype_chainId (B : Rep k G) (H : Subgroup G) :
    groupCohomology.cochainsMap H.subtype (𝟙 (Rep.res H.subtype B)) ≫
        (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype B)).hom =
      (groupCohomology.inhomogeneousCochainsIso B).hom ≫ resHomChainMap H B ≫
        linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
          (barChangeOfGroupChainMap H) (Rep.res H.subtype B) := by
  ext i (x : (Fin i → G) → B)
  have eval : ∀ (C : Rep k ↥H) (y : (Fin i → ↥H) → C) (j : Fin i → ↥H),
      Rep.Hom.hom (ModuleCat.Hom.hom
          ((groupCohomology.inhomogeneousCochainsIso C).hom.f i) y)
        (Finsupp.single j (MonoidAlgebra.single 1 1)) = y j :=
    fun C y j => congrFun (LinearEquiv.apply_symm_apply
      (Rep.freeLiftLEquiv k ↥H (Fin i → ↥H) C) y) j
  have evalG : ∀ (y : (Fin i → G) → B) (j : Fin i → G),
      Rep.Hom.hom (ModuleCat.Hom.hom
          ((groupCohomology.inhomogeneousCochainsIso B).hom.f i) y)
        (Finsupp.single j (MonoidAlgebra.single 1 1)) = y j :=
    fun y j => congrFun (LinearEquiv.apply_symm_apply
      (Rep.freeLiftLEquiv k G (Fin i → G) B) y) j
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  apply Rep.free_ext
  intro g
  -- LHS: evaluate the restricted cochain at the generator, reducing to reindexing.
  rw [eval (Rep.res H.subtype B)]
  -- RHS: precomposition sends the generator to the `H.subtype`-reindexed generator, and
  -- `resHomChainMap`/`resFunctor` leave the underlying map untouched, so `evalG` closes it.
  erw [linYonedaPrecomp_f_hom_apply (k := k), Rep.comp_apply, barChangeOfGroupChainMap_gen,
    evalG]
  rfl

/-- **Resolution-independence of the degree-`0` comparison (arbitrary `P`
reduces to the bar resolution).** For a group `H`, coefficient module
`A : Rep k H`, an arbitrary projective resolution `P` of `Rep.trivial k H k`, and
a chain map `φ : (barResolution k H).complex ⟶ P.complex` lifting the identity of
`Rep.trivial k H k` (`comm`), the inverse comparison map for `P` factors through
the one for the bar resolution via the homology of the resolution-comparison
chain map `linYonedaPrecomp` (precomposition by `φ`).

Stated for all `n` (in particular the degree-`0` case requested by the parent
task). The mathematical content is `isoExt_comparison_eq_homologyMap` combined
with `groupCohomologyIso = groupCohomologyIsoExt ≪≫ isoExt`, so the shared
`groupCohomologyIsoExt` factor cancels the `bar.isoExt` round-trip.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — resolution independence of the comparison -/
theorem groupCohomologyIso_inv_eq_barResolution {H : Type u} [Group H] (A : Rep k H)
    (P : ProjectiveResolution (Rep.trivial k H k))
    (φ : (Rep.barResolution k H).complex ⟶ P.complex)
    (comm : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k H).π.f 0) (n : ℕ) :
    (groupCohomologyIso A n P).inv =
      HomologicalComplex.homologyMap
          (linYonedaPrecomp (Rep.barResolution k H) P φ A) n ≫
        (groupCohomologyIso A n (Rep.barResolution k H)).inv := by
  have h := isoExt_comparison_eq_homologyMap (R := k) (Rep.barResolution k H) P φ comm A n
  rw [← h]
  simp only [groupCohomologyIso, Iso.trans_inv]
  rw [Category.assoc, Iso.hom_inv_id_assoc]

-- `cochainsMap_subtype_chainId` composes `inhomogeneousCochainsIso B` (spelled with
-- `barComplex k G`) with `resHomChainMap H B` (spelled with `(barResolution k G).complex`);
-- the fold below crosses that seam, so `barResolution` is unfolded at implicit transparency.
attribute [local implicit_reducible] Rep.barResolution in
/-- **H-side glue (subgroup inclusion).** For `k`, `G`, `H : Subgroup G`,
`B : Rep k G`, `n : ℕ`, the restriction map
`groupCohomology.map H.subtype 𝟙 n` (= `TateCohomology.res B H n`) is
transported through the two `groupCohomologyIso`'s into `homologyMap` of the
restriction-of-homs chain map `resHomChainMap H B` on the (restricted) bar
resolution `shRes H`:
```
groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) n =
  (groupCohomologyIso B n (barResolution k G)).hom ≫
    homologyMap (resHomChainMap H B) n ≫
    (groupCohomologyIso (Rep.res H.subtype B) n (shRes H)).inv
```
This is the mathematical heart of `res_eq_sh_comp`.  The proof identifies the
`shRes`-vs-`barResolution k ↥H` comparison with the change-of-group chain map
`barChangeOfGroupChainMap H` through the general-group lemma
`groupCohomologyIso_inv_eq_barResolution` (so no `Ext`-level object is compared across the
`SubmonoidClass` and `Group` instance paths of `Monoid ↥H`, which the kernel would have to
unfold), collapses both bar-resolution comparisons (`groupCohomologyIso_barResolution_hom`),
folds all four factors into a single `homologyMap`, and closes with the chain-level identity
`cochainsMap_subtype_chainId`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — res = homologyMap of restriction-of-homs -/
theorem map_subtype_eq_glue (B : Rep k G) (H : Subgroup G) (n : ℕ) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) n =
      (groupCohomologyIso B n (barResolution k G)).hom ≫
        HomologicalComplex.homologyMap (resHomChainMap H B) n ≫
        (groupCohomologyIso (Rep.res H.subtype B) n (shRes H)).inv := by
  rw [groupCohomologyIso_inv_eq_barResolution _ (shRes H) (barChangeOfGroupChainMap H)
      (barChangeOfGroupChainMap_lifts_id H), ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
    groupCohomologyIso_barResolution_hom, groupCohomologyIso_barResolution_hom]
  -- LHS is `homologyMap (cochainsMap H.subtype 𝟙) n`; fold the rest into one `homologyMap`.
  unfold groupCohomology.map groupCohomology
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, Category.assoc]
  congr 1
  exact cochainsMap_subtype_chainId B H

attribute [local implicit_reducible] Rep.barResolution in
/-- **Degree-0 comparison glue for the bar resolution.** The transported
comparison map
`(groupCohomologyIso A 0 (barResolution k G)).inv ≫ (H0Iso A).hom`, precomposed
with the homology projection of the bar `linearYonedaObj` complex, is the
evaluation-at-the-augmentation-generator map on degree-0 bar cocycles into
`A.ρ.invariants`.

The proof inverts `groupCohomologyIso_barResolution_hom` at `n = 0` (so the
transported map is `homologyMap (inhomogeneousCochainsIso A).inv 0 ≫ (H0Iso A).hom`)
and transports it across the existing degree-0 inhomogeneous-cochain API via
`homologyπ_naturality` and `π_comp_H0Iso_hom`, exactly as `cor_zero`
(`Corestriction.lean`) does.  The resulting explicit cocycles → invariants map is
`cyclesMap (inhomogeneousCochainsIso A).inv 0 ≫ (cocyclesIso₀ A).hom`: the degree-0
component `(inhomogeneousCochainsIso A).inv.f 0` is the `freeLiftLEquiv`
identification sending a `k[G]`-hom `g : bar₀ ⟶ A` to `x ↦ g (single x 1)`, and
`cocyclesIso₀` reads off its value at the augmentation generator, landing in the
invariants `A.ρ.invariants`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 bar comparison glue -/
theorem barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso (A : Rep k G) :
    ((barResolution k G).complex.linearYonedaObj k A).homologyπ 0 ≫
        (groupCohomologyIso A 0 (barResolution k G)).inv ≫ (groupCohomology.H0Iso A).hom
      = HomologicalComplex.cyclesMap (groupCohomology.inhomogeneousCochainsIso A).inv 0 ≫
          (groupCohomology.cocyclesIso₀ A).hom := by
  have hinv : (groupCohomologyIso A 0 (barResolution k G)).inv
      = HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv 0 := by
    apply (cancel_epi (groupCohomologyIso A 0 (barResolution k G)).hom).1
    rw [Iso.hom_inv_id, groupCohomologyIso_barResolution_hom]
    unfold groupCohomology Rep.barResolution
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  rw [hinv, ← Category.assoc]
  change (HomologicalComplex.homologyπ ((barComplex k G).linearYonedaObj k A) 0 ≫
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv 0) ≫
      (groupCohomology.H0Iso A).hom
    = HomologicalComplex.cyclesMap (groupCohomology.inhomogeneousCochainsIso A).inv 0 ≫
        (groupCohomology.cocyclesIso₀ A).hom
  rw [HomologicalComplex.homologyπ_naturality, Category.assoc]
  congr 1
  exact groupCohomology.π_comp_H0Iso_hom (A := A)

/-- **Degree-0 comparison glue for an arbitrary projective resolution.** For a
group `G`, coefficients `A : Rep k G`, an arbitrary projective resolution `P` of
`Rep.trivial k G k`, and any chain map `φ : (barResolution k G).complex ⟶
P.complex` lifting the identity of the trivial representation (`comm`), the
`homologyπ`-transported comparison map
`(groupCohomologyIso A 0 P).inv ≫ (H0Iso A).hom` is the explicit
cocycles → invariants map obtained by first restricting `P`-cocycles along the
comparison chain map and then applying the bar-resolution degree-0 identification
(evaluation at the augmentation generator into `A.ρ.invariants`).

This is the general lemma anticipated by the parent task
`foundations-11-2-3-1-1-1-1-1`: it assembles the resolution-independence step
(`groupCohomologyIso_inv_eq_barResolution`, child `-2`) with the bar-resolution
degree-0 computation
(`barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso`, child `-1`) via
`homologyπ_naturality`.  The explicit cocycles → invariants formulation is the
composite `cyclesMap (linYonedaPrecomp bar P φ A) 0` (transport `P`-cocycles to
bar-cocycles along the comparison lift) followed by
`cyclesMap (inhomogeneousCochainsIso A).inv 0 ≫ (cocyclesIso₀ A).hom` (the
Mathlib eval-at-augmentation identification of bar degree-0 cocycles with
invariants).  The H-side degree-0 Shapiro glue for the restricted bar resolution
`shRes H` is the specialization `P := shRes H`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — general degree-0 comparison glue -/
theorem homologyπ_comp_groupCohomologyIso_inv_H0Iso (A : Rep k G)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (φ : (Rep.barResolution k G).complex ⟶ P.complex)
    (comm : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0) :
    (P.complex.linearYonedaObj k A).homologyπ 0 ≫
        (groupCohomologyIso A 0 P).inv ≫ (groupCohomology.H0Iso A).hom
      = HomologicalComplex.cyclesMap (linYonedaPrecomp (Rep.barResolution k G) P φ A) 0 ≫
          (HomologicalComplex.cyclesMap (groupCohomology.inhomogeneousCochainsIso A).inv 0 ≫
            (groupCohomology.cocyclesIso₀ A).hom :
            HomologicalComplex.cycles ((Rep.barResolution k G).complex.linearYonedaObj k A) 0 ⟶
              ModuleCat.of k A.ρ.invariants) := by
  rw [groupCohomologyIso_inv_eq_barResolution A P φ comm 0, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  congr 1
  exact barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso A

/-! ### δ-square infrastructure for `groupCohomologyIsoExt_inv_extδ`

The generic coefficient functor `A ↦ P.complex.linearYonedaObj k A` for an
arbitrary projective resolution `P`, together with its short-exactness and the
two natural transformations (from inhomogeneous cochains via
`inhomogeneousCochainsIso`, and from the restricted-bar resolution via
`linYonedaPrecomp`) used to feed `HomologicalComplex.HomologySequence.δ_naturality`.
-/

section ProjResLinYoneda

variable {H : Type u} [Group H]

/-- The coefficient functor `A ↦ P.complex.linearYonedaObj k A` for an arbitrary
projective resolution `P` of the trivial representation, packaged as a functor
`Rep k H ⥤ CochainComplex (ModuleCat k) ℕ`. Generalisation of
`shResLinYonedaFunctor`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
noncomputable def resLinYonedaFunctor (P : ProjectiveResolution (Rep.trivial k H k)) :
    Rep k H ⥤ CochainComplex (ModuleCat k) ℕ where
  obj A := P.complex.linearYonedaObj k A
  map f := linYonedaMap P.complex f
  map_id A := by ext i g; change g ≫ 𝟙 A = g; simp
  map_comp f g := by ext i h; change h ≫ (f ≫ g) = (h ≫ f) ≫ g; simp

-- Transparent wrapper: like `shResLinYonedaFunctor`, `resLinYonedaFunctor` only packages
-- `A ↦ P.complex.linearYonedaObj k A` / `f ↦ linYonedaMap P.complex f` as a functor; tagging it
-- removes the defeq seams in its consumers (PORT_STANDARD.md §5).
attribute [implicit_reducible] resLinYonedaFunctor

instance resLinYonedaFunctor_additive (P : ProjectiveResolution (Rep.trivial k H k)) :
    (resLinYonedaFunctor (k := k) P).Additive where
  map_add := by intro A B f g; ext i h; change h ≫ (f + g) = h ≫ f + h ≫ g; simp

/-- **`linearYonedaObj` of a projective resolution preserves short exactness.**
Generalisation of `shRes_linearYonedaObj_map_shortExact` to any projective
resolution `P`; identical proof (each `P.complex.X i` is projective).
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem resLinYonedaFunctor_map_shortExact (P : ProjectiveResolution (Rep.trivial k H k))
    {Y : ShortComplex (Rep k H)} (hY : Y.ShortExact) :
    (Y.map (resLinYonedaFunctor P)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  rw [← ShortComplex.map_comp]
  have := hY.mono_f
  have := hY.epi_g
  have : Projective (P.complex.X i) := P.projective i
  apply ModuleCat.shortComplex_shortExact
  · intro φ
    constructor
    · intro hφ
      exact ⟨hY.exact.lift φ hφ, hY.exact.lift_f φ hφ⟩
    · rintro ⟨ψ, rfl⟩
      change (ψ ≫ Y.f) ≫ Y.g = 0
      rw [Category.assoc, Y.zero, Limits.comp_zero]
  · intro a b hab
    exact (cancel_mono Y.f).1 hab
  · intro φ
    exact ⟨Projective.factorThru φ Y.g, Projective.factorThru_comp φ Y.g⟩

/-- **Natural transformation `cochainsFunctor ⟶ bar-`linearYonedaObj.** The
chain-level Shapiro comparison `inhomogeneousCochainsIso`, viewed as a natural
transformation from inhomogeneous cochains to the bar-resolution
`linearYonedaObj` complex. Naturality is
`cochainsMap_comp_inhomogeneousCochainsIso_hom`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
noncomputable def cochainsToBarLinYonedaNatTrans (H : Type u) [Group H] :
    groupCohomology.cochainsFunctor k H ⟶ resLinYonedaFunctor (Rep.barResolution k H) where
  app A := (groupCohomology.inhomogeneousCochainsIso A).hom
  naturality _ _ f := cochainsMap_comp_inhomogeneousCochainsIso_hom f

end ProjResLinYoneda

/-- **Natural transformation `shRes-`linearYonedaObj `⟶ bar-`linearYonedaObj.**
The precomposition transformation induced by the change-of-group chain map
`barChangeOfGroupChainMap H : bar ⟶ shRes`, i.e. `linYonedaPrecomp` in the
coefficient variable. Naturality is associativity of composition
(`φ.f i ≫ (g ≫ f) = (φ.f i ≫ g) ≫ f`).
-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
noncomputable def shResToBarLinYonedaNatTrans (H : Subgroup G) :
    shResLinYonedaFunctor H ⟶ resLinYonedaFunctor (Rep.barResolution k ↥H) where
  app A := linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H) (barChangeOfGroupChainMap H) A
  naturality A B f := by
    ext i g
    change (barChangeOfGroupChainMap H).f i ≫ (g ≫ f)
      = ((barChangeOfGroupChainMap H).f i ≫ g) ≫ f
    rw [Category.assoc]

/-- **H-side degree-0 Shapiro glue (restricted bar resolution).** Specialization
of the general degree-0 comparison lemma
`homologyπ_comp_groupCohomologyIso_inv_H0Iso` at the *restricted* bar resolution
`P := shRes H`, using the canonical `ProjectiveResolution.lift` of the identity
of the trivial `↥H`-representation as the comparison chain map
`(barResolution k ↥H).complex ⟶ (shRes H).complex`.  This is the
`homologyπ`-transported characterization of
`(groupCohomologyIso A 0 (shRes H)).inv ≫ (groupCohomology.H0Iso A).hom`
(the H-side degree-0 glue) that `sh_zero` (`foundations-11-2-3-1-1-1`) consumes:
it sends a degree-0 homology class of `(shRes H).complex.linearYonedaObj k A`,
represented by a 0-cocycle `g : Res(bar₀) ⟶ A`, to `g` evaluated at the
augmentation generator (the value in `A.ρ.invariants`).  The commutation
hypothesis `comm` holds because the lift intertwines the augmentations
(`ProjectiveResolution.lift_commutes_zero` with the identity coefficient map).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — H-side degree-0 glue, P := shRes H -/
theorem shRes_homologyπ_comp_groupCohomologyIso_inv_H0Iso (H : Subgroup G)
    (A : Rep k ↥H) :
    ((shRes H).complex.linearYonedaObj k A).homologyπ 0 ≫
        (groupCohomologyIso A 0 (shRes H)).inv ≫ (groupCohomology.H0Iso A).hom
      = HomologicalComplex.cyclesMap
          (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
            (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥H k))
              (Rep.barResolution k ↥H) (shRes H)) A) 0 ≫
          (HomologicalComplex.cyclesMap
              (groupCohomology.inhomogeneousCochainsIso A).inv 0 ≫
            (groupCohomology.cocyclesIso₀ A).hom :
            HomologicalComplex.cycles
                ((Rep.barResolution k ↥H).complex.linearYonedaObj k A) 0 ⟶
              ModuleCat.of k A.ρ.invariants) := by
  refine homologyπ_comp_groupCohomologyIso_inv_H0Iso A (shRes H)
    (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥H k))
      (Rep.barResolution k ↥H) (shRes H)) ?_
  have h := HomologicalComplex.congr_hom (ProjectiveResolution.lift_commutes
    (𝟙 (Rep.trivial k ↥H k)) (Rep.barResolution k ↥H) (shRes H)) 0
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, HomologicalComplex.comp_f] at h

end TateCohomology
