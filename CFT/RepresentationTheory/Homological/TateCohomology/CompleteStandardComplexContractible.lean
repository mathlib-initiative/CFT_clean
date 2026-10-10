/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChainComplexConnectHomotopy

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexFree

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamExact

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolution

public import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# Foundations: contractibility of the complete standard resolution

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

This module instantiates the abstract glue-contractibility lemma
`ChainComplex.ConnectData.contractible_of_homotopyEquiv` at the norm-seam glue
`completeStandardComplexConnectData k H` (after applying
`forget₂ (Rep k H) (ModuleCat k)`), delivering the `contractible` ingredient of
`TateCohomology.CompleteResolution` for `completeStandardComplex k H`:

  `Nonempty (Homotopy (𝟙 (forget₂ (completeStandardComplex k H))) 0)`.

The two half homotopy-equivalences fed to the abstract lemma are:

* the positive half — Mathlib's
  `Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k H` (a resolution of `k`),
  whose degree-`0` leg is the augmentation `ε`
  (`forget₂ToModuleCatHomotopyEquiv_f_0_eq`);
* the negative half — `standardCochain_forget₂_homotopyEquiv (Rep.trivial k H k)`
  (a coresolution of `k`; the underlying complex of `dualStandardComplex k H`),
  whose degree-`0` inverse leg is the coaugmentation `standardAug`
  (`standardCochain_forget₂_homotopyEquiv_inv_f_zero`);

matched at the norm seam `∂₀ = ε ≫ μ` via `d_zero_negOne_eq` together with the
identification `completeCoseam = standardAug (trivial)` proved below.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TateCohomology

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

/-- **Generic transport of a null-homotopy across an isomorphism of complexes.**
If `C` is null-homotopic (`𝟙 C ~ 0`) and `C ≅ D`, then `D` is null-homotopic. -/
noncomputable def homotopyIdZeroOfIso {ι : Type*} {c : ComplexShape ι} {V : Type*}
    [Category V] [Preadditive V] {C D : HomologicalComplex V c} (e : C ≅ D)
    (h : Homotopy (𝟙 C) 0) : Homotopy (𝟙 D) 0 :=
  (Homotopy.ofEq (by simp : (𝟙 D) = (e.inv ≫ 𝟙 C) ≫ e.hom)).trans
    (((h.compLeft e.inv).compRight e.hom).trans
      (Homotopy.ofEq (by simp : (e.inv ≫ (0 : C ⟶ C)) ≫ e.hom = (0 : D ⟶ D))))

/-- Currying identity: `uncurry (unitIsoSelf A).inv = (λ_ A).hom` in any
monoidal-closed category.  (The internal-hom out of the unit, transported by the
unit isomorphism, is the left unitor.) -/
lemma uncurry_unitIsoSelf_inv {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] (A : C) :
    MonoidalClosed.uncurry (unitIsoSelf A).inv = (λ_ A).hom := by
  have h : (unitIsoSelf A).inv = curry ((λ_ A).hom) := by
    rw [MonoidalClosed.curry_eq]
    have key := unit_conjugateEquiv (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
      (leftUnitorNatIso C).hom A
    simp only [Adjunction.id_unit, Functor.id_obj, NatTrans.id_app] at key
    convert key using 2
    · exact (Category.id_comp _).symm
    -- The remaining `congr!` leaves are all definitional: `ihom.coev = adjunction.unit`
    -- and `(leftUnitorNatIso C).hom.app A = (λ_ A).hom`.
    all_goals rfl
  rw [h, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
omit [Finite H] in
/-- **The coaugmentation equals the standard-cochain augmentation.**  Both
`completeCoseam k H` and `standardAug (Rep.trivial k H k)` are the `k`-linear
transpose of the bar-resolution augmentation `ε : X₀ ⟶ k`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma completeCoseam_eq_standardAug :
    completeCoseam k H = standardAug (Rep.trivial k H k) := by
  apply MonoidalClosed.uncurry_injective
  rw [completeCoseam, MonoidalClosed.uncurry_curry, completeSeamTensor,
    completeAugmentation, standardAug]
  change Rep.standardComplex.ε k H ▷ _ ≫ (λ_ (Rep.trivial k H k)).hom
    = MonoidalClosed.uncurry ((unitIsoSelf (Rep.trivial k H k)).inv
      ≫ (MonoidalClosed.pre (Rep.standardComplex.ε k H)).app (Rep.trivial k H k))
  rw [MonoidalClosed.uncurry_pre_app, uncurry_unitIsoSelf_inv]

/-- The `forget₂`-image of the norm-seam glue as a `ChainComplex.ConnectData`
over `ModuleCat k` (the two halves being the underlying `k`-module complexes of
the positive and negative parts). -/
@[implicit_reducible]
noncomputable def forget₂ConnectData :
    ChainComplex.ConnectData
      (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj
        (Rep.standardComplex k H))
      (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj
        (dualStandardComplex k H)) where
  d₀ := (forget₂ (Rep k H) (ModuleCat k)).map (completeSeam k H)
  comp_d₀ := by
    have := congrArg (forget₂ (Rep k H) (ModuleCat k)).map
      (standardComplex_d_comp_completeSeam k H)
    simp only [Functor.map_comp, Functor.map_zero] at this
    exact this
  d₀_comp := by
    have := congrArg (forget₂ (Rep k H) (ModuleCat k)).map
      (completeSeam_comp_dual_d k H)
    simp only [Functor.map_comp, Functor.map_zero] at this
    exact this

omit [Finite H] in
/-- The seam of `forget₂ConnectData` is the `forget₂`-image of the norm seam. -/
@[simp] lemma forget₂ConnectData_d₀ :
    (forget₂ConnectData k H).d₀ = (forget₂ (Rep k H) (ModuleCat k)).map (completeSeam k H) :=
  rfl

/-- The glued complex of the `forget₂`'d halves is isomorphic to the `forget₂` of
the complete standard complex.  Componentwise the identity; the only content is
that `forget₂` commutes with the glued differentials degreewise (definitional in
the diagonal and seam cases, `map_zero` in the vanishing off-diagonal cases). -/
noncomputable def forget₂ChainComplexIso :
    (forget₂ConnectData k H).chainComplex ≅
      ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj
        (completeStandardComplex k H) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with
      | .ofNat _ => Iso.refl _
      | .negSucc _ => Iso.refl _)
    (fun i j hij => by
      obtain n | n := i <;> obtain m | m := j
      · -- ofNat n, ofNat m
        simp only [Int.ofNat_eq_natCast, ChainComplex.ConnectData.chainComplex_X,
          ChainComplex.ConnectData.X_ofNat, Functor.mapHomologicalComplex_obj_X,
          Rep.forget₂_moduleCat_obj, completeStandardComplex.X_ofNat, Iso.refl_hom,
          Functor.mapHomologicalComplex_obj_d, completeStandardComplex.d_ofNat,
          Rep.forget₂_moduleCat_map, Category.id_comp, ChainComplex.ConnectData.chainComplex_d,
          ChainComplex.ConnectData.d_ofNat, Category.comp_id]
      · obtain _ | n := n
        · obtain _ | m := m
          · -- degree 0 ↦ -1 seam
            simp only [Int.ofNat_eq_natCast, Int.cast_ofNat_Int,
              ChainComplex.ConnectData.chainComplex_X, ChainComplex.ConnectData.X_zero,
              Functor.mapHomologicalComplex_obj_X, Rep.forget₂_moduleCat_obj, Int.reduceNegSucc,
              Int.reduceNeg, completeStandardComplex.X_negOne, completeStandardComplex.X_zero,
              Iso.refl_hom, Functor.mapHomologicalComplex_obj_d,
              completeStandardComplex.d_zero_negOne, Rep.forget₂_moduleCat_map, Category.id_comp,
              ChainComplex.ConnectData.X_negOne, ChainComplex.ConnectData.chainComplex_d,
              ChainComplex.ConnectData.d_zero_negOne, forget₂ConnectData_d₀, Category.comp_id]
          · -- 0 ↦ negSucc (m+1): not a differential
            exact absurd hij (by
            simp only [ComplexShape.down_Rel, Int.negSucc_eq, Int.ofNat_eq_natCast]
            omega)
        · -- ofNat (n+1) ↦ negSucc m: not a differential
          exact absurd hij (by
            simp only [ComplexShape.down_Rel, Int.negSucc_eq, Int.ofNat_eq_natCast]
            omega)
      · -- negSucc n ↦ ofNat m: not a differential
        exact absurd hij (by
            simp only [ComplexShape.down_Rel, Int.negSucc_eq, Int.ofNat_eq_natCast]
            omega)
      · -- negSucc n, negSucc m
        simp only [ChainComplex.ConnectData.chainComplex_X, ChainComplex.ConnectData.X_negSucc,
          Functor.mapHomologicalComplex_obj_X, Rep.forget₂_moduleCat_obj,
          completeStandardComplex.X_negSucc, Iso.refl_hom, Functor.mapHomologicalComplex_obj_d,
          completeStandardComplex.d_negSucc, Rep.forget₂_moduleCat_map, Category.id_comp,
          ChainComplex.ConnectData.chainComplex_d, ChainComplex.ConnectData.d_negSucc,
          Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
omit [Finite H] in
/-- **Completeness ingredient 2 for `completeStandardComplex k H`: the underlying
`k`-module complex is null-homotopic.**  Instantiation of the abstract
glue-contractibility lemma at the norm-seam glue.

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19). -/
theorem completeStandardComplex.contractible :
    Nonempty
      (Homotopy
        (𝟙 (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj
          (completeStandardComplex k H)))
        0) := by
  have hseam : (forget₂ConnectData k H).d₀
      = (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k H).hom.f 0
        ≫ (standardCochain_forget₂_homotopyEquiv (Rep.trivial k H k)).inv.f 0 := by
    rw [forget₂ConnectData_d₀, Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv_f_0_eq,
      standardCochain_forget₂_homotopyEquiv_inv_f_zero,
      completeSeam, ← completeCoseam_eq_standardAug]
    simp only [Functor.map_comp]
    -- `completeAugmentation k H` is by definition `Rep.standardComplex.ε k H`.
    rfl
  obtain ⟨hgen⟩ := ChainComplex.ConnectData.contractible_of_homotopyEquiv
    (forget₂ConnectData k H)
    (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k H)
    (standardCochain_forget₂_homotopyEquiv (Rep.trivial k H k))
    hseam
  exact ⟨homotopyIdZeroOfIso (forget₂ChainComplexIso k H) hgen⟩

/- The `CompleteResolution` instance packaging this contractibility term together
with the other four ingredients is the canonical `completeStandardResolution` in
`TateCohomology.CompleteResolutionInstances`, which consumes
`completeStandardComplex.contractible` above.  We do not define a second instance
here to preserve a single source of truth. -/

end TateCohomology
