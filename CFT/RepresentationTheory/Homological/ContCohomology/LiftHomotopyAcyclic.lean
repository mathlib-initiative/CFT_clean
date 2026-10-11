/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Homotopy of lifts into an acyclic (non-projective) target complex

Mathlib's `CategoryTheory.ProjectiveResolution.liftHomotopy`
(`Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean`) shows that two chain maps
`g h : P.complex ⟶ Q.complex` lifting the same `f : Y ⟶ Z` are homotopic, but requires
BOTH `P` and `Q` to be bundled `ProjectiveResolution`s. Inspection of the construction
(`liftHomotopyZeroZero`/`One`/`Succ`) shows the target `Q` is used ONLY through its
exactness data `Q.exact₀` and `Q.exact_succ n` (feeding `Exact.liftFromProjective`),
never through the projectivity of `Q.complex.X n`; projectivity is used only of the
SOURCE objects `P.complex.X n`.

This file ports those constructions with the target `ProjectiveResolution Z` replaced by
loose exactness data: an arbitrary `Qcx : ChainComplex C ℕ` with an augmentation
`Qπ : Qcx ⟶ (single₀ C).obj Z` that is exact in degree `0` (`hexact₀`) and in each
positive degree (`hexactSucc`). The objects of `Qcx` are NOT assumed projective.

The main result is `liftHomotopyAcyclic`: two chain maps `g h : P.complex ⟶ Qcx` that
both lift `f : Y ⟶ Z` (i.e. `g ≫ Qπ = P.π ≫ single₀.map f`, likewise `h`) are homotopic.

This is a general, reusable homological-algebra lemma, consumed by the change-of-group
normal-form witness argument (comparing lifts into `res_ψ P₂.complex`, which is acyclic
but not projective).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Projective CategoryTheory.ProjectiveResolution

namespace ContinuousCohomology.LiftHomotopyAcyclic

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {Y Z : C} {P : ProjectiveResolution Y}
  (Qcx : ChainComplex C ℕ) (Qπ : Qcx ⟶ (ChainComplex.single₀ C).obj Z)

/-- The augmentation composed with the first differential vanishes. Automatic from `Qπ`
being a chain map, matching `ProjectiveResolution.complex_d_comp_π_f_zero`. -/
@[reassoc]
theorem d_comp_π_f_zero : Qcx.d 1 0 ≫ Qπ.f 0 = 0 := by
  rw [← Qπ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero]

/-- Exactness data packaging the target complex as an acyclic resolution of `Z`. -/
structure ExactData : Prop where
  /-- Exactness at degree `0`: `Qcx.d 1 0` and the augmentation `Qπ.f 0`. -/
  exact₀ : (ShortComplex.mk _ _ (d_comp_π_f_zero Qcx Qπ)).Exact
  /-- Exactness at each positive degree. -/
  exactSucc : ∀ n : ℕ, (ShortComplex.mk _ _ (Qcx.d_comp_d (n + 2) (n + 1) n)).Exact

variable (H : ExactData Qcx Qπ)

/-- An auxiliary definition for `liftHomotopyZeroAcyclic`. -/
def liftHomotopyZeroZero (f : P.complex ⟶ Qcx) (comm : f ≫ Qπ = 0) :
    P.complex.X 0 ⟶ Qcx.X 1 :=
  H.exact₀.liftFromProjective (f.f 0) (congr_fun (congr_arg HomologicalComplex.Hom.f comm) 0)

@[reassoc (attr := simp)]
lemma liftHomotopyZeroZero_comp (f : P.complex ⟶ Qcx) (comm : f ≫ Qπ = 0) :
    liftHomotopyZeroZero Qcx Qπ H f comm ≫ Qcx.d 1 0 = f.f 0 :=
  H.exact₀.liftFromProjective_comp _ _

/-- An auxiliary definition for `liftHomotopyZeroAcyclic`. -/
def liftHomotopyZeroOne (f : P.complex ⟶ Qcx) (comm : f ≫ Qπ = 0) :
    P.complex.X 1 ⟶ Qcx.X 2 :=
  (H.exactSucc 0).liftFromProjective
    (f.f 1 - P.complex.d 1 0 ≫ liftHomotopyZeroZero Qcx Qπ H f comm)
    (by rw [Preadditive.sub_comp, assoc, HomologicalComplex.Hom.comm,
      liftHomotopyZeroZero_comp, sub_self])

@[reassoc (attr := simp)]
lemma liftHomotopyZeroOne_comp (f : P.complex ⟶ Qcx) (comm : f ≫ Qπ = 0) :
    liftHomotopyZeroOne Qcx Qπ H f comm ≫ Qcx.d 2 1 =
      f.f 1 - P.complex.d 1 0 ≫ liftHomotopyZeroZero Qcx Qπ H f comm :=
  (H.exactSucc 0).liftFromProjective_comp _ _

/-- An auxiliary definition for `liftHomotopyZeroAcyclic`. -/
def liftHomotopyZeroSucc (f : P.complex ⟶ Qcx) (n : ℕ)
    (g : P.complex.X n ⟶ Qcx.X (n + 1)) (g' : P.complex.X (n + 1) ⟶ Qcx.X (n + 2))
    (w : f.f (n + 1) = P.complex.d (n + 1) n ≫ g + g' ≫ Qcx.d (n + 2) (n + 1)) :
    P.complex.X (n + 2) ⟶ Qcx.X (n + 3) :=
  (H.exactSucc (n + 1)).liftFromProjective (f.f (n + 2) - P.complex.d _ _ ≫ g') (by simp [w])

@[reassoc (attr := simp)]
lemma liftHomotopyZeroSucc_comp (f : P.complex ⟶ Qcx) (n : ℕ)
    (g : P.complex.X n ⟶ Qcx.X (n + 1)) (g' : P.complex.X (n + 1) ⟶ Qcx.X (n + 2))
    (w : f.f (n + 1) = P.complex.d (n + 1) n ≫ g + g' ≫ Qcx.d (n + 2) (n + 1)) :
    liftHomotopyZeroSucc Qcx Qπ H f n g g' w ≫ Qcx.d (n + 3) (n + 2) =
      f.f (n + 2) - P.complex.d _ _ ≫ g' :=
  (H.exactSucc (n + 1)).liftFromProjective_comp _ _

/-- Any lift of the zero morphism into the acyclic target is homotopic to zero. -/
def liftHomotopyZeroAcyclic (f : P.complex ⟶ Qcx) (comm : f ≫ Qπ = 0) : Homotopy f 0 :=
  Homotopy.mkInductive _ (liftHomotopyZeroZero Qcx Qπ H f comm) (by simp)
    (liftHomotopyZeroOne Qcx Qπ H f comm) (by simp)
    fun n ⟨g, g', w⟩ => ⟨liftHomotopyZeroSucc Qcx Qπ H f n g g' w, by simp⟩

/-- Two chain maps `g h : P.complex ⟶ Qcx` from a projective resolution `P` that both
lift the same morphism `f : Y ⟶ Z` into an acyclic (not necessarily projective) target
complex `Qcx` are homotopic. Generalization of
`CategoryTheory.ProjectiveResolution.liftHomotopy`. -/
def liftHomotopyAcyclic (f : Y ⟶ Z) (g h : P.complex ⟶ Qcx)
    (g_comm : g ≫ Qπ = P.π ≫ (ChainComplex.single₀ C).map f)
    (h_comm : h ≫ Qπ = P.π ≫ (ChainComplex.single₀ C).map f) : Homotopy g h :=
  Homotopy.equivSubZero.invFun
    (liftHomotopyZeroAcyclic Qcx Qπ H _ (by
      rw [Preadditive.sub_comp, g_comm, h_comm, sub_self]))

include H in
/-- Homotopic lifts induce the same map on homology. -/
theorem homologyMap_eq_of_liftHomotopyAcyclic (f : Y ⟶ Z) (g h : P.complex ⟶ Qcx)
    (g_comm : g ≫ Qπ = P.π ≫ (ChainComplex.single₀ C).map f)
    (h_comm : h ≫ Qπ = P.π ≫ (ChainComplex.single₀ C).map f) (i : ℕ) :
    HomologicalComplex.homologyMap g i = HomologicalComplex.homologyMap h i :=
  Homotopy.homologyMap_eq (liftHomotopyAcyclic Qcx Qπ H f g h g_comm h_comm) i

end

end ContinuousCohomology.LiftHomotopyAcyclic
