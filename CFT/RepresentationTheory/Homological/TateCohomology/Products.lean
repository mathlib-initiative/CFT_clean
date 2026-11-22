/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.Algebra.Homology.HomologyFunctorLimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Tate cohomology of a finite group commutes with products

For a finite group `G` and a family `(Aᵢ)ᵢ` of `k`-linear `G`-representations, the Tate
cohomology of the product is the product of the Tate cohomologies:
`Ĥⁿ(G, ∏ᵢ Aᵢ) ≅ ∏ᵢ Ĥⁿ(G, Aᵢ)` for every `n : ℤ`.  This is the homological input of the
computation `Ĥⁿ(G, J_L) = ⊕_v Ĥⁿ(G_w, L_wˣ)` of the Tate cohomology of the idèle group of a
finite Galois extension of global fields (Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, proof of (8.1.2)), where the `S`-idèles are a product of local factors.

## Main definitions

* `TateCohomology.tateCohomologyPiIso`: `Ĥⁿ(G, ∏ᵢ Aᵢ) ≅ ∏ᵢ Ĥⁿ(G, Aᵢ)`.

## Main statements

* `groupCohomology.preservesLimitsOfShape_cochainsFunctor_eval`: for any group `G`, the module
  of inhomogeneous `m`-cochains `Gᵐ → A` commutes with products.
* `groupHomology.preservesLimitsOfShape_chainsFunctor_eval`: for a finite group `G`, the module
  of inhomogeneous `m`-chains `Gᵐ →₀ A` commutes with products.
* `TateCohomology.preservesLimitsOfShape_tateComplexFunctor`,
  `TateCohomology.preservesLimitsOfShape_tateCohomologyFunctor`: for a finite group `G`, the Tate
  complex and Tate cohomology functors preserve products.

## Implementation notes

The Tate complex of Mathlib (`tateComplex`) is the inhomogeneous cochain complex in degrees
`m ≥ 0` and the inhomogeneous chain complex in degrees `-m-1 < 0`.  Both commute with products
degreewise: cochains `Gᵐ → A` for any `G`, chains `Gᵐ →₀ A` because `Gᵐ` is finite (this is
where finiteness of `G` enters: the complete standard resolution is degreewise finitely
generated free).  Limits of complexes are computed degreewise
(`HomologicalComplex.preservesLimitsOfShape_of_eval`), and homology commutes with products of
modules because products are exact in `ModuleCat` (AB4*; see
`CFT.Algebra.Homology.HomologyFunctorLimits`).  The isomorphism is the comparison map
`PreservesProduct.iso`, so it is natural and its components are induced by the projections
(`tateCohomologyPiIso_hom_comp_π`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (8.1.2)

## Tags

Tate cohomology, product
-/

@[expose] public section

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

section

variable {ι : Type u}

/-- In `Rep k G`, the underlying map `(∏ᶜ A) → ∀ j, A j` of a product is bijective. -/
private lemma bijective_pi_π_apply (A : ι → Rep.{u} k G) :
    Function.Bijective fun (x : (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦ (Pi.π A j).hom x := by
  have : PreservesLimit (Discrete.functor A) (forget (Rep.{u} k G)) := by
    rw [show forget (Rep.{u} k G) =
        forget₂ (Rep.{u} k G) (ModuleCat.{u} k) ⋙ forget (ModuleCat.{u} k) from
      HasForget₂.forget_comp.symm]
    infer_instance
  have h : (fun (x : (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦ (Pi.π A j).hom x) =
      Concrete.productEquiv A := by
    funext x j
    exact (Concrete.productEquiv_apply_apply A x j).symm
  rw [h]
  exact (Concrete.productEquiv A).bijective

/-- In `Rep k G`, the map `(S → ∏ᶜ A) → ∀ j, S → A j` induced by the projections is
bijective. -/
private lemma bijective_comp_pi_π_apply (A : ι → Rep.{u} k G) (S : Type u) :
    Function.Bijective fun (x : S → (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦ (Pi.π A j).hom ∘ x :=
  (Equiv.piComm fun (_ : S) (j : ι) ↦ A j).bijective.comp (bijective_pi_π_apply A).comp_left

/-- For a finite type `S`, the map `(S →₀ ∏ᶜ A) → ∀ j, S →₀ A j` induced by the projections of a
product in `Rep k G` is bijective. -/
private lemma bijective_mapRange_pi_π_apply (A : ι → Rep.{u} k G) (S : Type u) [Finite S] :
    Function.Bijective fun (x : S →₀ (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦
      Finsupp.mapRange (Pi.π A j).hom (map_zero _) x := by
  have h : (fun (x : S →₀ (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦
      Finsupp.mapRange (Pi.π A j).hom (map_zero _) x) =
      ⇑(Equiv.piCongrRight fun j ↦ (Finsupp.equivFunOnFinite (α := S) (M := A j)).symm) ∘
      (fun (x : S → (∏ᶜ A : Rep.{u} k G)) (j : ι) ↦ (Pi.π A j).hom ∘ x) ∘
        ⇑Finsupp.equivFunOnFinite := by
    funext x j
    ext s
    simp
  rw [h]
  exact ((Equiv.piCongrRight _).bijective.comp (bijective_comp_pi_π_apply A S)).comp
    (Equiv.bijective _)

/-- A functor `F` to `ModuleCat k` preserves the product `∏ᶜ A` as soon as the map
`F.obj (∏ᶜ A) → ∀ j, F.obj (A j)` induced by the projections is bijective. -/
private lemma isIso_piComparison_of_bijective {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    (A : ι → C) [HasProduct A] (f : F.obj (∏ᶜ A) → ∀ j, F.obj (A j))
    (hf : ∀ x j, F.map (Pi.π A j) x = f x j) (hb : Function.Bijective f) :
    IsIso (piComparison F A) := by
  rw [ConcreteCategory.isIso_iff_bijective, ← Equiv.comp_bijective _ (Concrete.productEquiv _)]
  convert hb using 1
  funext x j
  rw [Function.comp_apply, Concrete.productEquiv_apply_apply, ← hf, ← ConcreteCategory.comp_apply,
    piComparison_comp_π]

namespace groupCohomology

/-- The module of inhomogeneous `m`-cochains `Gᵐ → A` commutes with products of
representations. -/
instance preservesLimitsOfShape_cochainsFunctor_eval (m : ℕ) :
    PreservesLimitsOfShape (Discrete ι)
      (cochainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) m) := by
  have (A : ι → Rep.{u} k G) : PreservesLimit (Discrete.functor A)
      (cochainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) m) :=
    have : IsIso (piComparison
        (cochainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) m) A) :=
      isIso_piComparison_of_bijective _ A (fun x j ↦ (Pi.π A j).hom ∘ x) (fun _ _ ↦ rfl)
        (bijective_comp_pi_π_apply A _)
    PreservesProduct.of_iso_comparison _ _
  exact preservesLimitsOfShape_of_discrete _

end groupCohomology

namespace groupHomology

/-- For a finite group `G`, the module of inhomogeneous `m`-chains `Gᵐ →₀ A` commutes with
products of representations. -/
instance preservesLimitsOfShape_chainsFunctor_eval [Finite G] (m : ℕ) :
    PreservesLimitsOfShape (Discrete ι)
      (chainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) m) := by
  have (A : ι → Rep.{u} k G) : PreservesLimit (Discrete.functor A)
      (chainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) m) :=
    have : IsIso (piComparison
        (chainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) m) A) :=
      isIso_piComparison_of_bijective _ A
        (fun x j ↦ Finsupp.mapRange (Pi.π A j).hom (map_zero _) x)
        (fun x j ↦ LinearMap.congr_fun (chainsMap_id_f_hom_eq_mapRange m (Pi.π A j)) x)
        (bijective_mapRange_pi_π_apply A _)
    PreservesProduct.of_iso_comparison _ _
  exact preservesLimitsOfShape_of_discrete _

end groupHomology

end

namespace TateCohomology

variable [Fintype G]

/-- For a finite group `G`, the Tate complex functor preserves products: the Tate complex of
`∏ᵢ Aᵢ` is the product of the Tate complexes of the `Aᵢ`. -/
instance preservesLimitsOfShape_tateComplexFunctor {ι : Type u} :
    PreservesLimitsOfShape (Discrete ι) (tateComplexFunctor k G) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun
    | .ofNat m => preservesLimitsOfShape_of_natIso (tateComplex.evalNonneg m).symm
    | .negSucc m => preservesLimitsOfShape_of_natIso (tateComplex.evalNeg m).symm

/-- For a finite group `G`, the Tate cohomology functors preserve products. -/
instance preservesLimitsOfShape_tateCohomologyFunctor {ι : Type u} (n : ℤ) :
    PreservesLimitsOfShape (Discrete ι) (tateCohomologyFunctor (R := k) (G := G) n) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete ι)
    (tateComplexFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ n))

/-- **Tate cohomology commutes with products**: for a finite group `G` and a family `(Aᵢ)` of
`G`-modules, `Ĥⁿ(G, ∏ᵢ Aᵢ) ≅ ∏ᵢ Ĥⁿ(G, Aᵢ)`, the comparison map induced by the projections
`∏ᵢ Aᵢ ⟶ Aⱼ`. (NSW (8.1.2) proof.) -/
noncomputable def tateCohomologyPiIso {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) :
    tateCohomology (∏ᶜ A) n ≅ ∏ᶜ fun i => tateCohomology (A i) n :=
  PreservesProduct.iso (tateCohomologyFunctor n) A

/-- The `j`-th component of `tateCohomologyPiIso` is the map induced on Tate cohomology by the
projection `∏ᵢ Aᵢ ⟶ Aⱼ`. -/
@[reassoc (attr := simp)]
lemma tateCohomologyPiIso_hom_comp_π {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) (j : ι) :
    (tateCohomologyPiIso A n).hom ≫ Pi.π _ j = (tateCohomologyFunctor n).map (Pi.π A j) :=
  piComparison_comp_π _ _ _

end TateCohomology
