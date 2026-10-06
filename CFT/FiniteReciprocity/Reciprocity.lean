/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.NakayamaMap

/-!
# Part 6: the reciprocity homomorphism and norm residue symbol

For a finite group `G` and a class module `C : Rep ℤ G` with a chosen fundamental
class `γ = [c] ∈ Ĥ²(G, C)`, the Nakayama map `ρ_G : Gᵃᵇ ≅ Cᴳ/N_G C`
(`rhoNormQuot`, from `CFT/FiniteReciprocity/NakayamaMap.lean`) is an isomorphism.
This file formalizes:

* `\label{def:finrec-rec}` — the **reciprocity isomorphism**
  `ρ⁻¹ : Cᴳ/N_G C ≅ Gᵃᵇ`, the **reciprocity homomorphism**
  `rec = rec_G = ρ⁻¹ ∘ π : Cᴳ → Gᵃᵇ` (with `π : Cᴳ ↠ Cᴳ/N_G C` the canonical
  projection), and the **norm residue symbol** `(α, G) := rec_G(α)`;
* `\label{prop:finrec-rec-surj-ker}` — `rec_G` is **surjective** and
  `ker rec_G = N_G C` (equivalently `(α, G) = 0 ↔ α ∈ N_G C`).

## Conventions / reuse

* `Cᴳ = C^G` is realised as `groupCohomology.H0 C` (`H⁰(G, C) ≅ Cᴳ`), the codomain
  of the norm map `tateH0Norm C : H₀(G,C) → H⁰(G,C)`.
* `Cᴳ/N_G C` is `cokernel (tateH0Norm C)` (per
  `CFT.Foundations.tateCohomologyIsoNormQuotient`), and the **norm submodule**
  `N_G C` is `LinearMap.range (tateH0Norm C).hom` — the image of the norm map in
  `Cᴳ`.
* `π` is the categorical cokernel projection `cokernel.π (tateH0Norm C)`.
* `ρ⁻¹` is `(rhoNormQuot C c hC hγ).symm`.

The surjectivity and kernel computation are purely formal: `rec = ρ⁻¹ ∘ π` is the
epimorphism `π` followed by the isomorphism `ρ⁻¹`, hence epi (surjective); and its
kernel is `ker π` (because `ρ⁻¹` is mono), which is `im(tateH0Norm C) = N_G C` by
exactness of the cokernel.
-/

open CategoryTheory CategoryTheory.Limits
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Finite refactor (p15-finite-refactor-9): uniform Fintype.ofFinite

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

/-! ## The reciprocity isomorphism and homomorphism (`def:finrec-rec`) -/

/-- **The reciprocity isomorphism** `ρ⁻¹ : Cᴳ/N_G C ≅ Gᵃᵇ`, the inverse of the
Nakayama map `ρ_G = rhoNormQuot` of `thm:finrec-nakayama-map`. -/
-- blueprint.tex def:finrec-rec (reciprocity isomorphism `ρ⁻¹`)
@[implicit_reducible] noncomputable def reciprocityIso (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    cokernel (tateH0Norm C) ≅ ModuleCat.of ℤ (Additive (Abelianization G)) :=
  (rhoNormQuot C c hC hγ).symm

/-- The canonical projection `π : Cᴳ ↠ Cᴳ/N_G C`, i.e. the cokernel projection
of the norm map `tateH0Norm C : H₀(G,C) → H⁰(G,C) = Cᴳ`. -/
-- blueprint.tex def:finrec-rec (canonical projection `π`)
@[implicit_reducible]
noncomputable def recProjection : groupCohomology.H0 C ⟶ cokernel (tateH0Norm C) :=
  cokernel.π (tateH0Norm C)

/-- **The reciprocity homomorphism** `rec = rec_G = ρ⁻¹ ∘ π : Cᴳ → Gᵃᵇ`. -/
-- blueprint.tex def:finrec-rec (`rec_G = ρ⁻¹ ∘ π`)
@[implicit_reducible] noncomputable def rec (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    groupCohomology.H0 C ⟶ ModuleCat.of ℤ (Additive (Abelianization G)) :=
  recProjection C ≫ (reciprocityIso C c hC hγ).hom

/-- **The norm residue symbol** `(α, G) := rec_G(α)` for `α ∈ Cᴳ`. -/
-- blueprint.tex def:finrec-rec (norm residue symbol `(α, G)`)
@[implicit_reducible] noncomputable def normResidueSymbol (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (α : groupCohomology.H0 C) : Additive (Abelianization G) :=
  (rec C c hC hγ).hom α

/-! ## Surjectivity and kernel (`prop:finrec-rec-surj-ker`) -/

/-- The **norm submodule** `N_G C ⊆ Cᴳ`, the image of the norm map
`tateH0Norm C : H₀(G,C) → H⁰(G,C) = Cᴳ`. -/
-- blueprint.tex def:finrec-rec (`N_G C`)
@[implicit_reducible] noncomputable def normSubmodule : Submodule ℤ (groupCohomology.H0 C) :=
  LinearMap.range (tateH0Norm C).hom

/-- **`prop:finrec-rec-surj-ker` (surjectivity).** The reciprocity homomorphism
`rec_G` is an epimorphism (surjective), being the composite of the epimorphism
`π` with the isomorphism `ρ⁻¹`. -/
-- blueprint.tex prop:finrec-rec-surj-ker (surjectivity, categorical form)
instance rec_epi (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    Epi (rec C c hC hγ) := by
  unfold rec recProjection reciprocityIso
  infer_instance

/-- **`prop:finrec-rec-surj-ker` (surjectivity).** `rec_G : Cᴳ → Gᵃᵇ` is
surjective. -/
-- blueprint.tex prop:finrec-rec-surj-ker (surjectivity)
theorem rec_surjective (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    Function.Surjective (rec C c hC hγ).hom :=
  (ModuleCat.epi_iff_surjective _).1 (rec_epi C c hC hγ)

/-- **`prop:finrec-rec-surj-ker` (kernel).** `ker rec_G = N_G C`. -/
-- blueprint.tex prop:finrec-rec-surj-ker (`ker rec_G = N_G C`)
theorem rec_ker (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    LinearMap.ker (rec C c hC hγ).hom = normSubmodule C := by
  -- `rec = π ≫ ρ⁻¹`, so `(rec).hom = (ρ⁻¹).hom.hom ∘ π.hom`; since `ρ⁻¹` is
  -- injective, `ker (rec).hom = ker π.hom`.
  have hinj : Function.Injective (reciprocityIso C c hC hγ).hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hrec : (rec C c hC hγ).hom
      = (reciprocityIso C c hC hγ).hom.hom.comp (recProjection C).hom := by
    rfl
  rw [hrec, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hinj)]
  -- `ker π.hom = im(tateH0Norm C).hom = N_G C` by exactness of the cokernel.
  have hex := (ShortComplex.exact_cokernel (tateH0Norm C))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  exact hex.symm

/-- **`prop:finrec-rec-surj-ker` (kernel, norm-residue-symbol form).**
`(α, G) = 0 ↔ α ∈ N_G C`. -/
-- blueprint.tex prop:finrec-rec-surj-ker (`(α,G) = 0 ↔ α ∈ N_G C`)
theorem normResidueSymbol_eq_zero_iff (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (α : groupCohomology.H0 C) :
    normResidueSymbol C c hC hγ α = 0 ↔ α ∈ normSubmodule C := by
  rw [← rec_ker C c hC hγ]
  exact LinearMap.mem_ker.symm

end CFT.FiniteReciprocity
