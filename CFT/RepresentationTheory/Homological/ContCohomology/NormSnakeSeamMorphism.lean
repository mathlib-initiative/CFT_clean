/-
Copyright (c) 2026 CFT contributors. All rights reserved.
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroNat



/-!
# Columns of the `(-1,0)` Tate → norm-complex snake-input morphism

For a finite group `G` and a short exact sequence `T` of `Rep k G`, we compare the
Tate snake input at the `(-1,0)` window
`HomologySequence.snakeInput (map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)`
with the norm-complex snake input `ContinuousCohomology.normSnakeInput hT`
(`NormSnake.lean`).

This file provides the **fourth column** `f₃` of that morphism (homology at `0`
→ cokernel row), built from the degree-`0` cokernel presentation
`tateZeroCokernelIso` (`Deflation.lean`).  Its two internal naturality squares
use a general-`φ` naturality of `tateZeroCokernelIso` (`tateZeroCokernelIso_naturality`),
proved here from `cokernelπ_comp_tateZeroCokernelIso_hom` and the degree-`0`
naturality of `tateZeroπ` (`tateZeroπ_comp_tateCohomologyFunctor_map`).

Blueprint reference: `profinite-cohom:deflation` (degree-`0` cokernel bridge), the
`(-1,0)`-window analogue of `snakeInputHomL₃` in `CFT/Foundations/Tate.lean`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteNormSnakeSeam (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- The `cokernel.map` of the tying norm `N` induced by the norm naturality
square `normCoinvariantsToInvariants_naturality φ` for a coefficient morphism
`φ : A ⟶ B`: a map `cokernel N_A ⟶ cokernel N_B`. -/
noncomputable abbrev cokMapN {A B : Rep k G} (φ : A ⟶ B) :
    cokernel (normCoinvariantsToInvariants.{u, u} A) ⟶
      cokernel (normCoinvariantsToInvariants.{u, u} B) :=
  cokernel.map (normCoinvariantsToInvariants.{u, u} A)
    (normCoinvariantsToInvariants.{u, u} B)
    ((Rep.coinvariantsFunctor k G).map φ) ((Rep.invariantsFunctor k G).map φ)
    (normCoinvariantsToInvariants_naturality φ).symm

/-- **General-`φ` naturality of `tateZeroCokernelIso`.** For `φ : A ⟶ B` in
`Rep k G`, the degree-`0` Tate functor map `Ĥ⁰(G,A) ⟶ Ĥ⁰(G,B)`, transported
across the cokernel presentation `tateZeroCokernelIso`, is exactly `cokMapN φ`
(the `cokernel.map` of the norm naturality square
`normCoinvariantsToInvariants_naturality φ`,
`N_A ≫ (invariantsFunctor).map φ = (coinvariantsFunctor).map φ ≫ N_B`).

This is the coefficient-naturality analogue of `deflationTateZero_eq_cokernelMap`
(`Deflation.lean`, the change-of-group version); it reduces by cancelling the epi
`cokernel.π N_A` to `cokernelπ_comp_tateZeroCokernelIso_hom` and the degree-`0`
naturality of the canonical surjection `tateZeroπ`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (cokernel bridge, coefficient naturality)
theorem tateZeroCokernelIso_naturality {A B : Rep k G} (φ : A ⟶ B) :
    cokMapN φ ≫ (tateZeroCokernelIso B).hom
      = (tateZeroCokernelIso A).hom ≫ (_root_.tateCohomologyFunctor 0).map φ := by
  refine (cancel_epi (cokernel.π (normCoinvariantsToInvariants.{u, u} A))).1 ?_
  rw [cokMapN, ← Category.assoc, cokernel.π_desc, Category.assoc,
    cokernelπ_comp_tateZeroCokernelIso_hom, ← Category.assoc,
    cokernelπ_comp_tateZeroCokernelIso_hom,
    tateZeroπ_comp_tateCohomologyFunctor_map]
  rfl

section Column

variable {T : ShortComplex (Rep k G)} (hT : T.ShortExact)

/-- The iso `(normSnakeInput hT).L₃.X₂ ≅ cokernel N_{X₂}`, the `X₂`-analogue of
`normSnakeL₃X₁Iso`. -/
@[implicit_reducible]
noncomputable def normSnakeL₃X₂Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₃.X₂ ≅ cokernel (normCoinvariantsToInvariants.{u, u} T.X₂) :=
  PreservesCokernel.iso ShortComplex.π₂ (normVert T)

/-- The iso `(normSnakeInput hT).L₃.X₃ ≅ cokernel N_{X₃}`, the `X₃`-analogue of
`normSnakeL₃X₁Iso`. -/
@[implicit_reducible]
noncomputable def normSnakeL₃X₃Iso (hT : T.ShortExact) :
    (normSnakeInput hT).L₃.X₃ ≅ cokernel (normCoinvariantsToInvariants.{u, u} T.X₃) :=
  PreservesCokernel.iso ShortComplex.π₃ (normVert T)

/-- The `X₂`-analogue of `normSnakeL₃X₁Iso_τ_π`: the raw snake-input cokernel-row map
`v₂₃.τ₂` followed by `normSnakeL₃X₂Iso.hom` is the honest cokernel projection
`cokernel.π N_{X₂}` (`PreservesCokernel.π_iso_hom` for the projection `ShortComplex.π₂`). -/
theorem normSnakeL₃X₂Iso_τ_π :
    (normSnakeInput hT).v₂₃.τ₂ ≫ (normSnakeL₃X₂Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants.{u, u} T.X₂) :=
  PreservesCokernel.π_iso_hom ShortComplex.π₂ (normVert T)

/-- The `X₃`-analogue of `normSnakeL₃X₁Iso_τ_π`. -/
theorem normSnakeL₃X₃Iso_τ_π :
    (normSnakeInput hT).v₂₃.τ₃ ≫ (normSnakeL₃X₃Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants.{u, u} T.X₃) :=
  PreservesCokernel.π_iso_hom ShortComplex.π₃ (normVert T)

/-- Norm-side compatibility of the cokernel presentation isos with the first
differential of the cokernel row `L₃`: through `normSnakeL₃X₁Iso`/`normSnakeL₃X₂Iso`,
the differential `(normSnakeInput hT).L₃.f` becomes `cokMapN T.f`.  Proved by
cancelling the epi `v₂₃.τ₁` (the `π₁`-component of `cokernel.π (normVert T)`) and using
the commutativity `v₂₃.comm₁₂` together with `normSnakeL₃X₁Iso_τ_π`/`normSnakeL₃X₂Iso_τ_π`. -/
lemma normSnakeL₃X₁Iso_hom_cokernelMap_f :
    (normSnakeL₃X₁Iso hT).hom ≫ cokMapN T.f
      = (normSnakeInput hT).L₃.f ≫ (normSnakeL₃X₂Iso hT).hom := by
  refine (cancel_epi (normSnakeInput hT).v₂₃.τ₁).1 ?_
  rw [reassoc_of% normSnakeL₃X₁Iso_τ_π, cokMapN, cokernel.π_desc, ← Category.assoc,
    (normSnakeInput hT).v₂₃.comm₁₂, Category.assoc, normSnakeL₃X₂Iso_τ_π]
  rfl

/-- The `X₂`/`X₃` analogue of `normSnakeL₃X₁Iso_hom_cokernelMap_f` for the second
differential `(normSnakeInput hT).L₃.g` and `T.g`. -/
lemma normSnakeL₃X₂Iso_hom_cokernelMap_g :
    (normSnakeL₃X₂Iso hT).hom ≫ cokMapN T.g
      = (normSnakeInput hT).L₃.g ≫ (normSnakeL₃X₃Iso hT).hom := by
  refine (cancel_epi (normSnakeInput hT).v₂₃.τ₂).1 ?_
  rw [reassoc_of% normSnakeL₃X₂Iso_τ_π, cokMapN, cokernel.π_desc, ← Category.assoc,
    (normSnakeInput hT).v₂₃.comm₂₃, Category.assoc, normSnakeL₃X₃Iso_τ_π]
  rfl

/-- The first naturality square of `snakeInputHomNegOneL₃`, stated with the Tate row map
spelled `(tateCohomologyFunctor 0).map T.f`: `tateZeroCokernelIso_naturality` for `T.f`
glued to `normSnakeL₃X₁Iso_hom_cokernelMap_f`. -/
lemma snakeInputHomNegOneL₃_comm₁₂ :
    ((tateZeroCokernelIso T.X₁).inv ≫ (normSnakeL₃X₁Iso hT).inv) ≫ (normSnakeInput hT).L₃.f
      = (_root_.tateCohomologyFunctor 0).map T.f ≫
          (tateZeroCokernelIso T.X₂).inv ≫ (normSnakeL₃X₂Iso hT).inv := by
  rw [Category.assoc, Iso.inv_comp_eq, Iso.inv_comp_eq,
    ← reassoc_of% tateZeroCokernelIso_naturality, Iso.hom_inv_id_assoc,
    reassoc_of% normSnakeL₃X₁Iso_hom_cokernelMap_f, Iso.hom_inv_id, Category.comp_id]

/-- The second naturality square of `snakeInputHomNegOneL₃` (the `T.g` twin of
`snakeInputHomNegOneL₃_comm₁₂`). -/
lemma snakeInputHomNegOneL₃_comm₂₃ :
    ((tateZeroCokernelIso T.X₂).inv ≫ (normSnakeL₃X₂Iso hT).inv) ≫ (normSnakeInput hT).L₃.g
      = (_root_.tateCohomologyFunctor 0).map T.g ≫
          (tateZeroCokernelIso T.X₃).inv ≫ (normSnakeL₃X₃Iso hT).inv := by
  rw [Category.assoc, Iso.inv_comp_eq, Iso.inv_comp_eq,
    ← reassoc_of% tateZeroCokernelIso_naturality, Iso.hom_inv_id_assoc,
    reassoc_of% normSnakeL₃X₂Iso_hom_cokernelMap_g, Iso.hom_inv_id, Category.comp_id]

-- The two squares are fed as the named lemmas `snakeInputHomNegOneL₃_comm₁₂/₂₃`, whose Tate row
-- map is spelled `(tateCohomologyFunctor 0).map T.f/g`; that spelling agrees with the snake
-- input's `L₃.f/g` by definition of `snakeInput` (the same statement-level identification as
-- `tateNormSnakeHomF₁` in `TateNormSnakeMorphism.lean`).
/-- **Fourth column `f₃` of the `(-1,0)` Tate → norm snake-input morphism.** The
column identifying the degree-`0` homology row `Ĥ⁰(G, T.Xᵢ)` of the Tate snake
input with the cokernel row `cokernel N_{T.Xᵢ}` of `normSnakeInput hT`, via the
degree-`0` cokernel presentation `tateZeroCokernelIso` and the objectwise
cokernel presentations `normSnakeL₃X₁Iso`/`normSnakeL₃X₂Iso`/`normSnakeL₃X₃Iso`.
The two internal naturality squares are the `tateZeroCokernelIso_naturality`
squares for `T.f`/`T.g` glued to the norm-side compatibility lemmas
`normSnakeL₃X₁Iso_hom_cokernelMap_f`/`normSnakeL₃X₂Iso_hom_cokernelMap_g`. -/
-- blueprint.tex profinite-cohom:deflation (ii) ((-1,0) snake morphism, cokernel column)
noncomputable def snakeInputHomNegOneL₃ :
    (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)).L₃ ⟶
      (normSnakeInput hT).L₃ :=
  ShortComplex.homMk
    ((tateZeroCokernelIso T.X₁).inv ≫ (normSnakeL₃X₁Iso hT).inv)
    ((tateZeroCokernelIso T.X₂).inv ≫ (normSnakeL₃X₂Iso hT).inv)
    ((tateZeroCokernelIso T.X₃).inv ≫ (normSnakeL₃X₃Iso hT).inv)
    (snakeInputHomNegOneL₃_comm₁₂ hT) (snakeInputHomNegOneL₃_comm₂₃ hT)

/-- **Component identity for the fourth column.** The `τ₁` component of
`snakeInputHomNegOneL₃` is, as required by the assembly, the composite of the
degree-`0` cokernel presentation `tateZeroCokernelIso` (inverse) with the
objectwise cokernel presentation `normSnakeL₃X₁Iso` (inverse). -/
-- blueprint.tex profinite-cohom:deflation (ii) ((-1,0) snake morphism, f₃.τ₁ identity)
theorem snakeInputHomNegOneL₃_τ₁ :
    (snakeInputHomNegOneL₃ hT).τ₁
      = (tateZeroCokernelIso T.X₁).inv ≫ (normSnakeL₃X₁Iso hT).inv :=
  rfl

end Column

end ContinuousCohomology
