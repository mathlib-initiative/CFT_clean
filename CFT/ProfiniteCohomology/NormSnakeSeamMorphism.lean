/-
Copyright (c) 2024 CFT contributors. All rights reserved.
-/
import CFT.ProfiniteCohomology.NormSnake
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.TateCohomologyZeroNat


/-!
# Columns of the `(-1,0)` Tate → norm-complex snake-input morphism

For a finite group `G` and a short exact sequence `T` of `Rep k G`, we compare the
Tate snake input at the `(-1,0)` window
`HomologySequence.snakeInput (map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)`
with the norm-complex snake input `CFT.ProfiniteCohomology.normSnakeInput hT`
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

universe u

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

open CFT.Foundations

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

-- BUMP: `erw [PreservesCokernel.π_iso_hom_assoc, …]` unfolds `PreservesCokernel.iso` to its
-- `descCoconeMorphism` presentation, after which the closing `PreservesCokernel.π_iso_hom`
-- rewrite no longer unifies at `implicit` transparency (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- Norm-side compatibility of the cokernel presentation isos with the first
differential of the cokernel row `L₃`: through `normSnakeL₃X₁Iso`/`normSnakeL₃X₂Iso`,
the differential `(normSnakeInput hT).L₃.f` becomes `cokMapN T.f`.  Proved by
cancelling the epi `π₁.map (cokernel.π (normVert T))` and using `π₁Toπ₂`
naturality of the cokernel projection together with `PreservesCokernel.π_iso_hom`. -/
lemma normSnakeL₃X₁Iso_hom_cokernelMap_f :
    (normSnakeL₃X₁Iso hT).hom ≫ cokMapN T.f
      = (normSnakeInput hT).L₃.f ≫ (normSnakeL₃X₂Iso hT).hom := by
  refine (cancel_epi (ShortComplex.π₁.map (cokernel.π (normVert T)))).1 ?_
  have hnat := ShortComplex.π₁Toπ₂.naturality (cokernel.π (normVert T))
  simp only [ShortComplex.π₁Toπ₂_app] at hnat
  simp only [cokMapN, normSnakeL₃X₁Iso, normSnakeL₃X₂Iso, normSnakeInput]
  erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc, reassoc_of% hnat,
    PreservesCokernel.π_iso_hom]
  simp only [ShortComplex.map_f]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The `X₂`/`X₃` analogue of `normSnakeL₃X₁Iso_hom_cokernelMap_f` for the second
differential `(normSnakeInput hT).L₃.g` and `T.g`. -/
lemma normSnakeL₃X₂Iso_hom_cokernelMap_g :
    (normSnakeL₃X₂Iso hT).hom ≫ cokMapN T.g
      = (normSnakeInput hT).L₃.g ≫ (normSnakeL₃X₃Iso hT).hom := by
  refine (cancel_epi (ShortComplex.π₂.map (cokernel.π (normVert T)))).1 ?_
  have hnat := ShortComplex.π₂Toπ₃.naturality (cokernel.π (normVert T))
  simp only [ShortComplex.π₂Toπ₃_app] at hnat
  simp only [cokMapN, normSnakeL₃X₂Iso, normSnakeL₃X₃Iso, normSnakeInput]
  erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc, reassoc_of% hnat,
    PreservesCokernel.π_iso_hom]
  simp only [ShortComplex.map_g]
  rfl

-- BUMP: the `homMk` square goals carry the statement-level seam
-- `(snakeInput …).L₃.X₁ ≡ (tateCohomologyFunctor 0).obj T.X₁`, so `rw [Category.assoc]`
-- fails in the motive at `implicit` transparency (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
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
    (by
      have hnat := tateZeroCokernelIso_naturality (A := T.X₁) (B := T.X₂) T.f
      have hconj := normSnakeL₃X₁Iso_hom_cokernelMap_f hT
      have e1 : (normSnakeL₃X₁Iso hT).inv ≫ (normSnakeInput hT).L₃.f
          = cokMapN T.f ≫ (normSnakeL₃X₂Iso hT).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, hconj, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      have e2 : (_root_.tateCohomologyFunctor 0).map T.f ≫ (tateZeroCokernelIso T.X₂).inv
          = (tateZeroCokernelIso T.X₁).inv ≫ cokMapN T.f := by
        rw [Iso.comp_inv_eq, Category.assoc, hnat, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      have hf : (HomologicalComplex.HomologySequence.snakeInput
            (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)).L₃.f
            = (_root_.tateCohomologyFunctor 0).map T.f := rfl
      rw [hf, Category.assoc, e1, ← Category.assoc, ← Category.assoc]
      -- `rw [e2]` fails here ("Did not find an occurrence of the pattern") although the LHS of
      -- `e2` is printed verbatim in the goal: the two spellings of `(tateCohomologyFunctor 0).map
      -- T.f` differ in an implicit `Fintype`/instance argument and agree only up to default
      -- transparency, so the syntactic matcher of `rw` cannot see it (PORT_STANDARD rule 5: `erw`
      -- kept because `rw` was tried and failed).
      erw [e2]
      rfl
    )
    (by
      have hnat := tateZeroCokernelIso_naturality (A := T.X₂) (B := T.X₃) T.g
      have hconj := normSnakeL₃X₂Iso_hom_cokernelMap_g hT
      have e1 : (normSnakeL₃X₂Iso hT).inv ≫ (normSnakeInput hT).L₃.g
          = cokMapN T.g ≫ (normSnakeL₃X₃Iso hT).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, hconj, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      have e2 : (_root_.tateCohomologyFunctor 0).map T.g ≫ (tateZeroCokernelIso T.X₃).inv
          = (tateZeroCokernelIso T.X₂).inv ≫ cokMapN T.g := by
        rw [Iso.comp_inv_eq, Category.assoc, hnat, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      have hg : (HomologicalComplex.HomologySequence.snakeInput
            (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)).L₃.g
            = (_root_.tateCohomologyFunctor 0).map T.g := rfl
      rw [hg, Category.assoc, e1, ← Category.assoc, ← Category.assoc]
      -- `rw [e2]` fails for the same instance-argument reason as in the `f` square above.
      erw [e2]
      rfl
    )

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

end CFT.ProfiniteCohomology
