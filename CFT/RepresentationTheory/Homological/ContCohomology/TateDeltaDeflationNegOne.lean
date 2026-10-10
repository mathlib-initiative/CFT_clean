/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaNegOneSeam

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeDeflation


/-!
# The degree-`-1` clause of Tate-δ deflation naturality (`-1 → 0` assembly)

This module discharges the assembly step of the degree-`(-1)` Tate-δ deflation
naturality square, i.e. the clean-square identity

  `tateδ hT (-1) ≫ deflationTateZero T.X₁ P
      = deflationTateNegOne T.X₃ P ≫ tateδ hT' (-1)`

(`tateδ_comp_deflationTateZero_eq`), together with the degree-`-1` clause of the
generic `TateδDeflationSquare` (`tateδ_comp_deflation_negOne`) and the final
assembly `tateδ_comp_deflation`.

These declarations previously lived in `CFT/ProfiniteCohomology/Deflation.lean`,
but the proof of the clean square consumes the `-1 → 0` Tate-δ norm seam lemma
`tateδNegOne_seam` (`CFT/ProfiniteCohomology/TateDeltaNegOneSeam.lean`) and the
change-of-group naturality of the norm SES connecting map
`normSESδ_deflation_naturality`
(`CFT/ProfiniteCohomology/NormSnakeDeflation.lean`); both of those files import
`Deflation.lean`, so the assembly must live downstream of them to avoid an import
cycle.  Everything is imported here.

This is `profinite-cohom-5-2-1-1-1-1-3-1-2`.
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

section TateDeltaDeflationNegOne

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneCorestriction.lean`).
noncomputable local instance instFintypeOfFiniteTateDeltaDeflNegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [Finite G]
  {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

/-- The categorical skeleton of `tateδ_comp_deflationTateZero_eq`, stated over an arbitrary
category so that every object is spelled once: the two presentation squares `h3`/`h1` of the
connecting maps, the naturality `nat` of the middle maps and the kernel leg `kerm` assemble into
the clean square. -/
private lemma clean_square_of_presentations {C : Type*} [Category C]
    {A₃ A₁ B₃ B₁ K K' Q Q' : C} (δ : A₃ ⟶ A₁) (δ' : B₃ ⟶ B₁) (d : A₃ ⟶ B₃)
    (κ : A₃ ≅ K) (κ' : B₃ ≅ K') (τ : Q ≅ A₁) (τ' : Q' ≅ B₁) (ν : K ⟶ Q) (ν' : K' ⟶ Q')
    (kmap : K ⟶ K') (cmap : Q ⟶ Q') (h3 : δ ≫ τ.inv = κ.hom ≫ ν)
    (h1 : κ'.inv ≫ δ' ≫ τ'.inv = ν') (nat : ν ≫ cmap = kmap ≫ ν')
    (kerm : κ.inv ≫ d ≫ κ'.hom = kmap) :
    δ ≫ τ.inv ≫ cmap ≫ τ'.hom = d ≫ δ' := by
  rw [reassoc_of% h3, reassoc_of% nat, ← kerm, ← h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

omit [Finite G] in
/-- `Rep.quotientToInvariantsFunctor` on objects (Mathlib states no `_obj` lemma for it): the
`rfl` normalizer from the functor-image spelling `(T.map (quotientToInvariantsFunctor P)).Xᵢ` to
`Rep.quotientToInvariants T.Xᵢ P`. -/
private lemma quotientToInvariantsFunctor_obj (X : Rep k G) (V : Subgroup G) [V.Normal] :
    (Rep.quotientToInvariantsFunctor (k := k) V).obj X = X.quotientToInvariants V := rfl

/- **Clean-square form** of the degree-`-1` Tate-δ deflation naturality: the
Tate connecting map `TateCohomology.δ` at degrees `-1 → 0` commutes with the
packaged deflation maps `deflationTateZero` (source `B₁ = T.X₁`, degree `0`) and
`deflationTateNegOne` (source `B₃ = T.X₃`, degree `-1`).

Proof: rewrite the degree-`0` leg via `deflationTateZero_eq_cokernelMap`
(`deflationTateZero = (tateZeroCokernelIso).inv ≫ cokernel.map (tying square) ≫
(tateZeroCokernelIso).hom`) and identify `tateδ`, conjugated through the
kernel/cokernel presentations, with the norm-SES connecting map `normSESδ` via
the `-1 → 0` seam lemma `tateδNegOne_seam`.  The two `normSESδ` occurrences are
then bridged by the change-of-group naturality `normSESδ_deflation_naturality`,
and the degree-`(-1)` kernel leg collapses to `deflationTateNegOne` via
`deflationTateNegOne_kernelMap`. -/
-- blueprint.tex profinite-cohom:tate-les (δ-compatibility, packaged-deflation form, -1 → 0)
-- The `tateδNegOne_seam hT'` input is spelled on `(T.map (quotientToInvariantsFunctor P)).Xᵢ`,
-- the deflation legs on `Rep.quotientToInvariants T.Xᵢ P` (equal only by unfolding Mathlib's
-- `Rep.quotientToInvariantsFunctor`, which has no `_obj` lemma).  The junction lemma
-- `quotientToInvariantsFunctor_obj` normalises the inputs and the goal to the second spelling,
-- and the generic `clean_square_of_presentations` assembles the square (the earlier `rw` chain
-- needed `respectTransparency false` and 800000 heartbeats; this costs ~41000).  The statement
-- itself still mixes the two spellings (upstream seam, `dashboard/annotations.json`).
theorem tateδ_comp_deflationTateZero_eq :
    TateCohomology.δ hT (-1) ≫ deflationTateZero T.X₁ P
      = deflationTateNegOne T.X₃ P ≫ TateCohomology.δ hT' (-1) := by
  have seam1 := tateδNegOne_seam hT'
  have nat := normSESδ_deflation_naturality hT P hT'
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, quotientToInvariantsFunctor_obj]
    at seam1 nat ⊢
  rw [deflationTateZero_eq_cokernelMap T.X₁ P]
  exact clean_square_of_presentations _ _ _ _ _ _ _ _ _ _ _
    ((Iso.inv_comp_eq _).mp (tateδNegOne_seam hT)) seam1 nat
    (deflationTateNegOne_kernelMap T.X₃ P)

-- blueprint.tex profinite-cohom:tate-les (δ-compatibility of the coefficient norm, -1 → 0)
theorem coeffNormNormKer_invariantsInclToFixed_tateδ_compatible :
    TateCohomology.δ hT (-1) ≫
        ((tateCohomologyZeroIso T.X₁).hom ≫
          ModuleCat.ofHom (Submodule.mapQ (normSubmodule T.X₁)
            (normSubmodule (Rep.quotientToInvariants T.X₁ P))
            (invariantsInclToFixed T.X₁ P) (normSubmodule_le_comap T.X₁ P)) ≫
          (tateCohomologyZeroIso (Rep.quotientToInvariants T.X₁ P)).inv)
      = ((modifiedHomologyZeroIsoTateNegOne T.X₃).inv ≫
          ModuleCat.ofHom (Submodule.mapQ _ _
            (coeffNormNormKer T.X₃ P) (coeffNormNormKer_augmentation_le T.X₃ P)) ≫
          (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₃ P)).hom) ≫
          TateCohomology.δ hT' (-1) := by
  -- The degree-`(-1)` leg is `deflationTateNegOne T.X₃ P`, obtained by
  -- conjugating away the presentation isos in `deflationTateNegOne_conj`.
  have hn : ((modifiedHomologyZeroIsoTateNegOne T.X₃).inv ≫
        ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffNormNormKer T.X₃ P) (coeffNormNormKer_augmentation_le T.X₃ P)) ≫
        (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₃ P)).hom)
        = deflationTateNegOne T.X₃ P := by
    rw [← deflationTateNegOne_conj T.X₃ P]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  -- The degree-`0` leg is `deflationTateZero T.X₁ P` (its unfolding lemma
  -- `deflationTateZero_eq`), so the goal is the packaged clean square.
  rw [hn, ← deflationTateZero_eq T.X₁ P]
  exact tateδ_comp_deflationTateZero_eq hT P hT'

/-- **Degree `-1` clause** of Tate-δ deflation naturality: source deflation is
the coefficient norm `deflationTateNegOne` and target deflation is
`deflationTateZero` (identity on `B₁ᴾ`). Combine `tateδ_naturality` /
`tateδ_comp_tateCor` (`TateChangeOfGroup.lean`) with the coinflation/norm
δ-compatibilities of the modified-homology presentation. -/
-- blueprint.tex profinite-cohom:tate-les (δ vs deflation, degree -1 clause)
theorem tateδ_comp_deflation_negOne (i : ℤ) (hi : i ≤ -1) (h1 : i = -1) :
    TateδDeflationSquare hT P hT' i hi := by
  subst h1
  -- Normalise the target degree `-1 + 1` to `0` (definitionally equal) and
  -- resolve each deflation to its degree-specific form: the source (degree `0`)
  -- is `deflationTateZero`; the target (degree `-1`) is `deflationTateNegOne`.
  unfold TateδDeflationSquare
  simp only [Int.reduceNeg, Int.reduceAdd, deflation_apply_zero, deflation_apply_negOne]
  -- The resulting clean square is the packaged δ-compatibility of the
  -- coefficient norm across the `-1 → 0` connecting map.
  exact tateδ_comp_deflationTateZero_eq hT P hT'

/-- **δ commutes with `deflation`** (`\label{profinite-cohom:tate-les-mathlib}`,
deflation half): for a finite group `G`, a normal subgroup `P ≤ G`, a short exact
sequence `T` that stays short exact on `P`-fixed points, and every `i ≤ -1`, the
Tate connecting map `tateδ` commutes with the change-of-group deflation.
Assembled from the three degree clauses by case split on `i`. -/
-- blueprint.tex profinite-cohom:tate-les (δ commutes with deflation; i ≤ -1)
theorem tateδ_comp_deflation (i : ℤ) (hi : i ≤ -1) :
    TateCohomology.δ hT i ≫ deflation T.X₁ P (i + 1) (by omega)
      = deflation T.X₃ P i (by omega) ≫ TateCohomology.δ hT' i := by
  by_cases h1 : i = -1
  · exact tateδ_comp_deflation_negOne hT P hT' i hi h1
  · by_cases h2 : i = -2
    · exact tateδ_comp_deflation_negTwo hT P hT' i hi h2
    · exact tateδ_comp_deflation_neg hT P hT' i hi (by omega)

end TateDeltaDeflationNegOne

end ContinuousCohomology
