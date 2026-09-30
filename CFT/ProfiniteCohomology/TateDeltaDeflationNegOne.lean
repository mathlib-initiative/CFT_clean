/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.TateDeltaNegOneSeam
import CFT.ProfiniteCohomology.NormSnakeDeflation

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

universe u

open CategoryTheory Rep Representation CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

open CFT.Foundations

section TateDeltaDeflationNegOne

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneCorestriction.lean`).
private noncomputable local instance instFintypeOfFiniteTateDeltaDeflNegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [Finite G]
  {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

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
-- Performance (`hygiene-heartbeats-20`): the seam-ascription defeq check (the
-- `respectTransparency false` toggle below) reconciling the `(T.map _).Xⱼ` and
-- `Rep.quotientToInvariants _ P` spellings is the cost driver; the over-ceiling
-- `maxHeartbeats 1600000` override was lowered to 800000, the minimum at which the
-- module still builds green: measured, 400000 FAILS here (the `isDefEq` on the
-- seam-ascription exhausts the budget), so 800000 is a retained (400000, 800000]
-- override — the transport API does not cover this `(T.map _).Xⱼ` ↔ `Rep.quotientToInvariants _ P`
-- seam-ascription defeq, so the cost cannot be routed away.
set_option maxHeartbeats 800000 in -- the `seam1` ascription defeq (comment above)
set_option backward.isDefEq.respectTransparency false in
theorem tateδ_comp_deflationTateZero_eq :
    TateCohomology.δ hT (-1) ≫ deflationTateZero T.X₁ P
      = deflationTateNegOne T.X₃ P ≫ TateCohomology.δ hT' (-1) := by
  -- Seam identity over `G`: `tateδ hT (-1) ≫ (tateZeroCokernelIso).inv
  --   = (kernelBridgeNegOne).hom ≫ normSESδ hT`.
  have h3 : TateCohomology.δ hT (-1) ≫ (tateZeroCokernelIso T.X₁).inv
      = (kernelBridgeNegOne T.X₃).hom ≫ normSESδ hT :=
    (Iso.inv_comp_eq _).mp (tateδNegOne_seam hT)
  -- Seam identity over `G/P` (force the `Rep.quotientToInvariants` spelling matching the tying
  -- square / naturality legs; defeq to the `(T.map _).Xⱼ` spelling of the seam).
  have seam1 : (kernelBridgeNegOne (Rep.quotientToInvariants T.X₃ P)).inv
        ≫ TateCohomology.δ hT' (-1) ≫ (tateZeroCokernelIso (Rep.quotientToInvariants T.X₁ P)).inv
      = normSESδ hT' := tateδNegOne_seam hT'
  have h1 : TateCohomology.δ hT' (-1)
      = (kernelBridgeNegOne (Rep.quotientToInvariants T.X₃ P)).hom ≫ normSESδ hT'
          ≫ (tateZeroCokernelIso (Rep.quotientToInvariants T.X₁ P)).hom := by
    rw [(Iso.comp_inv_eq _).mp ((Iso.inv_comp_eq _).mp seam1), Category.assoc]
  have nat := normSESδ_deflation_naturality hT P hT'
  have kerm := deflationTateNegOne_kernelMap T.X₃ P
  rw [deflationTateZero_eq_cokernelMap T.X₁ P, reassoc_of% h3, reassoc_of% nat,
    ← kerm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← h1]

-- blueprint.tex profinite-cohom:tate-les (δ-compatibility of the coefficient norm, -1 → 0)
set_option backward.isDefEq.respectTransparency false in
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
  rw [hn]
  -- The degree-`0` leg is, definitionally, `deflationTateZero T.X₁ P`, so the
  -- goal is defeq to the packaged clean square.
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

end CFT.ProfiniteCohomology
