/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn


/-!
# Part 9: the finite-layer boundary leg of the `\UN` surjectivity column

This file ports the finite-layer boundary leg of the surjectivity column from the
whole-group `normImage`-based column (`surjColumnδ`,
`CFT/ClassFormations/SurjectivityColumn.lean`) onto the blueprint-faithful
`\UN`-based column `unSurjColumn`
(`CFT/ClassFormations/UNSurjectivityColumn.lean`).

Applying the finite-group Tate connecting homomorphism `TateCohomology.δ` to
the (short-exact, under `UNNormImageSurjAt`) `\UN` surjectivity column
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` of `G/U`-modules yields the boundary

  `Θⁱ(G/U, \UN_U(A'')) ⟶ Θⁱ⁺¹(G/U, A'(U))`,

the snake map of `cf:tate-les-lc`(i) at the single layer `U`, phrased faithfully
over `\UN` rather than over the whole-group norm image.

## Main definitions

* `ClassFieldTheory.unSurjColumnδ A A'' j U h i` — the finite-layer boundary
  leg `tateδ(unSurjColumn)` at level `U`, the `\UN` analogue of `surjColumnδ`.
  -- blueprint.tex cf:tate-les-lc(i) (the δⁿ boundary of the `\UN` surjectivity SES)
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **The finite-layer boundary leg at level `U`, over `\UN`.**  Applying the
finite-group Tate connecting homomorphism `TateCohomology.δ` to the
(short-exact, under `UNNormImageSurjAt`) faithful surjectivity column
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` of `G/U`-modules yields the boundary

  `Θⁱ(G/U, \UN_U(A'')) ⟶ Θⁱ⁺¹(G/U, A'(U))`,

the snake map of `cf:tate-les-lc`(i) at the single layer `U`.  This is the
blueprint-faithful (`\UN`-based) analogue of `surjColumnδ`, and is stated over
`UNNormImageSurjAt` (not the whole-group `NormImageSurjAt`). -/
-- blueprint.tex cf:tate-les-lc(i) (the δⁿ boundary of the `\UN` surjectivity SES)
@[implicit_reducible]
noncomputable def unSurjColumnδ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (h : UNNormImageSurjAt A A'' j U) (i : ℤ) :
    tateCohomology (unSurjColumn A A'' j U).X₃ i ⟶
      tateCohomology (unSurjColumn A A'' j U).X₁ (i + 1) :=
  TateCohomology.δ (unSurjColumn_shortExact A A'' j U h) i

end ClassFieldTheory
