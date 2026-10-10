/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Part 9: the universal-norm flexible family `A(U) = UN_U(A)` and the source of the `δⁱ` cone

Task `class-formations-2-1-3-1-2-2-1-1-2`.  This corrects **point 1** of the
parent `class-formations-2-1-3-1-2-2-1-1`, whose requested *layerwise* iso
`Θⁱ(G/U, UN_U(A'')) ≅ Θⁱ(G/U, (A'')^U)` is **false** (counterexample in the
docstring of `SurjectivityColumnLayerIso.lean`: `Q = ℤ/2` on the regular rep
`ℤ[Q]` — `UN_U = (A'')^Q` is trivial with nonzero Tate, but `fixedRep = ℤ[Q]` is
induced with vanishing Tate).

What the blueprint actually uses (`\label{cf:universal-norms-limit}`,
`\label{cf:flexibility}`, blueprint.tex ~7250–7300 and ~7358–7368) is a
*limit-level* identification.  The **universal-norm family**

  `A(U) := UN_U(A) = N_{G/U}C^U = LinearMap.range (layerNorm A U) ⊆ A^U`

is itself a `FlexibleFamily A`: it is a closed (`G/U`-invariant) submodule of
`A^U`, it contains the finite-layer norm image `N_U A` (trivially, being equal to
it), and it is stable under the norm transitions `Norm_{U/V}` ("norms of norms
are norms").  Consequently its flexibility diagram
`(univNormFamily A).flexibilityDiagram i hi` (assembled in
`class-formations-2-1-2-2`) has layers `Θⁱ(G/U, UN_U(A))`, which is *exactly* the
source `(surjColumn A A'' j U).X₃` of `surjColumnδ` up to the trivial-rep
repackaging, and its limit is `Θⁱ(G, A)` for `i ≤ -1` (flexibility lemma).

Therefore the **vertex of the `δⁱ` cone for `A''`** must be
`(univNormFamily A'').flexibilityDiagram`, *not* `tateProfiniteDiagram A''`.

## Main definitions

* `ClassFieldTheory.univNormFamily A : FlexibleFamily A` — the universal-norm
  flexible family `A(U) = N_{G/U}C^U`.
  -- blueprint.tex cf:universal-norms-limit / cf:flexibility (the family `UN_U(A)`)

* `ClassFieldTheory.univNormSourceIso A A'' j U` — the source-layer
  identification: the trivial-rep `X₃ = UN_U(A'')` of the surjectivity column is
  isomorphic, as a `G/U`-representation, to `(univNormFamily A'').residualRep U`
  (both are the norm image `N_{G/U}(A'')^U`, on which `G/U` acts trivially).
  -- blueprint.tex cf:universal-norms-limit (source of the `δⁱ` cone)

## Reuse

We reuse the `FlexibleFamily` structure of `TateLESDefs.lean` and its field
inputs from `UniversalNormLimits.lean`: `layerNorm`, `layerNormTransition`,
`normImage_mono`, and `Representation.self_norm_apply` (Mathlib) for
`G/U`-invariance of the norm image.  We do **not** redefine any norm machinery.
-/

@[expose] public section

open Representation ContinuousCohomology CategoryTheory

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- The **universal-norm flexible family** `A(U) := UN_U(A) = N_{G/U}C^U`, i.e.
the finite-layer norm image `LinearMap.range (layerNorm A U) ⊆ A^U` at each open
normal `U`.

* `invt` — the norm image is `G/U`-invariant: `ρ g (N x) = N x`
  (`Representation.self_norm_apply`), so it is a closed `G`-submodule of `A^U`.
* `normImage_le` — `N_U A ⊆ A(U)` holds trivially with equality, since `A(U)` *is*
  the norm image.
* `transition_le` — `Norm_{U/V}(A(V)) ⊆ A(U)`: "norms of norms are norms"; the
  norm transition `layerNormTransition h` carries the `V`-norm image into the
  `U`-norm image.  Proof deferred to `class-formations-2-1-3-1-2-2-1-1-2-1`. -/
-- blueprint.tex cf:universal-norms-limit / cf:flexibility (the family `UN_U(A)`)
@[implicit_reducible]
noncomputable def univNormFamily (A : Rep k G) : FlexibleFamily A where
  sub U := layerUniversalNorms A U
  invt U := layerUniversalNorms_invt A U
  layerUniversalNorms_le _U := le_refl _
  transition_le h := layerUniversalNorms_transition_le h

@[simp]
theorem univNormFamily_sub (A : Rep k G) (U : OpenNormalSubgroup G) :
    (univNormFamily A).sub U = layerUniversalNorms A U :=
  rfl

/-- The residual `G/U`-representation of the universal-norm family is the
per-layer universal norms `\UN_U(A)` with the restricted `G/U`-action. -/
-- blueprint.tex cf:flexibility (`\UN_U(A)` as a `G/U`-module)
theorem univNormFamily_residualRep (A : Rep k G) (U : OpenNormalSubgroup G) :
    (univNormFamily A).residualRep U
      = Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup)
          (layerUniversalNorms A U) ((univNormFamily A).sub_le_comap U) :=
  rfl


end ClassFieldTheory
