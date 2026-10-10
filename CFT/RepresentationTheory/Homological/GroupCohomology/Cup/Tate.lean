/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateBase

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateUniqueness

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftUpA

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftUpB

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocSlotB

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateUnitor


/-!
# The Tate cup product (`cup:tate`)

For a **finite** group `G`, this module states the existence and uniqueness of the
Tate cup product: the unique family of bilinear maps
`Ĥᵖ(G, A) × Ĥᵍ(G, B) → Ĥᵖ⁺ᵍ(G, C)`, `p, q ∈ ℤ`, defined for every pairing
`A × B → C` of `G`-modules, that is functorial, agrees with the degree-`0`
invariants pairing modulo norms in bidegree `(0, 0)`, and is compatible with the
Tate connecting maps in each slot; together with its associativity and
graded-commutativity in all integer degrees.

## Modelling choices

* A **pairing** `A × B → C` is a morphism `φ : A ⊗ B ⟶ C` in `Rep k G`, exactly
  as in `groupCohomology.Basic` (monoidal tensor: carrier `TensorProduct k A B`, action
  `A.ρ.tprod B.ρ`).
* Each member of the cup family is modelled **categorically** as a `ModuleCat k`
  morphism out of the monoidal tensor product
  `Ĥᵖ(A) ⊗ Ĥᵍ(B) ⟶ Ĥᵖ⁺ᵍ(C)` (`ModuleCat` monoidal), so that the functoriality
  and `δ`-compatibility clauses are literal composition equalities against
  `TateCohomology.tateδ` and `TateCohomology.tateCohomologyFunctor`.
* The degree-`0` clause is phrased through the norm-quotient surjection
  `TateCohomology.tateH0ToTateZero : H⁰(G, A) ⟶ Ĥ⁰(G, A)` (`Aᴳ ↠ Aᴳ/N_G A`) and
  the invariants pairing `invariantsCup` induced by `φ` on `Aᴳ × Bᴳ → Cᴳ`, as a
  commuting square — this is the faithful categorical reading of "induced by
  `Aᴳ × Bᴳ → Cᴳ` via the quotients `Ĥ⁰ = (-)ᴳ/N_G`".

## Main declarations

* `groupCohomology.TateCupFamily` — the type of a global family `F`.
* `groupCohomology.invariantsCup` — the degree-`0` invariants pairing
  `H⁰(A) ⊗ H⁰(B) ⟶ H⁰(C)` induced by a pairing (a genuine definition).
* `groupCohomology.IsTateCup` — the four defining properties (i)–(iv).
* `groupCohomology.exists_isTateCup` — existence half (assembled from `tateCupOfDiagonal`
  and its four `IsTateCup` clause lemmas in `groupCohomology.CochainDescent`; no `sorry`
  of its own, axiom-clean once `cup-12-1`'s and `cup-12-2-3/4/5`'s sorrys land).
* `groupCohomology.isTateCup_unique` — uniqueness half via dimension shifting
  (`sorry -- proof: cup-12-3`).
* `groupCohomology.exists_unique_isTateCup` — existence + uniqueness `∃! F, IsTateCup F`
  (assembled from the two halves; no `sorry`).
* `groupCohomology.tateCup` — the chosen family, defined via `Classical.choose`, with its
  spec `groupCohomology.tateCup_isTateCup`.
* `groupCohomology.IsGradedCommAt` — graded-commutativity at one bidegree (over all
  modules), the induction predicate for the dimension-shift steps.
* `groupCohomology.isGradedCommAt_right_step` — second-slot dimension-shift step
  `(p, q + 1) ↔ (p, q)` for graded-commutativity (`sorry -- proof: cup-12-4-2-2`).
* `groupCohomology.tateCup_graded_comm` — graded-commutativity, all integer degrees;
  assembled by double integer induction from the `(0,0)` base and the two
  reversible dimension-shift steps (`tateCup_graded_comm_left_step`,
  `isGradedCommAt_right_step`).
* `groupCohomology.tateCup_assoc` — associativity (`sorry -- proof: cup-12-5`).

## Reuse

`cup:tate` is a `build` node. We consume the Tate-cohomology API of
`TateCohomology` (`tateCohomology`, `tateCohomologyFunctor`, `tateδ`,
`tateH0ToTateZero`) and the dimension-shifting API of
`TateCohomology.DimensionShift`; nothing here is redefined. `tateCup` is not
axiom-clean until `cup-12` lands.
-/

@[expose] public section
