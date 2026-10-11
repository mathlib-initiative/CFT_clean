/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnTermContinuitySurj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualFamilyClosed

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamilyResidual


/-!
# LIMIT-LEVEL (a1): per-level SES exactness + compact topology package

Task `dual-abstract-htate-flexibility-reroute-…-4-1-1-2-2-…-1` child (a1).  This is
the **level-wise data** feeding the cofiltered fibre system of the limit-level
reformulation of the negative-range flexibility descent (the flex descent
branch itself was retired as orphaned scaffold — see DUAL-FRONTIER-STEERING.md
§7; this level-wise data survives as reusable substrate).  It packages, for a
left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules (with the
"continuous maps" data `hi`, `hj`), the per-open-normal-`U` short-exact sequence
of compact `G/U`-modules

  `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`

together with the compact/Hausdorff/topological-group/closedness certificates on
each term, in a **firewall-clean** host (it does not transitively import any of
the negative-range descent modules `TateLESThreadSourceVanish`,
`UNRelNegOneFibreCofinal`, `NegOneNormImageProductDescent`,
`NegOneUniversalNormDescentML`, `NegOneNormPreimageASubStep2`,
`NegOneNormKernelMLCore`, `NegOneFibreNonemptyBelowBarrier`).

## What this delivers

* `unSurjColumn_shortExact_levelInput` — the level-wise short exactness of the SES
  `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` (a re-export of
  `unSurjColumn_shortExact`, given `UNNormImageSurjAt A A'' j U`), with the residual
  left term `A'(U) = unResidualRep A A'' j U = ker(N_U(j))`.
* `unLevelSESTopology` — a `Prop`-bundle of the compact topology certificates
  each term of the SES carries: `\UN_U(A)`, `\UN_U(A'')` compact Hausdorff
  topological groups (from `layerUniversalNormsCoeffTopology`), all three carriers
  `Nonempty`, and the closedness of the flexibility residual family
  `A'(U) = unResidualSub A' A A'' i j U` in the `A'`-level topology.
* `unLevelSESTopology_of` — the builder producing `unLevelSESTopology` from the
  level-compact + continuity data.

These are exactly the per-level `Nonempty`/`CompactSpace`/`T2Space`/closed inputs
the König pull (child (b)) needs once (a2) has assembled the cofiltered fibre
system.

-- blueprint.tex cf:tate-les-lc(i) (the level SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`)
-- blueprint.tex cf:tate-les-lc-surj (level surjectivity + compact topology package)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep k G} {i : A' ⟶ A} {j : A ⟶ A''}

/-- **Level-wise short exactness of `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`.**
Re-export of `unSurjColumn_shortExact`: whenever the coefficient-level norm map
`N_U(j) : \UN_U(A) → \UN_U(A'')` is surjective at `U`, the faithful `\UN`
surjectivity column `unSurjColumn A A'' j U` — inclusion of the residual
`A'(U) = ker(N_U(j))` followed by `N_U(j)` — is short exact as a sequence of
`G/U`-representations. -/
-- blueprint.tex cf:tate-les-lc(i) (`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` short exact)
theorem unSurjColumn_shortExact_levelInput (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) :
    (unSurjColumn A A'' j U).ShortExact :=
  unSurjColumn_shortExact A A'' j U h

/-- **The per-level compact-topology certificate bundle** for the SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`.  These are the `Nonempty` /
`CompactSpace` / `T2Space` / `IsTopologicalAddGroup` / closedness inputs the
cofiltered König pull consumes.  The topologies referenced are the canonical ones:
`layerUniversalNormsCoeffTopology` on the universal-norm terms `\UN_U(A)`,
`\UN_U(A'')`, and the `A'`-level topology `hA'.topology U` for the flexibility
residual family `A'(U) = unResidualSub A' A A'' i j U ⊆ (A')^U`. -/
-- blueprint.tex cf:tate-les-lc-surj (per-level compact topology certificates)
structure unLevelSESTopology (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hA'' : IsLevelCompact A'') (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Prop where
  /-- `\UN_U(A)` is compact for its universal-norm coefficient topology. -/
  midCompact : @CompactSpace _ (layerUniversalNormsCoeffTopology hA U)
  /-- `\UN_U(A)` is Hausdorff. -/
  midT2 : @T2Space _ (layerUniversalNormsCoeffTopology hA U)
  /-- `\UN_U(A)` is a topological additive group. -/
  midAddGroup : @IsTopologicalAddGroup _ (layerUniversalNormsCoeffTopology hA U) _
  /-- `\UN_U(A)` is nonempty (carries the zero universal norm). -/
  midNonempty : Nonempty ↥(layerUniversalNorms A U)
  /-- `\UN_U(A'')` is compact. -/
  rightCompact : @CompactSpace _ (layerUniversalNormsCoeffTopology hA'' U)
  /-- `\UN_U(A'')` is Hausdorff. -/
  rightT2 : @T2Space _ (layerUniversalNormsCoeffTopology hA'' U)
  /-- `\UN_U(A'')` is a topological additive group. -/
  rightAddGroup : @IsTopologicalAddGroup _ (layerUniversalNormsCoeffTopology hA'' U) _
  /-- `\UN_U(A'')` is nonempty. -/
  rightNonempty : Nonempty ↥(layerUniversalNorms A'' U)
  /-- The flexibility residual family `A'(U) = unResidualSub A' A A'' i j U` is a
  closed submodule of `(A')^U` in the `A'`-level topology. -/
  residualClosed : @IsClosed _ (hA'.topology U.toOpenSubgroup)
    (SetLike.coe (unResidualSub A' A A'' i j U))
  /-- The residual family carrier `A'(U)` is nonempty. -/
  residualNonempty : Nonempty ↥(unResidualSub A' A A'' i j U)

/-- **Builder for the per-level topology certificate bundle.**  Assembles
`unLevelSESTopology` from the level-compact data on `A'`, `A`, `A''` and the
"continuous maps" continuity witnesses `hi`, `hj`.  The universal-norm-term
certificates are `layerUniversalNormsCoeffTopology_{compactSpace,t2Space,
isTopologicalAddGroup}` (`CoeffFiltrationHomologyCompact.lean`); the residual
closedness is `isClosed_unResidualSub` (`LevelCompactMap.lean`); the `Nonempty`
witnesses are the zero elements of the (sub)modules. -/
-- blueprint.tex cf:tate-les-lc-surj (level compact-topology package builder)
theorem unLevelSESTopology_of (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hA'' : IsLevelCompact A'') (hi : IsContinuousFixedMap hA' hA i)
    (hj : IsContinuousFixedMap hA hA'' j) (U : OpenNormalSubgroup G) :
    unLevelSESTopology hA' hA hA'' i j U where
  midCompact := layerUniversalNormsCoeffTopology_compactSpace hA U
  midT2 := layerUniversalNormsCoeffTopology_t2Space hA U
  midAddGroup := layerUniversalNormsCoeffTopology_isTopologicalAddGroup hA U
  midNonempty := ⟨0⟩
  rightCompact := layerUniversalNormsCoeffTopology_compactSpace hA'' U
  rightT2 := layerUniversalNormsCoeffTopology_t2Space hA'' U
  rightAddGroup := layerUniversalNormsCoeffTopology_isTopologicalAddGroup hA'' U
  rightNonempty := ⟨0⟩
  residualClosed := isClosed_unResidualSub hA' hA hA'' hi hj U
  residualNonempty := ⟨0⟩

end ClassFieldTheory
