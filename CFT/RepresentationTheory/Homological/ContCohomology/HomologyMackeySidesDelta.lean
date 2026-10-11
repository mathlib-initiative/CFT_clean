/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeySides

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.ShapiroHomologyDelta

-- The invariants-side single-step homology-δ tail square (and its Shapiro/restriction
-- ingredients) were relocated to the cycle-free `HomologyRestrictionDelta`
-- (single-source-of-truth; consumed here by `homologyMackeyInvariantsSide_δ_naturality`).
public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionDelta

-- The coinvariants-side (RHS) single-step homology-δ tail squares
-- (`corLayerCoeffHomologyTransport_δ_naturality`, `corLayerCoinvIndIso_δ_naturality`,
-- `transportTailPrefix_δ_naturality`, `homologyMackeyCoinvariantsSide_δ_naturality_tail`)
-- and their supporting short complexes were relocated into the cycle-free modules
-- `CorLayerCoinvShortComplex` / `CorLayerCoeffTransportDelta` (so cycle-free consumers
-- can reuse them without importing the cycle-carrier `CorLayerCoeffTransport`).  This file
-- now consumes `homologyMackeyCoinvariantsSide_δ_naturality_tail` from there; it no longer
-- imports `CorLayerCoeffTransport`.
public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoeffTransportDelta


/-!
# Single-step shiftDown δ-naturality of the two homology Mackey sides

STEP 1 of the general-`n` homology dimension-shift (task
`…-3-2-2-1-2-2-1`), the homology **dual** of
`TateCohomology.dcTerm_shiftUp_δ_naturality` (`Foundations/ChangeCompat.lean`).

For a short exact sequence `T : 0 → X₁ → X₂ → X₃ → 0` of `Rep k G`-modules, the
group-homology long-exact-sequence connecting map `groupHomology.δ` (the δ carrier
for `Hₙ`, direction `Hᵢ → Hⱼ` with `j + 1 = i`) intertwines *each* of the two
homology-level Mackey morphisms
`homologyMackeyInvariantsSide` / `homologyMackeyCoinvariantsSide`
(`HomologyMackeySides.lean`) across one homological degree:

```
δ_G(T) ≫ side(X₁) j = side(X₃) i ≫ δ_{K⧸U'}(T')      (T' := T mapped to Rep k (K⧸U'))
```

## δ carrier (route step 0)

The δ carrier is the Mathlib LES connecting map `groupHomology.δ` for the short
exact sequence `T` over `G` (source) and for the pushed sequence
`T.map (Rep.resFunctor K.subtype ⋙ Rep.quotientToInvariantsFunctor U')` over
`K ⧸ U'` (target — its objects are `fixedRep (Rep.res K.subtype Xₗ) U' = C^{U'}`,
matching the Mackey-side codomain).  The general per-map δ-naturality tool is
`groupHomology_map_δ_naturality` (`Deflation.lean`), an instance of
`HomologicalComplex.HomologySequence.δ_naturality`; the per-factor δ squares of
the norm/coinflation/coeffNorm maps are `δ_comp_deflationHomology`,
`δ_comp_coinflationHomology`, `δ_comp_coeffNorm` (all `Deflation.lean`, currently
at degree pair `(1,0)`; the general `(i,j)` versions read off from their proofs).

The `[.Normal]` hypotheses on the invariants/coinvariants sub-sequences are
genuine (fixed points is only left exact, coinvariants only right exact — cf.
`δ_comp_deflationHomology` carrying `hT'`/`hT''`); the iterated/assembly steps
supply them from the `shiftDownShortComplex`, where they hold.

FAITHFULNESS: the double-coset/Mackey correction is carried inside the two Mackey
sides; it is *not* collapsed to a `Rep`-level / norm-iso identity (all refuted —
parent chain notes, sessions 12–13).

-- blueprint.tex profinite-cohom:functor-limit (b) (single-step homology-side δ square)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

omit [Finite ↥K] in
/-- **Single-step shiftDown δ-naturality of the restriction-of-`G⧸U`-norm
(invariants) Mackey side.**  The group-homology connecting map `groupHomology.δ`
intertwines `homologyMackeyInvariantsSide` across one degree (`Hᵢ → Hⱼ`,
`j + 1 = i`), for the source SES `T` over `G` and the target SES `T` pushed to
`Rep k (K ⧸ U')`.  The homology dual of the invariants-side factors of
`TateCohomology.dcTerm_shiftUp_δ_naturality`; proved by tiling the per-factor δ
squares of `deflationHomology`, `homologyRes`, the compatible-pair relabel iso and
`map fixedInclRes` (`δ_comp_deflationHomology` & friends, `Deflation.lean`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants side, single-step δ)
theorem homologyMackeyInvariantsSide_δ_naturality
    {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
    (hInv : (T.map (Rep.quotientToInvariantsFunctor (k := k) U)).ShortExact)
    (hCoinv : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) U)).ShortExact)
    (hTt : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToInvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hT i j hij ≫ homologyMackeyInvariantsSide T.X₁ U K j
      = homologyMackeyInvariantsSide T.X₃ U K i
        ≫ groupHomology.δ hTt i j hij := by
  -- REDUCTION (lossy): peel the leading `deflationHomology` factor off the
  -- invariants side, discharging its δ-square by the (general-`(i,j)`)
  -- `δ_comp_deflationHomology`.  The residual square over the three remaining
  -- factors (`homologyRes`, the compatible-pair relabel iso `.inv`, and
  -- `map fixedInclRes`) is `homologyMackeyInvariantsSide_δ_naturality_tail`.
  rw [homologyMackeyInvariantsSide, homologyMackeyInvariantsSide]
  -- Term-mode reassociate/rewrite (mirroring `δ_comp_deflationHomology`) so the
  -- `Rep.quotientToInvariants A U` vs `(quotientToInvariantsFunctor U).obj A` defeq is discharged
  -- by unification rather than by `rw`'s motive re-typecheck at `instances`
  -- transparency.
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ homologyRes (Rep.quotientToInvariants T.X₁ U) (corLayerSubgroup K U) j
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₁ K) j).inv
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) j).map
            (fixedInclRes (A := T.X₁) (H := K) (U := U)))
    (δ_comp_deflationHomology hT U hInv hCoinv i j hij)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (deflationHomology T.X₃ U i ≫ ·)
    (homologyMackeyInvariantsSide_δ_naturality_tail U K hInv hTt i j hij)).trans ?_
  exact (Category.assoc _ _ _).symm

omit [Finite ↥U] in
/-- **Single-step shiftDown δ-naturality of the `U'`-norm-of-restriction
(coinvariants) Mackey side.**  The group-homology connecting map `groupHomology.δ`
intertwines `homologyMackeyCoinvariantsSide` across one degree (`Hᵢ → Hⱼ`,
`j + 1 = i`), for the source SES `T` over `G` and the target SES `T` pushed to
`Rep k (K ⧸ U')`.  The homology dual of the coinvariants-side factors of
`TateCohomology.dcTerm_shiftUp_δ_naturality`; proved by tiling the per-factor δ
squares of `coinflationHomology`, the transport prefix (Shapiro/base-change isos)
and the `coeffNorm`-ending coefficient transport (`δ_comp_coinflationHomology`,
`δ_comp_coeffNorm`, `Deflation.lean`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants side, single-step δ)
theorem homologyMackeyCoinvariantsSide_δ_naturality
    {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
    (hInv : (T.map (Rep.quotientToInvariantsFunctor (k := k) U)).ShortExact)
    (hCoinv : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) U)).ShortExact)
    (hCoinvK : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (hTt : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToInvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hT i j hij ≫ homologyMackeyCoinvariantsSide T.X₁ U K j
      = homologyMackeyCoinvariantsSide T.X₃ U K i
        ≫ groupHomology.δ hTt i j hij := by
  -- REDUCTION (lossy): peel the leading `coinflationHomology` factor off the
  -- coinvariants side, discharging its δ-square by the (general-`(i,j)`)
  -- `δ_comp_coinflationHomology`.  The residual square over the transport prefix
  -- and `corLayerCoeffHomologyTransport` is
  -- `homologyMackeyCoinvariantsSide_δ_naturality_tail`.  Term-mode reassociation
  -- (mirroring `δ_comp_deflationHomology`) discharges the coinvariants-object
  -- defeq by unification rather than `rw`'s motive re-typecheck.
  have _ := hInv
  rw [homologyMackeyCoinvariantsSide, homologyMackeyCoinvariantsSide,
    coinvTransportPrefix, coinvTransportPrefix]
  refine (congrArg (groupHomology.δ hT i j hij ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (δ_comp_coinflationHomology hT U hCoinv i j hij)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (coinflationHomology T.X₃ U i ≫ ·)
    (homologyMackeyCoinvariantsSide_δ_naturality_tail U K hCoinv hCoinvK hTt i j hij)).trans ?_
  refine (congrArg (coinflationHomology T.X₃ U i ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
end ContinuousCohomology
