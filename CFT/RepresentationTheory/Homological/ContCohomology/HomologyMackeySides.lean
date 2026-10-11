/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyMatching

-- De-entanglement (task …-3-2-2-3-1): `HomologyMackeySides` uses only
-- `transportTailPrefix` / `corLayerCoeffHomologyTransport` (now housed in the
-- cycle-free `TransportTailNormalForm`), never any `CorLayerCoeffTransport`-only
-- declaration (verified: all `CorLayerCoeffTransport` references below are in
-- comments).  Importing `TransportTailNormalForm` instead of
-- `CorLayerCoeffTransport` removes the base-degree Mackey chain's dependency on
-- the transport-tail residual `sorry` (`CorLayerCoeffTransport.lean:…lhs…`),
-- so the base equality `homologyMackeyInvariantsSide_zero_eq_coinvariantsSide`
-- stays importable by cycle-free downstream consumers (no cycle, sorry-free).
public import CFT.RepresentationTheory.Homological.ContCohomology.TransportTailNormalForm


/-!
# The two homology-level Mackey sides on `Hₙ(K⧸U', C^{U'})`

This module *defines* (no proof) the two genuine homology-level Mackey morphisms
that the profinite functor-limit compatibility equates.  Fix a finite group `G`,
`A : Rep k G`, a normal subgroup `U ⊴ G` and a subgroup `K ≤ G`, and write
`C := Rep.res K.subtype A`, `U' := U.subgroupOf K`, `L := corLayerSubgroup K U`.
Both morphisms have source `Hₙ(G, A) = groupHomology A n` and target

```
Hₙ(K⧸U', C^{U'}) = groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n
```

(the target is exactly the codomain of `corLayerCoeffHomologyTransport A U K n`,
`CorLayerCoeffTransport.lean`).

* `homologyMackeyInvariantsSide` — the **restriction-of-`G⧸U`-norm** side
  (invariants side): the `G⧸U`-norm `deflationHomology A U n` on `Hₙ(G⧸U, A^U)`,
  restricted down to the layer via `homologyRes` on `Rep.quotientToInvariants A U` induced from
  `L`, the group-relabel transport
  `groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K)`
  (its `.inv`), and the coefficient inclusion `fixedInclRes` (`A^U ↪ A^{K∩U}`)
  applied through the group-homology functor.  This is the LHS of the coefficient
  transport identity `corLayerCoeff_homology_transport`.

* `homologyMackeyCoinvariantsSide` — the **`U'`-norm-of-restriction** side
  (coinvariants side): the coinvariants-side transport prefix (adjunction unit
  `indUnitCoeff`, coinflation on the induced module `Rep.ind K.subtype C`, the
  cross-quotient base change `quotientToCoinvariantsIndCorLayerIso` and the
  Shapiro iso `groupHomology.indIso` at the `L`-level) followed by the coefficient
  transport `corLayerCoeffHomologyTransport A U K n` — whose final factor is the
  coefficient norm `coeffNorm C U'` through the group-homology functor.  This is
  the RHS of `corLayerCoeff_homology_transport`.

Both sides are assembled from *existing* homology maps only; no new coefficient
morphism is introduced.  Their **base-degree (`n = 0`)** values, after the
`groupHomology.H0Iso` coinvariants↔`H₀` identification, are `normSumCorLayer` /
`restrictNormSumK` (`HomologyMackeyMatching.lean`) modulo the augmentation
submodule `augIC`; the double-coset/Mackey correction is *not* collapsed at the
`Rep` level (every such collapse is refuted — see the parent task notes and the
refutation child `…-3-2-1-2-1-2`).  The base-degree equality of these two sides
is the sibling proof task `…-1-2-1-2`; the general-`n` equality is
`corLayerCoeff_homology_transport` (and its descendants).

## Reuse

`deflationHomology` / `coinflationHomology` / `coeffNorm` (`Deflation.lean`),
`homologyRes` (`HomologyRestriction.lean`), `fixedInclRes`
(`RestrictionLimit.lean`), `tateLayerRelabelIso` (`TateRestrictionLimit.lean`),
`corLayerEquiv` (`CorestrictionLimit.lean`), `corLayerCoinvCompatIso`
(`HomologyIndIsoCoinf.lean`), `groupHomologyIsoOfCompatiblePair`
(`Foundations/HomologyGroupIso.lean`), `indUnitCoeff` /
`corLayerCoeffHomologyTransport` (`CorLayerCoeffTransport.lean`),
`corLayerCoinvCoeff` / `quotientToCoinvariantsIndCorLayerIso`
(`CoinvariantsIndCorLayer.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b) (the two homology-level Mackey sides)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- **Restriction-of-`G⧸U`-norm side** (invariants side) of the homology-level
Mackey compatibility, `Hₙ(G, A) ⟶ Hₙ(K⧸U', C^{U'})` with `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`.

The `G⧸U`-norm `deflationHomology A U n` on `Hₙ(G⧸U, A^U)`, followed by the
homology restriction `homologyRes` on `Rep.quotientToInvariants A U` induced from
`L := corLayerSubgroup K U`, the group-relabel transport
`groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K)`
(its `.inv`) and the coefficient inclusion `fixedInclRes` (`A^U ↪ A^{K∩U}`)
applied through the group-homology functor.  This is *exactly* the LHS of
`corLayerCoeff_homology_transport A U K n` (`CorLayerCoeffTransport.lean`); its
base-degree value is `normSumCorLayer` modulo `augIC`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (restriction-of-G⧸U-norm Mackey side)
noncomputable def homologyMackeyInvariantsSide (n : ℕ) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    groupHomology A n ⟶
      groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n :=
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  deflationHomology A U n
    ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) n
    ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
        (tateLayerRelabelIso A K) n).inv
    ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
        (fixedInclRes (A := A) (H := K) (U := U))

/-- **Coinvariants-side transport prefix** `Hₙ(G, A) ⟶ Hₙ(L, corLayerCoinvCoeff)`
(`L := corLayerSubgroup K U`): coinflation `coinflationHomology A U n` onto
`Hₙ(G⧸U, A_U)`, the shared coinvariants-side prefix `transportTailPrefix A U K n`
(the coinvariants image of the adjunction unit `indUnitCoeff A K` followed by the
cross-quotient base change `quotientToCoinvariantsIndCorLayerIso A U K`, landing on
the *induced* module `Rep.ind L.subtype (corLayerCoinvCoeff A U K)`), and the
Shapiro iso `groupHomology.indIso` bringing it down to the `L`-level coefficient
`corLayerCoinvCoeff A U K`.

This is the coinvariants-side chain of `corLayerCoeff_homology_transport_tail`
(`CorLayerCoeffTransport.lean`) precomposed with `coinflationHomology A U n`; via
`coinflationHomology_naturality` it equals the four raw factors
`map(id) (indUnitCoeff A K) ≫ coinflationHomology (Rep.ind K.subtype C) U n
≫ map(id) (quotientToCoinvariantsIndCorLayerIso …).hom ≫ indIso.hom`.  Reusing the
already-elaborated `transportTailPrefix` (ELABORATION.md technique 4) keeps this
definition cheap: the expensive base-change/Shapiro `isDefEq` over the large
induced / coinvariants objects is paid once inside `transportTailPrefix`, not
re-derived here. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants-side transport prefix)
-- Transparent wrapper (coinflation ≫ `transportTailPrefix` ≫ Mathlib's `indIso.hom`; the `haveI`s
-- only supply instances): `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def coinvTransportPrefix (n : ℕ) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    groupHomology A n ⟶ groupHomology (corLayerCoinvCoeff A U K) n :=
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  -- `transportTailPrefix` (CorLayerCoeffTransport.lean) is stated under
  -- `[DecidableEq G] [DecidableEq (G ⧸ U)]`; supply them classically here rather
  -- than carrying them on this definition's signature.
  haveI : DecidableEq G := Classical.decEq _
  haveI : DecidableEq (G ⧸ U) := Classical.decEq _
  coinflationHomology A U n
    ≫ transportTailPrefix A U K n
    ≫ (groupHomology.indIso (corLayerSubgroup K U)
        (corLayerCoinvCoeff A U K) n).hom

/-- **`U'`-norm-of-restriction side** (coinvariants side) of the homology-level
Mackey compatibility, `Hₙ(G, A) ⟶ Hₙ(K⧸U', C^{U'})` with `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`.

The coinvariants-side transport prefix `coinvTransportPrefix A U K n` followed by
the coefficient transport `corLayerCoeffHomologyTransport A U K n`, whose final
factor is the coefficient norm `coeffNorm C U'` (through the group-homology
functor).  This is *exactly* the RHS of `corLayerCoeff_homology_transport A U K n`
(`CorLayerCoeffTransport.lean`); its base-degree value is `restrictNormSumK`
modulo `augIC`.  The double-coset/Mackey correction is carried explicitly in the
transport prefix and is *not* collapsed to a `Rep`-level identity. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (U'-norm-of-restriction Mackey side)
-- Transparent wrapper (`coinvTransportPrefix ≫ corLayerCoeffHomologyTransport`; the `haveI` only
-- supplies an instance): `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def homologyMackeyCoinvariantsSide (n : ℕ) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    groupHomology A n ⟶
      groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n :=
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  coinvTransportPrefix A U K n ≫ corLayerCoeffHomologyTransport A U K n

end ContinuousCohomology
