/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CoinvariantsIndCorLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Coinvariants-side transport-tail intermediate short complexes

This module holds the **coinvariants-side** intermediate base-change short
complexes for the transport tail of the coefficient-transport homology δ-squares:

* `corLayerCoinvShortComplex T V L` — the `V'`-coinvariants-of-restriction short
  complex over `corLayerSubgroup L V` (domain of `corLayerCoeffHomologyTransport`
  = codomain of the Shapiro `groupHomology.indIso`);
* `corLayerCoinvIndShortComplex T V L` — its image under `Rep.ind` along
  `(corLayerSubgroup L V).subtype`, over `G ⧸ V` (codomain of `transportTailPrefix`
  = domain of the Shapiro `groupHomology.indIso`);

together with their short-exactness (`corLayerCoinvShortComplex_shortExact`,
`corLayerCoinvIndShortComplex_shortExact`) and the exactness helper
`indFunctor_map_shortExact`.

These were extracted out of `CorLayerCoeffTransport.lean` (the cycle carrier of
the coefficient-transport tail assembly) into this **cycle-free** module so the
coinvariants-side homology-δ tail squares (`CorLayerCoeffTransportDelta.lean`) can
consume them without transitively importing `CorLayerCoeffTransport`.  Their own
dependencies are purely `Rep`-level `ShortComplex` constructions over
`quotientToCoinvariantsFunctor` / `Rep.indFunctor` (`CoinvariantsIndCorLayer.lean`
for `corLayerEquiv` / `corLayerCoinvCoeff`) and `resFunctor_map_shortExact`
(`Foundations/DimensionShift.lean`); none imports `CorLayerCoeffTransport`.

-- blueprint.tex profinite-cohom:functor-limit (b)
-- (coinvariants transport-tail intermediate short complexes)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-3): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom).
variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-!
## Intermediate base-change short exact sequences for the coinvariants transport tail

The δ-square tiling of `homologyMackeyCoinvariantsSide_δ_naturality_tail`
(`HomologyMackeySidesDelta.lean`) needs group-homology connecting maps between the
three factors of the transport tail — `transportTailPrefix`, the Shapiro
`groupHomology.indIso`, and `corLayerCoeffHomologyTransport`.  Those connecting maps
live on two intermediate short exact sequences of `Rep`-objects, packaged here:

* `corLayerCoinvShortComplex T U K` — the `U'`-coinvariants of the restriction to `K`,
  relabelled along `corLayerEquiv`, i.e. the short complex whose objects are
  `corLayerCoinvCoeff T.Xᵢ U K` over `corLayerSubgroup K U` (the domain of
  `corLayerCoeffHomologyTransport` = codomain of the Shapiro `indIso`);
* `corLayerCoinvIndShortComplex T U K` — its image under `Rep.ind` along
  `(corLayerSubgroup K U).subtype`, whose objects are
  `Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff T.Xᵢ U K)` over `G ⧸ U`
  (the codomain of `transportTailPrefix` = domain of the Shapiro `indIso`).

### On the exactness input

The deliverable spec asked for these to be *derived from* `hCoinv` (the `U`-coinvariants
SES over `G ⧸ U`).  That is **not** mathematically possible: `corLayerCoinvCoeff`
involves `U'`-coinvariants of the *restriction* `Rep.res K.subtype A` (with `U' = U ∩ K`),
and `U'`-coinvariants of the restriction is a genuinely different right-exact functor
from `U`-coinvariants — the natural comparison `(res_K A)_{U'} → (A_U)|_{KU/U}` is
surjective but not injective in general, so no exact functor / base-change iso carries the
`U`-coinvariants SES onto the `U'`-coinvariants-of-restriction SES.  Coinvariants is only
right exact, so short-exactness on the `U'` side cannot be recovered from the `U` side.

Hence the correct exactness input is a **`U'`-coinvariants-of-restriction** SES witness
`hCoinvK`, the coinvariants analogue of the invariants witness `hTt`
(`homologyMackeyCoinvariantsSide_δ_naturality_tail`).  Given `hCoinvK`, both witnesses are
derived by *exact* functors only: `corLayerCoinvShortComplex` by restriction along the
group iso `corLayerEquiv K U` (`resFunctor` is exact), and `corLayerCoinvIndShortComplex`
by induction along the finite-index subgroup `(corLayerSubgroup K U).subtype`
(`Rep.ind` is exact at finite index, being simultaneously a left and a right adjoint of
`Res`).
-/

section IntermediateSES

/-- **`Rep.ind` along a subgroup inclusion of a finite group preserves short exactness.**
At finite index `Rep.ind S.subtype` is exact: it is simultaneously a left adjoint of
`Res` (`Rep.indResAdjunction`) and a right adjoint of `Res` (`Rep.resIndAdjunction`,
valid at finite index), so it preserves finite (co)limits; exactness then follows from
`ShortComplex.ShortExact.map_of_exact`.  The `Rep.ind`/coinvariants analogue of
`coindFunctor_map_shortExact` (`Foundations/Shapiro.lean`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ind_S^G is exact (finite index)
theorem indFunctor_map_shortExact {H : Type u} [Group H] [Finite H] {S : Subgroup H}
    {Y : ShortComplex (Rep k S)} (hY : Y.ShortExact) :
    (Y.map (Rep.indFunctor k S.subtype)).ShortExact := by
  classical
  have : DecidableRel ⇑(QuotientGroup.rightRel S) := Classical.decRel _
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := (Rep.resIndAdjunction k S).rightAdjoint_preservesLimits
  have := (Rep.indResAdjunction k S.subtype).leftAdjoint_preservesColimits
  exact hY.map_of_exact (Rep.indFunctor k S.subtype)

variable (T : ShortComplex (Rep k G)) (V : Subgroup G) [V.Normal] (L : Subgroup G)

/-- **The `U'`-coinvariants-of-restriction short complex over `corLayerSubgroup L V`.**
Objects `corLayerCoinvCoeff T.Xᵢ V L`; the functorial image of `T` under
`Rep.resFunctor L.subtype ⋙ Rep.quotientToCoinvariantsFunctor (V.subgroupOf L)
⋙ Rep.resFunctor (corLayerEquiv L V).symm.toMonoidHom`, matching the definition of
`corLayerCoinvCoeff` (`CoinvariantsIndCorLayer.lean`).  This is the domain of
`corLayerCoeffHomologyTransport` (= codomain of the Shapiro `groupHomology.indIso`). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (coinvariants transport-tail intermediate short complex, `L`-level)
-- Transparent wrapper (`T.map` of a known functor composite): `implicit_reducible`, so
-- proofs about it typecheck at `.implicit` transparency (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def corLayerCoinvShortComplex : ShortComplex (Rep k (corLayerSubgroup L V)) :=
  T.map (Rep.resFunctor L.subtype ⋙
    Rep.quotientToCoinvariantsFunctor (k := k) (V.subgroupOf L) ⋙
    Rep.resFunctor (corLayerEquiv L V).symm.toMonoidHom)

-- Universe pin (TechDebt.md Part I §8, "A spare universe switches off the defeq cache"): the
-- section's `T` elaborates here at `Rep.{max u_2 u}` (the `Rep.indFunctor` source), so every
-- consumer at `T : ShortComplex (Rep.{u} k G)` left `max u ?v =?= u` postponed and paid
-- > 200000 heartbeats elaborating `(corLayerCoinvIndShortComplex T U K).ShortExact`.  Every use
-- is at `Rep.{u}`; the statement text is unchanged.
omit T V [V.Normal] L in
variable (T : ShortComplex (Rep.{u} k G)) (V : Subgroup G) [V.Normal] (L : Subgroup G) in
/-- **The induced short complex over `G ⧸ V`.** Objects
`Rep.ind (corLayerSubgroup L V).subtype (corLayerCoinvCoeff T.Xᵢ V L)`; the image of
`corLayerCoinvShortComplex` under `Rep.ind` along `(corLayerSubgroup L V).subtype`.
This is the codomain of `transportTailPrefix` (= domain of the Shapiro
`groupHomology.indIso`). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (coinvariants transport-tail intermediate short complex, `G ⧸ V`-level)
-- Transparent wrapper (`ShortComplex.map` of `corLayerCoinvShortComplex` along
-- `Rep.indFunctor`): `implicit_reducible`, so proofs about it typecheck at `.implicit`
-- transparency (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def corLayerCoinvIndShortComplex : ShortComplex (Rep k (G ⧸ V)) :=
  (corLayerCoinvShortComplex T V L).map (Rep.indFunctor k (corLayerSubgroup L V).subtype)

omit [Finite G] in
/-- **Short-exactness of `corLayerCoinvShortComplex`**, derived from the
`V'`-coinvariants-of-restriction SES witness `hCoinvL` by restriction along the group
iso `corLayerEquiv L V` (which is exact, being a `resFunctor`).  See the module note:
this is *not* derivable from the `V`-coinvariants SES `hCoinv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (intermediate SES, `L`-level)
theorem corLayerCoinvShortComplex_shortExact
    (hCoinvL : (T.map (Rep.resFunctor L.subtype ⋙
        Rep.quotientToCoinvariantsFunctor (k := k) (V.subgroupOf L))).ShortExact) :
    (corLayerCoinvShortComplex T V L).ShortExact := by
  have h := (Rep.shortExact_res (corLayerEquiv L V).symm.toMonoidHom).2 hCoinvL
  rwa [← ShortComplex.map_comp] at h

/-- **Short-exactness of `corLayerCoinvIndShortComplex`**, derived from `hCoinvL` by
first restricting to the `L`-level (`corLayerCoinvShortComplex_shortExact`) and then
inducing along the finite-index inclusion `(corLayerSubgroup L V).subtype`
(`indFunctor_map_shortExact`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (intermediate SES, `G ⧸ V`-level)
theorem corLayerCoinvIndShortComplex_shortExact
    (hCoinvL : (T.map (Rep.resFunctor L.subtype ⋙
        Rep.quotientToCoinvariantsFunctor (k := k) (V.subgroupOf L))).ShortExact) :
    (corLayerCoinvIndShortComplex T V L).ShortExact := by
  have : Finite (G ⧸ V) :=
    Finite.of_surjective (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
  rw [corLayerCoinvIndShortComplex]
  exact indFunctor_map_shortExact (H := G ⧸ V) (S := corLayerSubgroup L V)
    (Y := corLayerCoinvShortComplex T V L)
    (corLayerCoinvShortComplex_shortExact T V L hCoinvL)

end IntermediateSES
end ContinuousCohomology
