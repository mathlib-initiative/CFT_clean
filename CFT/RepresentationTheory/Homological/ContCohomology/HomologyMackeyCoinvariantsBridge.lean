/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeySides

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf


/-!
# Coinvariants-side ↦ restriction/deflation bridge (functor↔map seam resolved)

This module provides the **bridge** that lets the Mackey-route reproof of
`deflationHomology_comp_homologyRes_layer` (HomologyDeflationRestrictionLayer.lean)
reach the layer proof's existing tail without touching the intractable
`CorLayerCoeffTransport.lean:364` sorry: it proves, sorry-free, that the
coinvariants Mackey side `homologyMackeyCoinvariantsSide A U K n` equals the
restriction/deflation composite `homologyRes A K n ≫ deflationHomology …`.

## The functor↔map seam and how it is resolved

The obstruction recorded by the parent tasks is that
`homologyMackeyCoinvariantsSide` unfolds (through `coinvTransportPrefix` and
`transportTailPrefix`) to a chain whose two `groupHomology.functor.map`
base-change factors — the coinvariants image of the adjunction unit
`indUnitCoeff A K` and the cross-quotient base change
`quotientToCoinvariantsIndCorLayerIso A U K` — sit over the raw induced
coefficient object `Rep.ind K.subtype (Rep.res K.subtype A)`.  Reassociating
these two factors (to isolate the unit factor for the coinflation slide) or
reconciling a `coinflationHomology (Rep.ind …)` with a
`coinflationHomology (corLayerIndCoeff …)` both force Lean to `whnf` the large
induced module and time out even at 800000 heartbeats.

The fix uses the sealed core `corLayerIndCoeff` and the sealed carriers
`quotientToCoinvariantsIndCorLayerIsoSealed` /
`indIso_coinflation_corLayer_compat_functorForm_sealed` landed by the prerequisite
task, together with two thin renamings that keep every carrier *syntactically*
sealed so no raw↔sealed reconciliation is ever triggered:

* `indUnitCoeffSealed` — the adjunction unit `indUnitCoeff A K` retyped with
  codomain `corLayerIndCoeff A K` (definitionally equal, `rfl`).  Because it is a
  *named* constant, the coinflation naturality slide
  (`coinflationHomology_naturality_functor`) produces `coinflationHomology
  (corLayerIndCoeff A K) U n` *syntactically* — a bare ascription is stripped by
  `reassoc_of%` and would instead yield the raw induced carrier.
* `transportTailPrefix_eq_sealed` — rewrites `transportTailPrefix` into its two
  functor factors named through `indUnitCoeffSealed` and
  `quotientToCoinvariantsIndCorLayerIsoSealed`, by a single `rfl`.

With everything sealed, `coinflation_transportTailPrefix_slide` performs the slide
and `indIso_coinflation_corLayer_compat_functorForm_sealed` performs the
cross-quotient Shapiro/coinflation compatibility, both matching syntactically; the
proof then runs the layer proof's original tail.

-- blueprint.tex profinite-cohom:functor-limit (b)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- **Sealed-carrier form of the adjunction unit `indUnitCoeff A K`.**  The same
morphism, but retyped with codomain the sealed core `corLayerIndCoeff A K`
(definitionally the raw `Rep.ind K.subtype (Rep.res K.subtype A)`).  Being a named
constant (not a bare type ascription) is essential: `reassoc_of%` on the
coinflation naturality slide keeps the resulting coefficient
`corLayerIndCoeff A K` syntactic instead of unfolding it to the raw induced
object. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier adjunction unit)
noncomputable def indUnitCoeffSealed : A ⟶ corLayerIndCoeff A K :=
  indUnitCoeff A K

omit [Finite ↥K] in
theorem indUnitCoeffSealed_eq : indUnitCoeffSealed A K = indUnitCoeff A K := rfl

-- The two `groupHomology.functor.map` factors of `transportTailPrefix` are named
-- through the sealed core `corLayerIndCoeff` (the unit is `indUnitCoeffSealed`, the
-- base-change iso is `quotientToCoinvariantsIndCorLayerIsoSealed`).  Both are
-- definitionally the raw carriers (one delta each), so the equality is `rfl`; the
-- point is that the *result* reads `corLayerIndCoeff`, which keeps the coinflation
-- slide and Shapiro compatibility syntactic.  (Green at the default heartbeat limit on
-- this toolchain; port-source carried a `maxHeartbeats 800000` here.)
omit [Finite ↥U] [Finite ↥K] in
/-- **Sealed-carrier form of `transportTailPrefix`.**  Its two
`groupHomology.functor.map` factors are named through the sealed core
`corLayerIndCoeff A K`.  Proved by `rfl`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier transport prefix)
theorem transportTailPrefix_eq_sealed (n : ℕ) :
    transportTailPrefix A U K n
      = (groupHomology.functor k (G ⧸ U) n).map
          ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeffSealed A K))
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom := by
  rfl

-- port-source's `maxHeartbeats 800000` (later 600000) is gone: its cost was elaborating the
-- *statement* (`coinflationHomology (corLayerIndCoeff A K) U n ≫ (functor).map _` with a
-- postponed `max ?v u =?= u`), removed at the root by the `Rep.{u}` pin of `corLayerIndCoeff`.
-- Declared seam (upstream): `rw [transportTailPrefix_eq_sealed]` leaves the goal's
-- `(groupHomology.functor k (G ⧸ U) n).obj` / `groupHomology` junction ill-typed at `.implicit`.
set_option backward.isDefEq.respectTransparency false in
omit [Finite ↥U] [Finite ↥K] in
/-- **Coinflation slide across the transport prefix (sealed).**  The coinflation
prefix `coinflationHomology A U n` slides through `transportTailPrefix` to the
sealed induced coefficient `corLayerIndCoeff A K`, leaving the corestriction
`groupHomology.map (id) (indUnitCoeffSealed)` in front.  All carriers are named
through the sealed core, so no reassociation or reconciliation across the raw
induced object is needed. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinflation slide across transport prefix)
theorem coinflation_transportTailPrefix_slide (n : ℕ) :
    coinflationHomology A U n ≫ transportTailPrefix A U K n
      = groupHomology.map (MonoidHom.id G) (indUnitCoeffSealed A K) n
          ≫ coinflationHomology (corLayerIndCoeff A K) U n
          ≫ (groupHomology.functor k (G ⧸ U) n).map
              (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom := by
  rw [transportTailPrefix_eq_sealed,
    reassoc_of% (coinflationHomology_naturality_functor U n (indUnitCoeffSealed A K))]

-- port-source carried `maxHeartbeats 800000` and `respectTransparency.types false` here;
-- both proved unnecessary on this toolchain (deleted, module green).  Declared seam: the
-- closing `exact` matches the raw `indIso` factors against the seam lemma's sealed carriers
-- through one delta of the deliberate seal `corLayerIndCoeff` (verdict api-lemma).
set_option backward.isDefEq.respectTransparency false in
omit [Finite ↥U] [Finite ↥K] in
/-- **Folded coinflation-slide + Shapiro/coinflation compat (sealed).**  Combines the
coinflation slide across `transportTailPrefix` with the cross-quotient Shapiro/coinflation
compatibility square, stated entirely with the **folded** `transportTailPrefix` on the LHS
(whose *stated* codomain is the clean `groupHomology (Rep.ind …) n`).  Keeping
`transportTailPrefix` folded is essential: unfolding it (via the slide) exposes the raw
`(groupHomology.functor k (G ⧸ U) n).map …` factor whose codomain `(functor).obj (Rep.ind …)`
is only *definitionally* — not syntactically — the `groupHomology (Rep.ind …) n` domain of
the following Shapiro `indIso`.  A tactic goal carrying that seam is not type-correct under
`instances` transparency, so neither `simp`/`rw [Category.assoc]` nor the compat
`reassoc_of%` can traverse it; and the `map`-form alternative whnf-explodes (> 800000) on
the `Rep.res (MonoidHom.id _)` reconciliation over the **unsealed** Shapiro induced
coefficient `Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)`.  Proving
this lemma inside the module responsible for the Shapiro/coinflation compat — where the
Shapiro induced coefficient can be sealed the way `corLayerIndCoeff` is — keeps the seam
reconciliation cheap; here the *statement* stays folded/type-correct, so the consumer
(`homologyMackeyCoinvariantsSide_eq_homologyRes_deflation`) applies it by a clean keyed
`rw [reassoc_of% …]`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (folded slide + Shapiro/coinflation compat)
theorem coinflation_slide_compat_sealed (n : ℕ) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableEq G := Classical.decEq _
    haveI : DecidableEq (G ⧸ U) := Classical.decEq _
    coinflationHomology A U n
        ≫ transportTailPrefix A U K n
        ≫ (groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n).hom
      = groupHomology.map (MonoidHom.id G) (indUnitCoeffSealed A K) n
          ≫ (groupHomology.indIso K (Rep.res K.subtype A) n).hom
          ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (corLayerCoinvCompatIso A U K) n).hom := by
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  have : DecidableEq G := Classical.decEq _
  have : DecidableEq (G ⧸ U) := Classical.decEq _
  -- Slide the coinflation prefix through the (Shapiro-core-sealed-codomain)
  -- `transportTailPrefix`, then discharge to the both-cores-sealed seam lemma.
  -- Since `transportTailPrefix`'s codomain now carries the sealed core
  -- `corLayerShapiroCoeff` (prereq …-1-3), the post-slide junction objects are
  -- sealed-named and instance-free, so only the trailing `indIso` factors carry a
  -- `DecidableEq` — which must be pinned (below) to match the goal's carriers.
  rw [← Category.assoc (coinflationHomology A U n) (transportTailPrefix A U K n),
      coinflation_transportTailPrefix_slide A U K n]
  -- Discharge to the both-cores-sealed seam lemma with `@`-explicit `DecidableEq`
  -- instances (`Classical.decEq`, matching the statement's `haveI`s), so the trailing
  -- `indIsoShapiroSealed`/`indIsoKSealed` carriers key-match the goal's raw `indIso`
  -- factors term-for-term instead of triggering the `f a =?= f b` decidability whnf.
  exact @coinflation_slide_compat_seam_shapiro k _ G _ (Classical.decEq G) A U _
    (Classical.decEq (G ⧸ U)) K n (indUnitCoeffSealed A K)

-- respectTransparency false: the assembly rewrites through the sealed induced coefficient
-- carrier baked by `coinvTransportPrefix`; without it `rw [Iso.hom_inv_id_assoc]` finds no
-- instance of its pattern (measured).  port-source's `maxHeartbeats 800000` is not needed.
set_option backward.isDefEq.respectTransparency false in
omit [Finite ↥U] in
/-- **Coinvariants Mackey side ↦ restriction/deflation.**  The `U'`-norm-of-restriction
(coinvariants) Mackey side `homologyMackeyCoinvariantsSide A U K n` equals the homology
restriction to `K` followed by the deflation on homology, i.e. exactly the RHS of
`deflationHomology_comp_homologyRes_layer`.

This is the bridge the Mackey-route reproof of `deflationHomology_comp_homologyRes_layer`
consumes: composing with the general-`n` Mackey equality
`homologyMackeyInvariantsSide_eq_coinvariantsSide` closes the layer square without the
`CorLayerCoeffTransport.lean:364` sorry. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem homologyMackeyCoinvariantsSide_eq_homologyRes_deflation (n : ℕ) [NeZero n] :
    homologyMackeyCoinvariantsSide A U K n
      = homologyRes A K n
        ≫ deflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n := by
  -- Supply the `DecidableEq` instances in exactly the `coinvTransportPrefix`-baked form
  -- so the `indIso`/coefficient carriers match term-for-term.
  have : DecidableEq G := Classical.decEq _
  have : DecidableEq (G ⧸ U) := Classical.decEq _
  -- Unfold to the coinvariants transport prefix, then rewrite with the **folded**
  -- slide+compat lemma `coinflation_slide_compat_sealed`.  Because that lemma's LHS keeps
  -- `transportTailPrefix` folded (clean stated codomain), its reassociated form occurs as
  -- a type-correct contiguous suffix of the goal; the `map`-form iso seam that would
  -- whnf-explode is confined to that lemma's (deferred) proof, not this assembly.
  rw [homologyMackeyCoinvariantsSide, coinvTransportPrefix]
  simp only [Category.assoc]
  rw [reassoc_of% (coinflation_slide_compat_sealed A U K n)]
  -- Layer tail: unfold the coefficient transport, cancel the compatible-pair iso
  -- hom/inv, and reconcile the corestriction unit with `homologyRes`/`deflationHomology`.
  rw [corLayerCoeffHomologyTransport]
  rw [Iso.hom_inv_id_assoc]
  rw [indUnitCoeffSealed_eq, homologyRes, homologyCoindIso, deflationHomology_eq,
      indUnitCoeff]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      groupHomology.functor_map]
  rw [groupHomology.map_id_comp]
  rfl

end ContinuousCohomology
