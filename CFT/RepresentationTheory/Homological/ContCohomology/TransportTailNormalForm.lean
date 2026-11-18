/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf


/-!
# Shared coinvariants-side transport-tail normal form

Single source of truth for the four coinvariants-side transport-tail definitions
used by the transport-tail residual argument:

* `indUnitCoeff` — the `Res ⊣ Coind` adjunction-unit coefficient map
  `A ⟶ Rep.ind K.subtype C` (`C := Rep.res K.subtype A`);
* `corLayerCoeffHomologyTransport` — the coinvariants-side coefficient transport on
  homology, relabelling back along `corLayerEquiv K U` and applying `coeffNorm C U'`;
* `transportTailPrefix` — the shared leading corestriction prefix;
* `transportTailNormalForm` — the common `K`-level Shapiro normal form.

This module imports only `TateRestrictionLimit` and `HomologyIndIsoCoinf` (the exact
upstream infrastructure these definitions need), so it is upstream of
`CorLayerCoeffTransport` (which discharges the transport-tail residual sorry against
`transportTailNormalForm`).  Consumers import this one and reference the same
`transportTailNormalForm` — no duplication, no `rfl` bridge.

## Reuse

`coeffNorm` (`Deflation.lean`), `resCoindAdjunction` / `indCoindIso`
(`Foundations/Induced.lean`), `groupHomologyIsoOfCompatiblePair`
(`Foundations/HomologyGroupIso.lean`), `groupHomology.indIso` (Mathlib),
`quotientToCoinvariantsIndCorLayerIso` / `corLayerCoinvCoeff` / `corLayerShapiroCoeff`
(`CoinvariantsIndCorLayer.lean`), `corLayerCoinvCompatIso` (`HomologyIndIsoCoinf.lean`),
`indEquivRes` (`IndAlongEquiv.lean`), `tateLayerRelabelIso` (`TateRestrictionLimit.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) [Finite K]

open scoped Classical in
/-- **Shapiro-iso relabel along a coefficient isomorphism.**

General, coefficient-abstract helper: for an isomorphism `ψ : A ≅ B` of
`S`-representations, the Shapiro iso `groupHomology.indIso` on the source `A`
factors through the one on `B` by pre- and post-composing with the induced
relabel maps.  This is exactly `groupHomology.indIso_naturality` on `ψ.hom` with the two
`ψ`-relabel factors cancelled through `map_id`.

Stated with an *explicit* `[DecidableEq H]` (rather than the `open Classical`
used by `indIso_naturality`) so that, when instantiated at `H := G ⧸ U`, the
`indIso` occurrences use the ambient `DecidableEq (G ⧸ U)` instance and hence
match the goal of `corLayerCoeff_transport_tail_rhs_eq_normalForm`
syntactically.  The internal appeal to the `Classical`-based
`indIso_naturality` is bridged by `Subsingleton.elim` on the differing
`DecidableEq` instance — cheap here because the coefficient objects are abstract
variables (no `whnf` through the large induced/coinvariants objects).

Hoisted here (upstream of `CorLayerCoeffTransport`, which imports this module) as
the single source of truth for the Shapiro relabel helper, kept in a cycle-free
ancestor so downstream consumers need not import each other. -/
-- blueprint.tex foundations:shapiro (Prop 1.13) (Shapiro-iso relabel helper)
theorem indIso_hom_relabel {H : Type u} [Group H]
    (S : Subgroup H) {X Y : Rep.{u} k S} (ψ : X ≅ Y) (n : ℕ) :
    (groupHomology.indIso S X n).hom
      = groupHomology.map (MonoidHom.id H) (Rep.indMap S.subtype ψ.hom) n
        ≫ (groupHomology.indIso S Y n).hom
        ≫ groupHomology.map (MonoidHom.id S) ψ.inv n := by
  have hnat : groupHomology.map (MonoidHom.id H) (Rep.indMap S.subtype ψ.hom) n
        ≫ (groupHomology.indIso S Y n).hom
      = (groupHomology.indIso S X n).hom
        ≫ groupHomology.map (MonoidHom.id S) ψ.hom n := by
    convert groupHomology.indIso_naturality S ψ.hom n using 10
  rw [← Category.assoc, hnat, Category.assoc, ← groupHomology.map_id_comp,
      Iso.hom_inv_id, groupHomology.map_id, Category.comp_id]

-- Universe pin (TechDebt.md Part I §8, "A spare universe switches off the defeq cache"): the
-- section's `(A : Rep k G)` elaborates here at `Rep.{max u_2 u}` (the `Rep.ind` codomain), so every
-- consumer at `A : Rep.{u}` left `max u ?v =?= u` postponed and paid > 200000 heartbeats just to
-- elaborate `coinv(indUnitCoeff A K) ≫ quotientToCoinvariantsIndCorLayerIso A U K`.  Every use is
-- at `Rep.{u}`; the statement text is unchanged.
omit A K [Finite K] in
variable (A : Rep.{u} k G) (K : Subgroup G) in
/-- The **adjunction-unit coefficient map** `uA' : A ⟶ Rep.ind K.subtype C`
(`C := Rep.res K.subtype A`): the unit of the `Res ⊣ Coind` adjunction followed
by the (finite-index) `indCoindIso`.  This is exactly the coefficient morphism
that `homologyRes A K n` factors through (see `HomologyRestriction.lean`). -/
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (Res⊣Coind unit, transported to Ind)
-- Transparent wrapper (an adjunction-unit component composed with a known iso inverse):
-- `implicit_reducible`, so proofs about it typecheck at `.implicit` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def indUnitCoeff :
    A ⟶ Rep.ind K.subtype (Rep.res K.subtype A) := by
  classical
  exact (Rep.resCoindAdjunction k K.subtype).unit.app A
    ≫ (Rep.indCoindIso (Rep.res K.subtype A)).inv
/-- The **coinvariants-side coefficient transport on homology** from the corLayer
coinvariants coefficient `corLayerCoinvCoeff A U K` (a `Rep k L`) to the
invariants coefficient `Rep.quotientToInvariants C U'` (a `Rep k (K ⧸ U')`):

* relabel the group back along `e := corLayerEquiv K U` using
  `corLayerCoinvCompatIso A U K` (its `.inv`, landing in
  `groupHomology (quotientToCoinvariants C U') n`);
* apply the coefficient norm `coeffNorm C U' : C_{U'} ⟶ C^{U'}` through the
  group-homology functor.

Both factors are honest existing maps; the assertion that the *composite* is an
isomorphism is the homological Tate-acyclicity content deferred to the proof of
`corLayerCoeff_homology_transport`.  (`C^{U'} = A^{K ∩ U}`.) -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants-side coefficient transport)
-- Transparent wrapper (a known iso inverse composed with a functor image of `coeffNorm`; the
-- `haveI`s only supply instances): `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def corLayerCoeffHomologyTransport (n : ℕ) :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    groupHomology (corLayerCoinvCoeff A U K) n ⟶
      groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n :=
  haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (corLayerCoinvCompatIso A U K) n).inv
    ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
        (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))

/-- **Shared coinvariants-side prefix** of the transport-tail normal form: the
two leading corestriction factors — the coinvariants image of the adjunction
unit `indUnitCoeff A K` followed by the cross-quotient base change
`quotientToCoinvariantsIndCorLayerIso`.

Extracted as an opaque `noncomputable def` (ELABORATION.md technique 4) so the
expensive seam over the large induced/coinvariants objects at the
`quotientToCoinvariantsIndCorLayerIso.hom` junction is elaborated **once** here
rather than re-paid in each of the three sharing declarations
(`transportTailNormalForm`, `corLayerCoeff_transport_tail_rhs_eq_normalForm`,
`corLayerCoeff_homology_transport_tail`).

Written with the *endofunctor* form `(groupHomology.functor k (G⧸U) n).map φ`
instead of `groupHomology.map (MonoidHom.id (G⧸U)) φ n` (ELABORATION.md
technique 12, kill the seam at the source): the two forms are definitionally
equal (`groupHomology.functor_map`), but the endofunctor form's codomain is the
clean `groupHomology B n` rather than `groupHomology ((Rep.res (id)).obj B) n`,
so Lean never has to `whnf` the `Rep.res (MonoidHom.id _)` coefficient carrier
over the induced/coinvariants object.  With that seam gone the whole prefix
elaborates well under the ceiling and the three consumers drop their >800000
overrides.

MEASURED (hygiene-heartbeats-9): elaborating the `Iso.trans`-composite
`quotientToCoinvariantsIndCorLayerIso.hom` and its type over the induced module
was the residual cost — green at 400000 heartbeats (down from the previous
6400000 inline overrides), paid **once** here; since the `Rep.{u}` pin of `indUnitCoeff`
it elaborates within the default budget (no override).  It is a `Rep`-level base-change
iso, not a degree-cast/shift junction, so the transport API does not package
it. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (shared coinvariants-side prefix)
-- Transparent wrapper (a composite of two `groupHomology.functor` images of known maps; the
-- stated codomain names the sealed core `corLayerShapiroCoeff`): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailPrefix (n : ℕ) :
    groupHomology ((Rep.quotientToCoinvariantsFunctor (k := k) U).obj A) n ⟶
      -- Stated codomain sealed to the opaque Shapiro core `corLayerShapiroCoeff A U K`
      -- (`:= Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)`, `rfl`-equal
      -- to the literal below).  The definition body is unchanged; naming the sealed core in
      -- the *type* keeps `coinf ≫ transportTailPrefix`'s type carrying the core so the
      -- downstream Shapiro `(functor).map J ≫ indIso` seam reconciles as a cheap
      -- functor-projection delta instead of whnf-expanding the induced body (> 800000 hb).
      -- blueprint.tex profinite-cohom:functor-limit (b) (sealed Shapiro codomain)
      groupHomology (corLayerShapiroCoeff A U K) n :=
  (groupHomology.functor k (G ⧸ U) n).map
      ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K))
    ≫ (groupHomology.functor k (G ⧸ U) n).map
        (quotientToCoinvariantsIndCorLayerIso A U K).hom

set_option maxHeartbeats 400000 in
-- The Shapiro `indIso` composite over the induced/coinvariants objects is expensive to
-- elaborate (measured after the `Rep.{u}` pin of `indUnitCoeff`: fails at 250000,
-- passes at 300000).
/-- **Common `K`-level Shapiro normal form** for the transport-tail residual
(coinvariants side), target of `corLayerCoeff_transport_tail_rhs_eq_normalForm`
and its invariants-side sibling.

Starting from the RHS of `corLayerCoeff_homology_transport_tail`, collapse the two
leading `groupHomology.map (id (G⧸U))` factors and push the final `indMap`-tail of
`quotientToCoinvariantsIndCorLayerIso` through the Shapiro iso
`groupHomology.indIso` (naturality in the coefficient), landing the Shapiro step
at the `L`-level with coefficient `Rep.ind (corLayerEquiv K U) (C_{U'})`.  The
coefficient morphism folds the induction-along-`corLayerEquiv` relabel back onto
the original coinvariants coefficient by precomposing with
`(indEquivRes …).inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (K-level Shapiro normal form)
-- Transparent wrapper (a composite of known maps behind instance-only `haveI`s), unfolded by
-- `transportTailNormalForm_eq_map_coeffR`: `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailNormalForm (n : ℕ) [NeZero n] :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    groupHomology ((Rep.quotientToCoinvariantsFunctor (k := k) U).obj A) n ⟶
      groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n :=
  haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  transportTailPrefix A U K n
    ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
        (Rep.indMap (corLayerSubgroup K U).subtype
          (indEquivRes (corLayerEquiv K U)
            (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).inv) n
    ≫ (groupHomology.indIso (corLayerSubgroup K U)
        (Rep.ind (corLayerEquiv K U).toMonoidHom
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).hom
    ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K U))
        (indEquivRes (corLayerEquiv K U)
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom n
    ≫ corLayerCoeffHomologyTransport A U K n
end ContinuousCohomology
