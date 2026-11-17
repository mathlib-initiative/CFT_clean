/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TransportTailNormalForm

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCounit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBaseChar


/-!
# Rep-level factorisation data for the transport-tail identity

Rep-level factorisation data assembled for the (now **abandoned**) degree-uniform
Rep-level route to the transport-tail identity
`corLayerCoeff_transport_tail_lhs_eq_normalForm` (`CorLayerCoeffTransport.lean`).

**ROUTE STATUS (task `p15-transport-tail-identity-5`, refuted route).**  The prior
plan attempted to factor *both* sides of that identity as
`groupHomology.map (id (G⧸U)) Φ n ≫ (shared Shapiro/relabel tail)` for coefficient
morphisms `Φ_L, Φ_R : A_U ⟶ Ind_L^{G/U}(Ind_e D₀)` sharing the SAME tail, reducing
the identity to `Φ_L = Φ_R` in `Rep (G ⧸ U)`.  **That reduction is FALSE**: a
verified refutation shows `transportTailCoeffL = |U∩K| • transportTailCoeffR` as
morphisms in `Rep (G ⧸ U)` (equal iff `|U∩K| = 1`; see the REFUTED-ROUTE WARNING on
`transportTailCoeffL`).  The `|U∩K|` discrepancy is irreducibly *homological* (the
`homologyRes`/norm interaction), which is precisely why
`corLayerCoeff_transport_tail_lhs_eq_normalForm` is an operator-accepted gap.  The
false Rep-level lemmas (`transportTailCoeff_regroup_fibre`,
`transportTailCoeff_regroup`, `transportTailCoeffL_eq_transportTailCoeffR`,
`map_transportTailCoeffL_comp_tail_eq_normalForm`) have been retired from this
module.  What remains below is the sound, reusable subset: the structural objects,
the two generator sum-forms, and the RHS factored form.

Fix `A : Rep k G`, `U ⊴ G` normal, `K ≤ G`, and write
`C := Rep.res K.subtype A`, `U' := U.subgroupOf K`, `L := corLayerSubgroup K U`,
`e := corLayerEquiv K U : K ⧸ U' ≃* L`, `D₀ := quotientToCoinvariants C U'`.

This module houses:

* `transportTailCoeffShared` — the common Shapiro-tail target object
  `Rep.ind L.subtype (Rep.ind e.toMonoidHom D₀) : Rep k (G ⧸ U)`, fixed to the RHS
  coefficient choice `Rep.ind e.toMonoidHom D₀` so that `transportTailNormalForm`'s
  tail is verbatim reusable;
* `transportTailCoeffR` — the RHS coefficient morphism, the composite of the three
  leading coefficient factors of `transportTailNormalForm`;
* `transportTailTailShared` — the shared Shapiro/relabel homology tail, the suffix of
  `transportTailNormalForm` after its three leading `map`/`functor.map` coefficient
  factors.

It imports only the exact upstream infrastructure needed (`TransportTailNormalForm`,
`HomologyRestriction`, `TateRestrictionLimit`, `HomologyIndIsoCoinf`) and does **not**
import `CorLayerCoeffTransport`, to stay acyclic: `CorLayerCoeffTransport` (which
discharges the transport-tail residual sorry) consumes this module, not the reverse.

## Status

The Rep-level `Φ_L = Φ_R` route this module was built for has been refuted (task
`p15-transport-tail-identity-5`).  The surviving, sound declarations are:
`transportTailCoeffShared` / `transportTailCoeffR` / `transportTailTailShared`
(structural objects), `transportTailCoeffR_hom_mk` and `transportTailCoeffL_hom_mk`
(the two generator sum-forms; both true), and `transportTailNormalForm_eq_map_coeffR`
(the RHS factored form, `transportTailNormalForm = map (id) Φ_R n ≫ tail`).  The
candidate `transportTailCoeffL` and its factors are retained only as documented
objects (see the REFUTED-ROUTE WARNING on `transportTailCoeffL`).  The
operator-accepted gap in `corLayerCoeff_transport_tail_lhs_eq_normalForm` remains
open and must be discharged *homologically*, not via a Rep-level coefficient equality.

## Reuse

`indUnitCoeff` / `transportTailPrefix` / `transportTailNormalForm` /
`corLayerCoeffHomologyTransport` (`TransportTailNormalForm.lean`),
`quotientToCoinvariantsIndCorLayerIso` / `corLayerCoinvCoeff`
(`CoinvariantsIndCorLayer.lean`), `indEquivRes` (`IndAlongEquiv.lean`),
`corLayerEquiv` / `corLayerSubgroup` (`CorestrictionLimit.lean`),
`quotientToCoinvariants` / `quotientToCoinvariantsFunctor` (Mathlib `Coinvariants.lean`),
`groupHomology.indIso` (Mathlib), `Rep.indMap` (`Foundations/Induced.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b)
-- (Rep-level factorisation data for the transport-tail identity)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-4): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied by the proof-internal Fintype.ofFinite instances below.
-- DecidableEq binders left untouched (orthogonal).
variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep.{u} k G) (U : Subgroup G) [U.Normal] [Finite U] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) [Finite K]

/-- **The common Shapiro-tail target object** `Ind_L^{G/U}(Ind_e D₀) : Rep k (G ⧸ U)`
(with `L := corLayerSubgroup K U`, `e := corLayerEquiv K U`,
`D₀ := quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)`).

The object through which both the LHS Shapiro step
(`groupHomology.indIso L (Rep.res L.subtype (Rep.quotientToInvariants A U)) n`, reconciled
through the
`corLayerEquiv` relabel + `fixedInclRes` inclusion) and the RHS Shapiro step
(`groupHomology.indIso L (Rep.ind e.toMonoidHom D₀) n`) are reconciled.  The coefficient
is fixed to the RHS choice `Rep.ind e.toMonoidHom D₀` so that `transportTailNormalForm`'s
tail is verbatim reusable. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (shared Shapiro-tail target object)
-- A transparent relabel of `Rep.ind L (Rep.ind e D₀)`, unfolded by `transportTailCoeffL_hom_mk`,
-- `transportTailCoeffR_hom_mk` and `transportTailNormalForm_eq_map_coeffR`:
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailCoeffShared : Rep k (G ⧸ U) :=
  Rep.ind (corLayerSubgroup K U).subtype
    (Rep.ind (corLayerEquiv K U).toMonoidHom
      (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)))

/-- **The RHS coefficient morphism** `Φ_R : A_U ⟶ transportTailCoeffShared` in
`Rep (G ⧸ U)`: the composite of the three leading coefficient factors of
`transportTailNormalForm` (`TransportTailNormalForm.lean`):

* `(quotientToCoinvariantsFunctor U).map (indUnitCoeff A K)` — the coinvariants image
  of the `Res ⊣ Coind` adjunction-unit coefficient map;
* `(quotientToCoinvariantsIndCorLayerIso A U K).hom` — the cross-quotient
  `Ind`/coinvariants base change;
* `Rep.indMap L.subtype (indEquivRes e D₀).inv` — the fold of the
  induction-along-`corLayerEquiv` relabel onto the shared coefficient
  `Rep.ind e.toMonoidHom D₀`.

`transportTailNormalForm = groupHomology.map (id) Φ_R n ≫ transportTailTailShared n`
is the deliverable of child `p15-transport-tail-identity-3` (near-definitional). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (RHS coefficient morphism Φ_R)
-- A transparent composite of known maps: `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailCoeffR :
    (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
      transportTailCoeffShared A U K :=
  (Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)
    ≫ (quotientToCoinvariantsIndCorLayerIso A U K).hom
    ≫ Rep.indMap (corLayerSubgroup K U).subtype
        (indEquivRes (corLayerEquiv K U)
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).inv

/-- **The shared Shapiro/relabel homology tail** `Hₙ(G⧸U, transportTailCoeffShared) ⟶
Hₙ(K⧸U', C^{U'})`: the suffix of `transportTailNormalForm` after its three leading
coefficient factors, i.e.

    (groupHomology.indIso L (Rep.ind e.toMonoidHom D₀) n).hom
      ≫ groupHomology.map (id L) (indEquivRes e D₀).hom n
      ≫ corLayerCoeffHomologyTransport A U K n.

Both the RHS factored form (`= map (id) Φ_R n ≫ this`, child `-3`) and the LHS factored
form (`= map (id) Φ_L n ≫ this`, child `-2`) end in this shared tail; the identity then
reduces to `Φ_L = Φ_R` in `Rep (G ⧸ U)` (child `-1-1`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (shared Shapiro/relabel homology tail)
-- A transparent composite of known maps: `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailTailShared (n : ℕ) :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    groupHomology (transportTailCoeffShared A U K) n ⟶
      groupHomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) n :=
  haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  (groupHomology.indIso (corLayerSubgroup K U)
      (Rep.ind (corLayerEquiv K U).toMonoidHom
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).hom
    ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K U))
        (indEquivRes (corLayerEquiv K U)
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom n
    ≫ corLayerCoeffHomologyTransport A U K n

omit [DecidableEq G] [Finite ↥U] [DecidableEq (G ⧸ U)] [Finite ↥K] in
/-- `transportTailPrefix` with its two `groupHomology.functor` images in `map (id)` form, stated
at the prefix's own object spellings so that consumers need not match `groupHomology.functor_map`
across the `(quotientToCoinvariantsFunctor U).obj` / `quotientToCoinvariants` junction. -/
private theorem transportTailPrefix_eq_map (n : ℕ) :
    transportTailPrefix A U K n
      = groupHomology.map (MonoidHom.id (G ⧸ U))
          ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
          (quotientToCoinvariantsIndCorLayerIso A U K).hom n :=
  rfl

omit [DecidableEq (G ⧸ U)] in
omit [DecidableEq G] [Finite ↥U] in
/-- **RHS factored form of the transport-tail normal form.**

`transportTailNormalForm` (`TransportTailNormalForm.lean`) factors as the single
coefficient corestriction `groupHomology.map (id (G⧸U)) Φ_R n` (with `Φ_R`
`transportTailCoeffR`, the composite of its three leading coefficient factors)
followed by the shared Shapiro/relabel homology tail `transportTailTailShared`:

    transportTailNormalForm A U K n
      = groupHomology.map (MonoidHom.id (G ⧸ U)) (transportTailCoeffR A U K) n
        ≫ transportTailTailShared A U K n.

Near-definitional (STEP 2b of the master-hint Rep-level route, child
`p15-transport-tail-identity-3`): unfold both sides, bridge `transportTailPrefix`'s
two endofunctor-form `(functor).map` factors to `map (id)` form via
`groupHomology.functor_map`, then fold the three `map (id)` coefficient factors into
one via `groupHomology.map_id_comp` (functoriality:
`map (id) f ≫ map (id) g = map (id) (f ≫ g)`).  The shared Shapiro/relabel tail
(`indIso ≫ map (id L) (indEquivRes …).hom ≫ corLayerCoeffHomologyTransport`) is
verbatim `transportTailTailShared`, so `Category.assoc` normalisation closes it. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (RHS factored form of the normal form)
theorem transportTailNormalForm_eq_map_coeffR (n : ℕ) [NeZero n] :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    transportTailNormalForm A U K n
      = groupHomology.map (MonoidHom.id (G ⧸ U)) (transportTailCoeffR A U K) n
        ≫ transportTailTailShared A U K n := by
  have : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  have : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  -- Unfold both sides; `transportTailPrefix_eq_map` puts the prefix's two endofunctor-form
  -- `(functor).map` factors in `map (id)` form at the prefix's own object spellings.
  rw [transportTailNormalForm, transportTailPrefix_eq_map]
  simp only [transportTailCoeffR, transportTailTailShared]
  -- Unfold the RHS `map (id) Φ_R` into its three `map (id)` coefficient factors.  Both
  -- `map_id_comp`s are instantiated (`φ`, and the source object at its
  -- `(quotientToCoinvariantsFunctor U).obj` spelling) rather than matched: matching would need
  -- the mvar type checks across Mathlib's `quotientToCoinvariantsFunctor.obj` junction, which
  -- port-source bought with a `respectTransparency.types` marker.
  rw [groupHomology.map_id_comp (φ := (Rep.quotientToCoinvariantsFunctor (k := k) U).map
      (indUnitCoeff A K))]
  rw [groupHomology.map_id_comp
    (A := (Rep.quotientToCoinvariantsFunctor (k := k) U).obj
      (Rep.ind K.subtype (Rep.res K.subtype A)))
    (φ := (quotientToCoinvariantsIndCorLayerIso A U K).hom)]
  -- Both sides are now the same five-factor chain; reassociate the folded triple and
  -- close (the leading `map (id)` factors match up to the associativity bracketing that
  -- `map_id_comp` introduced, so one `congr 1` discharges the residual defeq).
  -- Mathlib v4.36: the `simp only` now closes the goal; the former terminal `congr 1` is redundant.
  simp only [Category.assoc]

/-- **The invariants→coinvariants seam** `σ : Res_L(A^U) ⟶ corLayerCoinvCoeff A U K`
in `Rep k L` (`L := corLayerSubgroup K U`, `e := corLayerEquiv K U`,
`C := Rep.res K.subtype A`, `U' := U.subgroupOf K`,
`corLayerCoinvCoeff A U K = Res_{e⁻¹}(C_{U'})`).

Its underlying linear map is `A^U ↪ C ↠ C_{U'}`, i.e. the inclusion of the
`U`-invariants of `A` into `C = Res_K A` followed by the coinvariants projection
`Coinvariants.mk` onto `C_{U'}`.  Note the identification `A.V = C.V` (restriction
does not change the carrier).  The `L`-equivariance is the corLayer-relabelled
`invariants→coinvariants` seam (STATEMENT-AUDIT-443, the `-2`-coupled content),
discharged by the same reduction as `corLayerCoeff` (`CorestrictionLimit.lean`):
reduce to `K ⧸ U'` via `k := e⁻¹ g`, where both sides act by `A.ρ h` on the
underlying element and agree definitionally. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants→coinvariants seam σ)
noncomputable def transportTailCoeffLSigma :
    Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
      corLayerCoinvCoeff A U K :=
  Rep.ofHom
    ⟨Representation.Coinvariants.mk ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
        ∘ₗ Submodule.subtype (Representation.invariants (A.ρ.comp U.subtype)),
      fun g => by
        have key : ∀ k : K ⧸ U.subgroupOf K,
            (Representation.Coinvariants.mk ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
                ∘ₗ Submodule.subtype (Representation.invariants (A.ρ.comp U.subtype)))
              ∘ₗ (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)).ρ
                  (corLayerEquiv K U k)
              = (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ k
                ∘ₗ (Representation.Coinvariants.mk
                      ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
                    ∘ₗ Submodule.subtype (Representation.invariants (A.ρ.comp U.subtype)))
              := by
          intro k
          refine QuotientGroup.induction_on k ?_
          intro h
          ext a
          rfl
        have := key ((corLayerEquiv K U).symm g)
        simpa using this⟩

/-- **The `Rep k L` coefficient factor** `ρ : Res_L(A^U) ⟶ Ind_e D₀` of the LHS
structural factors, realising the `corLayerEquiv` relabel + `fixedInclRes` inclusion
routed into the coinvariants coefficient `D₀ = C_{U'}` through the shared Shapiro
object.  Concretely `σ ≫ (indEquivRes e D₀).inv`, where `σ` is the
invariants→coinvariants seam and `(indEquivRes e D₀).inv : Res_{e⁻¹}(C_{U'}) ⟶
Ind_e(C_{U'})` folds the relabel back onto the induced coefficient shared with
`transportTailCoeffShared`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (LHS Rep k L coefficient factor ρ)
noncomputable def transportTailCoeffLRho :
    Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
      Rep.ind (corLayerEquiv K U).toMonoidHom
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)) :=
  transportTailCoeffLSigma A U K
    ≫ (indEquivRes (corLayerEquiv K U)
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).inv

-- A transparent composite of known maps (`σ ≫ (indEquivRes e D₀).inv`, no new data): tagged so
-- `transportTailCoeffL_hom_mk`'s `Rep.indMap_mk` step does not need it unfolded at `.implicit`
-- (seamcheck `--assume` what-if, `.lake/whatif1.json`: that row's `needs_ours` goes from
-- {transportTailCoeffLRho, transportTailCoeffLSigma, indEquivResLinearEquiv} to {}).  Standalone
-- `attribute` line so the `def`'s recorded signature stays byte-identical to the port source.
attribute [implicit_reducible] transportTailCoeffLRho

/-- **A candidate LHS coefficient morphism** `Φ_L : A_U ⟶ transportTailCoeffShared`
in `Rep (G ⧸ U)`, built as

    coeffNorm A U                                   -- A_U ⟶ A^U  (`N_U`)
      ≫ indUnitCoeff (Rep.quotientToInvariants A U) L               -- A^U ⟶ Ind_L(Res_L A^U)
      ≫ Rep.indMap L.subtype ρ                      -- Ind_L(Res_L A^U) ⟶ Ind_L(Ind_e D₀)

with `ρ := transportTailCoeffLRho` the `Rep k L` factor realising the `corLayerEquiv`
relabel + `fixedInclRes` inclusion.

**REFUTED-ROUTE WARNING (task `p15-transport-tail-identity-5`).**  This `Φ_L` was
introduced by the (now abandoned) Rep-level route in the belief that the LHS chain
of `corLayerCoeff_transport_tail_lhs_eq_normalForm` factors as
`groupHomology.map (id) Φ_L n ≫ transportTailTailShared n`.  That belief is FALSE.
On a coinvariants generator `⟦x⟧_U`, `transportTailCoeffL_hom_mk` carries the full
`N_U = Σ_{τ∈U}` (so `[G:KU]·|U|` monomials) whereas `transportTailCoeffR_hom_mk`
carries no norm (`[G:K] = [G:KU]·|U|/|U∩K|` monomials); a verified refutation (two
worked models) gives `transportTailCoeffL = |U∩K| • transportTailCoeffR` as morphisms
in `Rep (G ⧸ U)` (equal iff `|U∩K| = 1`).  Consequently *no* Rep-level coefficient
equality `Φ_L = Φ_R` (nor the associated homology equation
`map (id) Φ_L ≫ tail = map (id) Φ_R ≫ tail`, which by additivity of
`groupHomology.map` would reduce to a spurious `(|U∩K|-1) • (map Φ_R ≫ tail) = 0`)
can close the tail identity.  The genuine `|U∩K|` content is homological (it lives in
the `homologyRes`/norm interaction on homology — the operator-accepted gap in
`corLayerCoeff_transport_tail_lhs_eq_normalForm`), not at the coefficient level.
This `Φ_L` is retained only as a documented object (its sum-form
`transportTailCoeffL_hom_mk` is a true lemma about it); it does **not** honestly
factor the LHS chain. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (LHS coefficient morphism Φ_L)
-- A transparent composite of known maps: `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def transportTailCoeffL :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
      transportTailCoeffShared A U K :=
  haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  coeffNorm A U
    ≫ indUnitCoeff (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
    ≫ Rep.indMap (corLayerSubgroup K U).subtype (transportTailCoeffLRho A U K)

omit [Finite G] [DecidableEq G] in
/-- **`(indEquivRes e A).inv.hom` on an element.**  The inverse of the `ind ≅ res`
isomorphism sends `v` to `IndV.mk e.toMonoidHom A.ρ 1 v` (the invFun of
`indEquivResLinearEquiv`). -/
theorem indEquivRes_inv_hom {H : Type u} [Group H] {e : G ≃* H} {B : Rep k G}
    (v : (Rep.res e.symm.toMonoidHom B).V) :
    (indEquivRes e B).inv.hom v = Representation.IndV.mk e.toMonoidHom B.ρ 1 v :=
  rfl

omit [Finite G] [DecidableEq G] in
/-- Generic generator formula for `quotientToCoinvariantsFunctor.map` (cf. the identical
`quotientToCoinvariantsFunctor_hom_mk` in `CorLayerCoeffTransportDelta.lean`): its
underlying map is `Coinvariants.map` of the restricted intertwiner, so it is `rfl`.
Stated generically over `S`, `A'`, `B'`, `ψ` so the defeq check is cheap (no giant
induced object to `whnf`); the caller instantiates it by substitution. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coinvariants functoriality on generators)
private theorem quotientToCoinvariantsFunctor_hom_mk_local {S : Subgroup G} [S.Normal]
    {A' B' : Rep k G} (ψ : A' ⟶ B') (y : A') :
    ((Rep.quotientToCoinvariantsFunctor (k := k) S).map ψ).hom
        (Representation.Coinvariants.mk (A'.ρ.comp S.subtype) y)
      = Representation.Coinvariants.mk (B'.ρ.comp S.subtype) (ψ.hom y) := rfl


omit [DecidableEq G] [DecidableEq (G ⧸ U)] [Finite ↥K] in
/-- **`Φ_L` on a coinvariants generator, split at its leading factor.**  `transportTailCoeffL` is
`coeffNorm A U ≫ (rest)`, but its declared domain is spelled
`(quotientToCoinvariantsFunctor U).obj A` while `coeffNorm A U` is typed at
`quotientToCoinvariants A U`; `Rep.hom_comp` does not match across the two domain spellings
at `instances` transparency (and the generator rewrites that follow refuse to match), so this
API lemma states the split at `Φ_L`'s own spelling.  It replaces port-source's
`attribute [local reducible] Rep.quotientToCoinvariantsFunctor` on `transportTailCoeffL_hom_mk`;
its `rfl` crosses the Mathlib `quotientToCoinvariantsFunctor.obj` junction once. -/
theorem transportTailCoeffL_hom_mk_apply (x : A.V) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    (transportTailCoeffL A U K).hom (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
      = (Rep.indMap (corLayerSubgroup K U).subtype (transportTailCoeffLRho A U K)).hom
          ((indUnitCoeff (Rep.quotientToInvariants A U) (corLayerSubgroup K U)).hom
            ((coeffNorm A U).hom (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x))) :=
  rfl

omit [DecidableEq G] [DecidableEq (G ⧸ U)] [Finite ↥K] in
/-- **Explicit sum formula for `Φ_L` on a coinvariants generator.**  The sibling of
`transportTailCoeffR_hom_mk`.  Chaining the generator formulas of the three factors of
`transportTailCoeffL` (`coeffNorm A U` = `N_U`, `indUnitCoeff (Rep.quotientToInvariants A U) L`, and
`indMap L.subtype (transportTailCoeffLRho A U K)`), the LHS coefficient morphism sends
`⟦x⟧_U` to the coset sum over the right cosets of `L = corLayerSubgroup K U` inside
`G ⧸ U`:
`Σ_{p ∈ rightCosets L} IndV.mk L (out p)
  (ρ ((Rep.quotientToInvariants A U).ρ (out p) (N_U ⟦x⟧_U)))`.

The genuinely new content vs `Φ_R` is the leading `coeffNorm A U` (`N_U`) factor, kept
symbolic in the RHS so it is read off the compiler normal form rather than hand-guessed.

Proof: after `indUnitCoeff_hom_apply` spreads the value `N_U ⟦x⟧_U ∈ A^U` over the right
cosets of `L`, `map_sum` distributes the coset sum through the trailing
`(Rep.indMap L ρ).hom`.  Each summand is then closed by `Rep.indMap_mk`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (explicit sum formula for Φ_L)
theorem transportTailCoeffL_hom_mk (x : A.V) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    (transportTailCoeffL A U K).hom
        (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
      = (∑ p : rightCosets (corLayerSubgroup K U),
          Representation.IndV.mk (corLayerSubgroup K U).subtype
            (Rep.ind (corLayerEquiv K U).toMonoidHom
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
            (Quotient.out p)
            ((transportTailCoeffLRho A U K).hom
              ((Rep.quotientToInvariants A U).ρ (Quotient.out p)
                ((coeffNorm A U).hom
                  (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)))) :
          -- codomain ascription: written as `transportTailCoeffShared A U K` (the LHS's
          -- own codomain) so statement elaboration is a trivial reflexive type match.
          -- Neither leaving the RHS type to be inferred nor ascribing the unfolded form
          -- `Rep.ind L (Rep.ind e D₀)` elaborates within the 400000-heartbeat budget, and
          -- making `transportTailCoeffShared` `reducible` blows the statement `isDefEq`
          -- budget; the ascribed `transportTailCoeffShared A U K` avoids all of these.
          (transportTailCoeffShared A U K).V) := by
  classical
  -- `transportTailCoeffL =
  --   coeffNorm A U ≫ indUnitCoeff (Rep.quotientToInvariants A U) L ≫ indMap L ρ`:
  -- distribute its three factors on the generator with the API lemma (which absorbs the
  -- `quotientToCoinvariants A U` vs `(quotientToCoinvariantsFunctor U).obj A` domain seam).
  rw [transportTailCoeffL_hom_mk_apply]
  -- Spread `N_U ⟦x⟧` over the right cosets of `L`, then distribute the single trailing
  -- `indMap` factor through the coset sum.
  rw [indUnitCoeff_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  -- Close each summand with the `indMap` generator formula
  --   `(indMap L ρ).hom (IndV.mk L (Res_L(A^U)).ρ (out p) v)
  --     = IndV.mk L (Ind_e D₀).ρ (out p) (ρ.hom v)`
  -- with `v = (Rep.quotientToInvariants A U).ρ (out p) ((coeffNorm A U).hom ⟦x⟧)`.
  -- Kept as a terminal `exact` (port-source's in-proof `have : Fintype ↥L` is gone, the
  -- statement's `haveI` suffices).  `rw (transparency := .implicit) [Rep.indMap_mk]` also
  -- closes it, but its proof term makes seamcheck's default-transparency re-check of this
  -- theorem time out (row NOT-CAPTURED, 79-constant trace prefix naming
  -- `transportTailCoeffLSigma`/`transportTailCoeffLRho`); with `exact` the row is captured
  -- and its load-bearing set is Mathlib-only (`.lake/seams5.json`).
  -- NOTE: this requires `A` pinned to `Rep.{u} k G` in the section `variable` — with
  -- `A : Rep k G`'s auto-bound universe the applied `Rep.indMap_mk` (monomorphic at
  -- `Rep.{u}`) forces `u =?= max u u_1`.
  exact Rep.indMap_mk (transportTailCoeffLRho A U K) (Quotient.out p) _

omit [Finite ↥U] [DecidableEq (G ⧸ U)] [Finite ↥K] [DecidableEq G] in
/-- **`Φ_R` on a coinvariants generator, split into its three factors.**  The API lemma
consumers of `transportTailCoeffR` should use instead of `Rep.hom_comp`, which does not split
the composite at `instances` transparency across its two object junctions (the
`(quotientToCoinvariantsFunctor U).obj` vs `quotientToCoinvariants` spelling, and the iso's
codomain `Rep.ind L (corLayerCoinvCoeff A U K)` vs `indMap`'s domain
`Rep.ind L (Rep.res e.symm D₀)`). -/
theorem transportTailCoeffR_hom_mk_apply (x : A.V) :
    (transportTailCoeffR A U K).hom
        (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
      = (Rep.indMap (corLayerSubgroup K U).subtype
            (indEquivRes (corLayerEquiv K U)
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).inv :
          -- domain and codomain ascribed at the neighbouring spellings (the iso's codomain,
          -- the LHS's own codomain): unifying the carriers `↑(transportTailCoeffShared …)`
          -- and `↑(Rep.ind L (Rep.ind e D₀))` in the `Eq` times out (as in
          -- `transportTailCoeffL_hom_mk`).
          Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K) ⟶
            transportTailCoeffShared A U K).hom
          ((quotientToCoinvariantsIndCorLayerIso A U K).hom.hom
            (((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)).hom
              (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x))) := by
  -- `Rep.hom_comp` and `comp_apply` instantiated (named `f`, `..`) rather than matched: the
  -- instantiation crosses the two object junctions by default-transparency unification, where
  -- matching their pattern needs the mvar type checks at `instances` (and a bare `rfl` here
  -- exceeds `maxRecDepth`).
  rw [transportTailCoeffR,
    Rep.hom_comp (f := (Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K))]
  refine Eq.trans (Representation.IntertwiningMap.comp_apply ..) ?_
  exact (DFunLike.congr_fun (Rep.hom_comp (f := (quotientToCoinvariantsIndCorLayerIso A U K).hom)
    (g := _)) _).trans (Representation.IntertwiningMap.comp_apply ..)

-- `Rep.indMap L.subtype (indEquivRes e D₀).inv` has domain spelled `Rep.res e.symm D₀`
-- while the base-change iso's codomain is `Rep.ind L.subtype (corLayerCoinvCoeff A U K)`;
-- both `corLayerCoinvCoeff` and `transportTailCoeffShared` are `implicit_reducible`, so the
-- `map_sum` / generator `rw`s below are run at `(transparency := .implicit)` and match
-- across that spelling (TechDebt §8; port-source used `attribute [local reducible]` and two
-- `change`s under `maxRecDepth 4000` here, none of which is needed any more).  The three-factor
-- split goes through the API lemma `transportTailCoeffR_hom_mk_apply` (which replaced the
-- `respectTransparency.types` marker this theorem used to carry for `Rep.hom_comp`).
omit [Finite ↥U] [DecidableEq (G ⧸ U)] [Finite ↥K] [DecidableEq G] in
/-- **Explicit sum formula for `Φ_R` on a coinvariants generator.**  Chaining the
generator formulas of the three factors of `transportTailCoeffR`
(`quotientToCoinvariantsFunctor.map`, `quotientToCoinvariantsIndCorLayerIso.hom`,
`indMap L.subtype (indEquivRes e D₀).inv`), the RHS coefficient morphism sends
`⟦x⟧_U` to the coset sum
`Σ_{q ∈ rightCosets K} IndV.mk L (mk' U q.out) (IndV.mk e 1 ⟦A.ρ q.out x⟧_{U'})`.

Proof: after `quotientToCoinvariantsFunctor_hom_mk_local` + `indUnitCoeff_hom_apply`
spread `⟦x⟧_U` over the right cosets, `map_sum` distributes the coset sum through
`Coinvariants.mk`, the iso (named explicitly: an unapplied `map_sum` stalls on the
coinvariants-of-induced `AddCommMonoid` instance) and `indMap …`.  Each summand is then
closed by the three factors' generator formulas, all rewritten at
`(transparency := .implicit)` so the `corLayerCoinvCoeff` / `transportTailCoeffShared`
spellings align through their `implicit_reducible` tags. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (explicit sum formula for Φ_R)
theorem transportTailCoeffR_hom_mk (x : A.V) :
    (transportTailCoeffR A U K).hom
        (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
      = ∑ q : rightCosets K,
          Representation.IndV.mk (corLayerSubgroup K U).subtype
            (Rep.ind (corLayerEquiv K U).toMonoidHom
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
            (QuotientGroup.mk' U (Quotient.out q))
            (Representation.IndV.mk (corLayerEquiv K U).toMonoidHom
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ 1
              (Representation.Coinvariants.mk
                ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
                (A.ρ (Quotient.out q) x))) := by
  classical
  rw [transportTailCoeffR_hom_mk_apply, quotientToCoinvariantsFunctor_hom_mk_local,
    indUnitCoeff_hom_apply]
  rw (transparency := .implicit) [map_sum]
  rw (transparency := .implicit) [map_sum (quotientToCoinvariantsIndCorLayerIso A U K).hom.hom]
  rw (transparency := .implicit) [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw (transparency := .implicit) [quotientToCoinvariantsIndCorLayerIso_hom_mk, Rep.indMap_mk,
    indEquivRes_inv_hom]


end ContinuousCohomology
