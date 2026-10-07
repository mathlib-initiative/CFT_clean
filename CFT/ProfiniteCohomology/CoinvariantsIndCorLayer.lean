/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.CorestrictionLimit
import CFT.ProfiniteCohomology.IndComp
import CFT.ProfiniteCohomology.IndAlongEquiv
import CFT.ProfiniteCohomology.QuotientCoinvariantsInd
import Mathlib.RepresentationTheory.Induced

/-!
# The coinvariants/`Ind` corLayer coefficient object (cross-quotient base change)

This module fixes the `G/U`-side coefficient object `B` and constructs the
Rep-level coefficient-identification isomorphism required to *state* the
cross-quotient `groupHomology.indIso`/coinflation compatibility square
(scaffold task `profinite-cohom-18-2-4-1-1-1-3-2-1-2-1-1`):

    quotientToCoinvariants (Rep.ind K.subtype C) U
      ≅ Rep.ind (corLayerSubgroup K U).subtype B

where `C := Rep.res K.subtype A` and

    B := Rep.res (corLayerEquiv K U).symm.toMonoidHom
           (quotientToCoinvariants C (U.subgroupOf K)).

This is the coinvariants/`Ind` analogue of `corLayerCoeff`
(`CorestrictionLimit.lean`), which handles the *invariants* side for
corestriction.  It has no Mathlib support and no prior project analogue.

## Main definitions

* `CFT.ProfiniteCohomology.corLayerCoinvCoeff A U K` — the coefficient object
  `B : Rep k (corLayerSubgroup K U)`, the corLayer-transported `U`-coinvariants
  of `C = Rep.res K.subtype A`.  This is the single source of truth for `B`
  shared by the scaffold and its proof/assembly siblings.
* `CFT.ProfiniteCohomology.quotientToCoinvariantsIndCorLayerIso A U K` — the
  Rep-level base-change isomorphism above.

## Reuse

`Rep.ind` / `Rep.indMap` (Mathlib `RepresentationTheory/Induced.lean`),
`quotientToCoinvariants` / `Coinvariants` (Mathlib
`RepresentationTheory/Coinvariants.lean`), `corLayerEquiv` / `corLayerSubgroup`
/ `subtype_comp_corLayerEquiv` and the `corLayerCoeff` transport pattern
(`CorestrictionLimit.lean`).

-- blueprint.tex profinite-cohom:functor-limit (c) (cross-quotient `Ind`/coinvariants base change)
-/

open CategoryTheory Rep Representation

namespace CFT.ProfiniteCohomology

universe u

section CoinvCorLayer

variable {k : Type u} [CommRing k] {G : Type u} [Group G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] (K : Subgroup G)

/-- The `G/U`-side coefficient object `B` for the cross-quotient `Ind`/coinvariants
base change: the `corLayerEquiv`-relabelled `U`-coinvariants of `C = Rep.res K.subtype A`.
Mirrors the transport used in `corLayerCoeff`, but on `quotientToCoinvariants`
(coinvariants) rather than `fixedRep` (invariants). Single source of truth for `B`.

`@[implicit_reducible]`: a transparent wrapper — `Rep.res` of a known representation along a known
group iso. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (corLayer-transported U-coinvariants of `res_K A`)
@[implicit_reducible]
noncomputable def corLayerCoinvCoeff : Rep k (corLayerSubgroup K U) :=
  Rep.res (corLayerEquiv K U).symm.toMonoidHom
    (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))

-- Universe pin (TechDebt.md Part I §8, "A spare universe switches off the defeq cache"): the
-- section's `(A : Rep k G)` gives
-- `corLayerIndCoeff.{u_1, u_2} : Rep.{u_2} k G → Rep.{max u_1 u_2} k G`, so every consumer
-- at `A : Rep.{u}` (all of them) left `max ?v u =?= u` postponed; stating
-- `coinflation_transportTailPrefix_slide` alone cost > 200000 heartbeats (9.8 s; 20 ms with
-- `corLayerIndCoeff.{u, u}`).  Every use is at `Rep.{u}`; the statement text is unchanged.
omit A K in
variable (A : Rep.{u} k G) (K : Subgroup G) in
/-- **Sealed core of the induced coefficient object** `Rep.ind K.subtype
(Rep.res K.subtype A)` used throughout the corLayer coinvariants transport chain
(ELABORATION.md technique 4).  The point of naming this object is that it can be
made `local irreducible` in the consuming (bridge) modules, so the whnf/isDefEq
checks that reconcile the coinvariants carriers `Rep.res (id) (corLayerIndCoeff …)`,
`(quotientToCoinvariantsFunctor U).obj (corLayerIndCoeff …)` and
`(corLayerIndCoeff …).quotientToCoinvariants U` no longer expand the (very large)
induced representation and time out at 800000.  Unfold with `corLayerIndCoeff_def`
(or `simp only [corLayerIndCoeff]`) exactly where the raw `Rep.ind` structure is
genuinely needed. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed induced coefficient core)
noncomputable def corLayerIndCoeff : Rep k G :=
  Rep.ind K.subtype (Rep.res K.subtype A)

omit A K in
variable (A : Rep.{u} k G) (K : Subgroup G) in
/-- Unfolding lemma for the sealed induced coefficient core. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed core unfold)
theorem corLayerIndCoeff_def :
    corLayerIndCoeff A K = Rep.ind K.subtype (Rep.res K.subtype A) := rfl

/-
The packaged base-change isomorphism

    quotientToCoinvariantsIndCorLayerIso :
      quotientToCoinvariants (Rep.ind K.subtype (Rep.res K.subtype A)) U
        ≅ Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)

is assembled below, with NO
`sorry`, from three reusable `Rep`-level infrastructure isomorphisms filed as
sibling children (see the parent task notes for the full derivation):

* pseudofunctoriality of `Rep.ind`:
    `ind (ψ.comp φ) A ≅ ind ψ (ind φ A)`             (child `-1`);
* induction along a group iso equals restriction along its inverse:
    `ind e.toMonoidHom A ≅ res e.symm.toMonoidHom A`  (child `-2`);
* coinvariants across a quotient is induction along the quotient map:
    `quotientToCoinvariants A U ≅ ind (QuotientGroup.mk' U) A`
    (left adjoint of inflation is unique)             (child `-3`).

Route (all steps honest isos, no `sorry`):
  q_!(i_! C) ≅ i̅_!(q'_! C), where q = mk' U, i = K.subtype,
  i̅ = restrictionQuotientMap = subtype ∘ corLayerEquiv, q' = mk' (U.subgroupOf K),
  using `q ∘ i = i̅ ∘ q'` (`mk' U ∘ K.subtype = restrictionQuotientMap ∘ mk'`),
  `subtype_comp_corLayerEquiv`, and pseudofunctoriality of left Kan extension
  (`ind`).  `q'_! C = quotientToCoinvariants C (U.subgroupOf K)` and
  `res (corLayerEquiv).symm` of it is `corLayerCoinvCoeff A U K` by child `-2`.
-/

/-- The monoid-hom equality underlying step (3) of the base-change derivation:
`QuotientGroup.mk' U ∘ K.subtype = restrictionQuotientMap K U ∘ mk' (U.subgroupOf K)`.
Both sides send `x : K` to `mk' U (x : G)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (compatibility of quotient/layer maps)
theorem mk'_comp_subtype_eq :
    (QuotientGroup.mk' U).comp K.subtype
      = (restrictionQuotientMap K U).comp (QuotientGroup.mk' (U.subgroupOf K)) := by
  ext x; rfl

/-- **Cross-quotient `Ind`/coinvariants base change.** The `U`-coinvariants of the
induction `Rep.ind K.subtype (Rep.res K.subtype A)` is the induction, along the
finite-layer subgroup `corLayerSubgroup K U ⊆ G/U`, of the corLayer-transported
`U`-coinvariants coefficient object `corLayerCoinvCoeff A U K`.

Assembled — with NO `sorry` — from the three sibling infrastructure isos
(`quotientToCoinvariantsIndIso`, `Rep.indComp`, `indEquivRes`), the monoid-hom
equality `mk'_comp_subtype_eq`, and `subtype_comp_corLayerEquiv`. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (cross-quotient `Ind`/coinvariants base change)
noncomputable def quotientToCoinvariantsIndCorLayerIso :
    quotientToCoinvariants (Rep.ind K.subtype (Rep.res K.subtype A)) U
      ≅ Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K) :=
  let C := Rep.res K.subtype A
  let D₀ := quotientToCoinvariants C (U.subgroupOf K)
  -- (1) coinvariants across `U` = induction along `mk' U`
  quotientToCoinvariantsIndIso U (Rep.ind K.subtype C) ≪≫
  -- (2) pseudofunctoriality (symm): `ind (mk' U) (ind i C) ≅ ind (mk' U ∘ i) C`
  (Rep.indComp K.subtype (QuotientGroup.mk' U) C).symm ≪≫
  -- (3) `mk' U ∘ K.subtype = restrictionQuotientMap K U ∘ mk' (U.subgroupOf K)`
  eqToIso (congrArg (fun f => Rep.ind f C) (mk'_comp_subtype_eq U K)) ≪≫
  -- (4) pseudofunctoriality: `ind (ī ∘ q') C ≅ ind ī (ind q' C)`
  Rep.indComp (QuotientGroup.mk' (U.subgroupOf K)) (restrictionQuotientMap K U) C ≪≫
  -- (5) inner coinvariants across `U ∩ K` = induction along `mk' (U.subgroupOf K)` (symm)
  (indFunctor k (restrictionQuotientMap K U)).mapIso
    (quotientToCoinvariantsIndIso (U.subgroupOf K) C).symm ≪≫
  -- (6) `restrictionQuotientMap K U = (corLayerSubgroup K U).subtype ∘ corLayerEquiv K U`
  eqToIso (congrArg (fun f => Rep.ind f D₀)
    (subtype_comp_corLayerEquiv (H := K) (U := U)).symm) ≪≫
  -- (7) pseudofunctoriality: `ind (s ∘ e) D₀ ≅ ind s (ind e D₀)`
  Rep.indComp (corLayerEquiv K U).toMonoidHom (corLayerSubgroup K U).subtype D₀ ≪≫
  -- (8) induction along the group iso `corLayerEquiv K U` = restriction along its inverse,
  -- landing on `corLayerCoinvCoeff A U K` by definition of the coefficient object
  (indFunctor k (corLayerSubgroup K U).subtype).mapIso
    (indEquivRes (corLayerEquiv K U) D₀)

/-- **Generator formula for `quotientToCoinvariantsIndCorLayerIso.hom`.**  The 8-fold
base-change isomorphism sends the coinvariant class of the induction generator
`⟦single g ⊗ a⟧` (`IndV.mk K.subtype (res K.subtype A).ρ g a`) to the explicit generator
of `Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)` indexed by
`QuotientGroup.mk' U g`, whose value is the `U∩K`-coinvariant class of `a`.

Assembled by chaining the generator formulas for the eight `Iso.trans` constituents:
`quotientToCoinvariantsIndIso_hom_mk`/`_inv_mk`, `Rep.indComp_hom_mk_index`/`_inv_mk_index`,
`Rep.ind_eqToHom_mk`, `Rep.indMap_mk`, and `indEquivRes_hom_mk`. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (generator formula for the cross-quotient `Ind`/coinvariants base change)
theorem quotientToCoinvariantsIndCorLayerIso_hom_mk (g : G) (a : Rep.res K.subtype A) :
    (quotientToCoinvariantsIndCorLayerIso A U K).hom.hom
        (Coinvariants.mk ((Rep.ind K.subtype (Rep.res K.subtype A)).ρ.comp U.subtype)
          (Representation.IndV.mk K.subtype (Rep.res K.subtype A).ρ g a))
      = Representation.IndV.mk (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K).ρ
          (QuotientGroup.mk' U g)
          (Coinvariants.mk ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) a) := by
  rw [quotientToCoinvariantsIndCorLayerIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, indFunctor_map,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [quotientToCoinvariantsIndIso_hom_mk, Rep.indComp_inv_mk_index,
    Rep.ind_eqToIso_mk (mk'_comp_subtype_eq U K), Rep.indComp_hom_mk_index]
  erw [Rep.indMap_mk]
  rw [quotientToCoinvariantsIndIso_inv_mk]
  -- step (6): the `eqToIso` transport `restrictionQuotientMap = subtype ∘ corLayerEquiv`
  -- collapses to a definitional equality under the preceding `erw`; realign the generator's
  -- inducing hom syntactically so step (7)'s `indComp` generator formula matches.
  rw [show Representation.IndV.mk (restrictionQuotientMap K U)
        ((Rep.res K.subtype A).quotientToCoinvariants (U.subgroupOf K)).ρ
        ((QuotientGroup.mk' U) g * 1)
        (Coinvariants.mk ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) a)
      = Representation.IndV.mk
          ((corLayerSubgroup K U).subtype.comp (corLayerEquiv K U).toMonoidHom)
          ((Rep.res K.subtype A).quotientToCoinvariants (U.subgroupOf K)).ρ
          ((QuotientGroup.mk' U) g * 1)
          (Coinvariants.mk ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) a)
      from rfl]
  rw [Rep.indComp_hom_mk_index]
  erw [Rep.indMap_mk]
  erw [indEquivRes_hom_mk]
  simp only [map_one, mul_one, inv_one, Module.End.one_apply, corLayerCoinvCoeff]

/-- **Sealed-carrier form of the cross-quotient base change.**  Definitionally equal (by
`rfl`) to `quotientToCoinvariantsIndCorLayerIso`, but its *stated type* names the sealed core
`corLayerIndCoeff A K` in the domain instead of the raw `Rep.ind K.subtype …`.  This is a
pure definitional wrapper (no `eqToHom`/transport), so `.hom` reduces to the raw `.hom` by
`rfl`.

Unlike the raw iso, this one is intended **only** for the homology-morphism-level
coinflation–Shapiro bridge (`indIso_coinflation_corLayer_compat` and downstream), where a
consumer marks `corLayerIndCoeff` `local irreducible` so that the coinflation seam
`coinflationHomology (corLayerIndCoeff A K) U n ≫ map(id) (·).hom n` no longer whnf-explodes
at the `quotientToCoinvariants` carrier reconciliation.  Do **not** route element-level
computations (`map_sum`/`Coinvariants.mk` rewriting, e.g. in `HomologyMackeyCoinvariantsBaseChar`)
through the sealed carrier: typeclass search will not unfold the semireducible core, so
`AddCommMonoid`/module instances on the underlying object go unresolved.  Use the raw
`quotientToCoinvariantsIndCorLayerIso` there. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier base-change iso)
noncomputable def quotientToCoinvariantsIndCorLayerIsoSealed :
    quotientToCoinvariants (corLayerIndCoeff A K) U
      ≅ Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K) :=
  quotientToCoinvariantsIndCorLayerIso A U K

/-- The sealed base-change iso equals the raw one by `rfl` (pure definitional wrapper). -/
theorem quotientToCoinvariantsIndCorLayerIsoSealed_eq :
    quotientToCoinvariantsIndCorLayerIsoSealed A U K
      = quotientToCoinvariantsIndCorLayerIso A U K :=
  rfl

/-- **Sealed core of the Shapiro induced coefficient object** `Rep.ind
(corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)`, the `G ⧸ U`-side
induced representation that is the codomain of the cross-quotient base-change iso
and the domain of Shapiro's `groupHomology.indIso` for `corLayerSubgroup K U`.

This is the coinvariants/`Ind` analogue of `corLayerIndCoeff` (ELABORATION.md
technique 4): naming the object lets a downstream module reconcile
`(groupHomology.functor k (G ⧸ U) n).obj (corLayerShapiroCoeff …)` with
`groupHomology (corLayerShapiroCoeff …) n` (the `(functor).map J.hom ≫ indIso.hom`
seam) as a single cheap `functor`-projection delta, instead of whnf-expanding the
large induced representation and timing out beyond 800000 heartbeats.  Unfold with
`corLayerShapiroCoeff_def` (or `simp only [corLayerShapiroCoeff]`) exactly where
the raw `Rep.ind` structure is genuinely needed. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed Shapiro induced coefficient core)
-- Transparent wrapper (`Rep.ind` of a known coefficient): `implicit_reducible`, so `.implicit`
-- proofs see through it; the naming seal above is about default-transparency `whnf`, which the
-- tag does not change (rebuild timings unchanged, PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def corLayerShapiroCoeff : Rep k (G ⧸ U) :=
  Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)

/-- Unfolding lemma for the sealed Shapiro induced coefficient core. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed Shapiro core unfold)
theorem corLayerShapiroCoeff_def :
    corLayerShapiroCoeff A U K
      = Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K) := rfl

/-- **Sealed-carrier form of the cross-quotient base change, Shapiro codomain.**
Definitionally equal (by `rfl`) to `quotientToCoinvariantsIndCorLayerIsoSealed`,
but its *stated* codomain names the sealed Shapiro core `corLayerShapiroCoeff A U K`
instead of the raw `Rep.ind (corLayerSubgroup K U).subtype …`.  With both the
base-change iso codomain and Shapiro's `indIso` domain named through the same
sealed core, the `(functor).map J.hom ≫ indIso.hom` seam reconciles as a single
cheap `functor`-projection delta (no whnf of the induced body). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed Shapiro-carrier base-change iso)
noncomputable def quotientToCoinvariantsIndCorLayerShapiroIsoSealed :
    quotientToCoinvariants (corLayerIndCoeff A K) U ≅ corLayerShapiroCoeff A U K :=
  quotientToCoinvariantsIndCorLayerIsoSealed A U K

/-- The Shapiro-carrier base-change iso equals the sealed one by `rfl`. -/
theorem quotientToCoinvariantsIndCorLayerShapiroIsoSealed_eq :
    quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K
      = quotientToCoinvariantsIndCorLayerIsoSealed A U K :=
  rfl

end CoinvCorLayer

end CFT.ProfiniteCohomology
