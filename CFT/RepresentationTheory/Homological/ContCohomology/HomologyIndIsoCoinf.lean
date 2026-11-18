/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.CoinvariantsIndCorLayer

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyGroupIso


/-!
# Cross-quotient compatibility of Shapiro's `groupHomology.indIso` with coinflation

This module *states* (proof deferred) the generic, abstract-Mathlib-object
compatibility of Shapiro's group-homology isomorphism `groupHomology.indIso`
with coinflation across the quotient `QuotientGroup.mk' U : G → G ⧸ U`.

For `A : Rep k G`, `U ⊴ G` normal and `K ≤ G` a subgroup, write
`C := Rep.res K.subtype A` and `U' := U.subgroupOf K`.  There are two ways to
pass from `Hₙ(G, Ind_K C)` to `Hₙ(corLayerSubgroup K U, B)`, where
`B := corLayerCoinvCoeff A U K`:

* **coinflate first, then Shapiro downstairs.**  Coinflate over `U`
  (`coinflationHomology (Ind_K C) U`), transport the coefficients through the
  cross-quotient base-change iso `quotientToCoinvariantsIndCorLayerIso A U K`,
  then apply Shapiro's `indIso` for `corLayerSubgroup K U` over the ambient
  group `G ⧸ U`.
* **Shapiro upstairs first, then coinflate.**  Apply Shapiro's `indIso` for `K`
  over `G` to land in `Hₙ(K, C)`, coinflate over `U' = U.subgroupOf K`, then
  relabel the group along `corLayerEquiv K U : K ⧸ U' ≃* corLayerSubgroup K U`
  via `groupHomologyIsoOfCompatiblePair`.

The deliverable of *this* task is exactly that these two composites are
well-typed and stated as an equality; the mathematical proof is deferred to
`profinite-cohom-18-2-4-1-1-1-3-2-1-2-1-2`.

## Reuse

`groupHomology.indIso` (Mathlib `GroupHomology/Shapiro.lean`),
`coinflationHomology` (`Deflation.lean`), `quotientToCoinvariantsIndCorLayerIso`
/ `corLayerCoinvCoeff` (`CoinvariantsIndCorLayer.lean`),
`groupHomologyIsoOfCompatiblePair` (`Foundations/HomologyGroupIso.lean`),
`corLayerEquiv` / `corLayerSubgroup` (`CorestrictionLimit.lean`).

-- blueprint.tex profinite-cohom:functor-limit (c)
-- (cross-quotient `groupHomology.indIso`/coinflation compatibility)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

section IndIsoCoinf

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) (n : ℕ)

-- `U.subgroupOf K` is normal in `K` because `U` is normal in `G`; needed for the
-- `K`-side coinflation `coinflationHomology C (U.subgroupOf K)` and the coefficient
-- `corLayerCoinvCoeff A U K = res (corLayerEquiv K U).symm (quotientToCoinvariants C _)`.
instance : (U.subgroupOf K).Normal := Subgroup.normal_subgroupOf

/-- The two restrictions cancel: for a group iso `e : H₁ ≃* H₂` and `X : Rep k H₂`,
`Rep.res e (Rep.res e.symm X) ≅ X`, realised by the identity linear map since
`e (e.symm h) = h`.  This is the compatible coefficient iso feeding
`groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) …` on the `K`-side path,
as `corLayerCoinvCoeff A U K = Rep.res (corLayerEquiv K U).symm.toMonoidHom X`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (corLayerEquiv relabel cancellation)
-- `@[implicit_reducible]`: transparent wrapper, `Rep.mkIso` of `LinearEquiv.refl`
-- (an identity iso relabel).
@[implicit_reducible]
noncomputable def resSymmResSelfIso {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (X : Rep k H₁) :
    Rep.res e.toMonoidHom (Rep.res e.symm.toMonoidHom X) ≅ X :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k X.V) <| by
    intro h
    refine LinearMap.ext (fun x => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]

/-- The compatible coefficient iso feeding `groupHomologyIsoOfCompatiblePair
(corLayerEquiv K U) …` on the `K`-side path: `Rep.res (corLayerEquiv K U)
(corLayerCoinvCoeff A U K) ≅ quotientToCoinvariants (Rep.res K.subtype A)
(U.subgroupOf K)`.  Its type mentions `corLayerCoinvCoeff` syntactically so the
compatible pair infers `B = corLayerCoinvCoeff` without unfolding. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (corLayerEquiv coefficient relabel)
-- `@[implicit_reducible]`: transparent wrapper, `resSymmResSelfIso` at `corLayerEquiv K U`
-- (an iso relabel).
@[implicit_reducible]
noncomputable def corLayerCoinvCompatIso :
    Rep.res (corLayerEquiv K U).toMonoidHom (corLayerCoinvCoeff A U K)
      ≅ quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K) :=
  resSymmResSelfIso (corLayerEquiv K U)
    (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))

-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation+relabel group map)
-- `autoImplicit false` prevents an spurious `[K.Normal]` from being auto-bound onto
-- the signature (the return type `corLayerSubgroup K U` otherwise triggers it).
set_option autoImplicit false in
/-- The composite group homomorphism `K →* corLayerSubgroup K U` underlying the
`K`-side coinflation-then-relabel: first project `K ↠ K ⧸ (U.subgroupOf K)`, then
relabel along `corLayerEquiv K U`.  Its post-composition with the subgroup
inclusion is the finite-layer map `restrictionQuotientMap K U ∘ mk' (U.subgroupOf K)`
(cf. `subtype_comp_corLayerEquiv`). -/
-- `@[implicit_reducible]`: transparent wrapper, the composite
-- `(corLayerEquiv K U).toMonoidHom.comp (mk' _)`.
@[implicit_reducible]
noncomputable def coinflationRelabelMap : K →* corLayerSubgroup K U :=
  (corLayerEquiv K U).toMonoidHom.comp (QuotientGroup.mk' (U.subgroupOf K))

/-- The coefficient morphism accompanying `coinflationRelabelMap`, obtained from
`map_comp` applied to the coinvariant projection `toCoinvariantsMkQ` (the coefficient
of the `K`-side coinflation) and `corLayerCoinvCompatIso.inv` (the coefficient of the
`corLayerEquiv` relabel): `Rep.res K.subtype A ⟶ Rep.res (coinflationRelabelMap U K)
(corLayerCoinvCoeff A U K)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation+relabel coefficient)
-- `@[implicit_reducible]`: transparent wrapper, the composite
-- `toCoinvariantsMkQ ≫ (resFunctor _).map _.inv`.
@[implicit_reducible]
noncomputable def coinflationRelabelCoeff :
    Rep.res K.subtype A ⟶ Rep.res (coinflationRelabelMap U K) (corLayerCoinvCoeff A U K) :=
  Rep.toCoinvariantsMkQ (Rep.res K.subtype A) (U.subgroupOf K)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (U.subgroupOf K))).map
        (corLayerCoinvCompatIso A U K).inv

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- The compatibility datum for the K-side coinflation coefficient morphism:
the composite `coinflationRelabelMap U K` post-composed with the subgroup inclusion
equals `(QuotientGroup.mk' U).comp K.subtype`. This is the compatibility hypothesis
required by `indChangeOfGroupMap`. Route: unfold coinflationRelabelMap, use
`subtype_comp_corLayerEquiv` then `mk'_comp_subtype_eq`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation coeff compatibility)
theorem coinflationRelabelMap_subtype_compat :
    (corLayerSubgroup K U).subtype.comp (coinflationRelabelMap U K)
      = (QuotientGroup.mk' U).comp K.subtype := by
  rw [coinflationRelabelMap, ← MonoidHom.comp_assoc, subtype_comp_corLayerEquiv,
    ← mk'_comp_subtype_eq]

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- The coefficient morphism `coinflationRelabelCoeff` is, on underlying elements, exactly
the `U∩K`-coinvariant projection `Coinvariants.mk`.  Its second constituent
`corLayerCoinvCompatIso.inv` is built from `LinearEquiv.refl` (see `resSymmResSelfIso`),
hence acts as the identity on underlying vectors; the first constituent
`toCoinvariantsMkQ` is the coinvariant projection. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation coeff on generators)
theorem coinflationRelabelCoeff_hom_apply (a : Rep.res K.subtype A) :
    (coinflationRelabelCoeff A U K).hom a
      = Representation.Coinvariants.mk
          ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) a :=
  rfl

-- deep defeq unfolding of the composite coinvariants map; re-measured: fails at the default
-- 512, passes at 600 (was 8000).
set_option maxRecDepth 1000 in
omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **The `K`-side coinflation coefficient-morphism identity.**  The coinvariant
projection of the induced representation `Rep.ind K.subtype (Rep.res K.subtype A)` over `U`,
transported through the cross-quotient base-change iso
`quotientToCoinvariantsIndCorLayerIso`, equals the cross-group Shapiro change-of-group
map `indChangeOfGroupMap` along `QuotientGroup.mk' U` and `coinflationRelabelMap U K`
with coefficient `coinflationRelabelCoeff A U K`.  Both sides agree on the induction
generators `⟦single g 1 ⊗ a⟧`: the LHS via
`quotientToCoinvariantsIndCorLayerIso_hom_mk`, the RHS via `indChangeOfGroupMap_hom_mk`,
the two matching because `coinflationRelabelCoeff` acts as `Coinvariants.mk` underlying
(`coinflationRelabelCoeff_hom_apply`).  Consumed by `-4-2-2` to feed
`indChangeOfGroup_chainNaturality` into the middle factor of
`coinflationRelabelNormalFormChainMap`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation coeff = Shapiro Psi)
theorem toCoinvariantsMkQ_quotientToCoinvariantsIndCorLayerIso_eq_indChangeOfGroupMap :
    Rep.toCoinvariantsMkQ (Rep.ind K.subtype (Rep.res K.subtype A)) U
        ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map
            (quotientToCoinvariantsIndCorLayerIso A U K).hom
      = indChangeOfGroupMap (S₁ := K) (S₂ := corLayerSubgroup K U)
          (A₁ := Rep.res K.subtype A) (A₂ := corLayerCoinvCoeff A U K)
          (QuotientGroup.mk' U) (coinflationRelabelMap U K)
          (coinflationRelabelMap_subtype_compat U K) (coinflationRelabelCoeff A U K) := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  refine Representation.IndV.hom_ext _ _ fun g => LinearMap.ext fun a => ?_
  change (quotientToCoinvariantsIndCorLayerIso A U K).hom.hom
        (Representation.Coinvariants.mk
          ((Rep.ind K.subtype (Rep.res K.subtype A)).ρ.comp U.subtype)
          (Representation.IndV.mk K.subtype (Rep.res K.subtype A).ρ g a))
      = indBaseChangeUnderlying (QuotientGroup.mk' U) (coinflationRelabelMap U K)
          (coinflationRelabelMap_subtype_compat U K) (coinflationRelabelCoeff A U K)
          (Representation.IndV.mk K.subtype (Rep.res K.subtype A).ρ g a)
  rw [quotientToCoinvariantsIndCorLayerIso_hom_mk, indBaseChangeUnderlying_indVmk,
    coinflationRelabelCoeff_hom_apply]

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **Collapse of the `K`-side coinflation-then-relabel into a single
`groupHomology.map`.**  The composite of `coinflationHomology` over
`U.subgroupOf K` with the `corLayerEquiv K U` compatible-pair relabel is the
ordinary group-homology functoriality map along the composite group map
`coinflationRelabelMap U K : K →* corLayerSubgroup K U`.  This is the first,
machine-checked step of transporting the `K`-side onto the corLayer normal form:
it removes the intermediate `Hₙ(K ⧸ U', quotientToCoinvariants C U')` and exhibits
the `K`-side as a single change-of-group map, which the normal-form mediation
(child task) then intertwines with the coinvariantsTensor presentations. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side coinflation+relabel collapse)
theorem coinflationRelabel_eq_map :
    coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom
      = groupHomology.map (coinflationRelabelMap U K) (coinflationRelabelCoeff A U K) n := by
  rw [coinflationHomology_eq, groupHomologyIsoOfCompatiblePair_hom]
  exact (groupHomology.map_comp _ _ _ _ n).symm

-- blueprint.tex profinite-cohom:functor-limit (c)
-- (mediating chain map `Φ` between the K-normal form and the corLayer-normal form)
/-- **The mediating chain map `Φ` for `coinflationRelabel_normalForm_mediation`.**

An explicit morphism of homological complexes between the two `coinvariantsTensor`
normal forms

* the K-normal form `((resFunctor K.subtype).mapProjectiveResolution
  (barResolution k G)).complex.coinvariantsTensorObj (Res A)` (ambient `G`), and
* the corLayer-normal form `((resFunctor (corLayerSubgroup K U).subtype)
  .mapProjectiveResolution (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj
  (corLayerCoinvCoeff A U K)` (ambient `G ⧸ U`).

Construction (the group-change analogue of `indIso_chainNaturality`, using the
*ambient*-change `chainsMap` along `QuotientGroup.mk' U` between the two Shapiro
induced coefficient objects rather than the coefficient-change `chainsMap` over a
fixed group): transport the coinflation-then-base-change `chainsMap
(QuotientGroup.mk' U) Ψ` on `inhomogeneousChains` of the induced objects onto the
two normal forms via `inhomogeneousChainsIso` and
`coinvariantsTensorResProjectiveResolutionIso` (Mathlib `GroupHomology/Shapiro.lean`).

Here the mediating coefficient morphism
`Ψ : ind K.subtype (Res A) ⟶ res (mk' U) (ind (corLayerSubgroup K U).subtype
(corLayerCoinvCoeff A U K))` is the `U`-coinvariants projection
`Rep.toCoinvariantsMkQ` of `ind K.subtype (Res A)` followed by the cross-quotient
base-change iso `quotientToCoinvariantsIndCorLayerIso A U K` (relabelling the
`U`-coinvariants of the induced object as the induction of `corLayerCoinvCoeff`).

Note on the task hint: the naive `chainsMap (coinflationRelabelMap U K)
(coinflationRelabelCoeff A U K)` is a *coefficient*-change map between
`inhomogeneousChains (Res A)` and `inhomogeneousChains (corLayerCoinvCoeff A U K)`
over the groups `K` / `corLayerSubgroup K U`, whose endpoints do not match the
endpoints of the two Shapiro bridges (which are the *induced* objects over the
ambient groups `G` / `G ⧸ U`).  The Shapiro bridge
`coinvariantsTensorResProjectiveResolutionIso` forces the ambient-group form used
here; that the resulting `Φ` mediates `groupHomology.map (coinflationRelabelMap …)
(coinflationRelabelCoeff …)` at the level of homology is exactly the content of
`indIso_coinflation_corLayer_compat` and is discharged in the sibling proof task. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (mediating chain map Φ)
noncomputable def coinflationRelabelNormalFormChainMap :
    (((Rep.resFunctor.{u} K.subtype).mapProjectiveResolution
          (barResolution k G)).complex.coinvariantsTensorObj (Rep.res K.subtype A))
      ⟶ (((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
          (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj
          (corLayerCoinvCoeff A U K)) :=
  (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
        (barResolution k G)).hom
    ≫ (groupHomology.inhomogeneousChainsIso
        (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).inv
    ≫ groupHomology.chainsMap (QuotientGroup.mk' U)
        (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U
          ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map
              (quotientToCoinvariantsIndCorLayerIso A U K).hom)
    ≫ (groupHomology.inhomogeneousChainsIso
        (Rep.ind.{_, _, _, u} (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K))).hom
    ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso (corLayerSubgroup K U)
        (corLayerCoinvCoeff A U K) (barResolution k (G ⧸ U))).inv

-- blueprint.tex profinite-cohom:functor-limit (c)
-- (G-side mediating chain map `Φ_G` between the ind source normal form and the
--  corLayer normal form)
/-- **The mediating chain map `Φ_G` for `coinflationIndBaseChange_normalForm_mediation`.**

The ambient-`G`(`G ⧸ U`) analogue of `coinflationRelabelNormalFormChainMap`.  It is a
morphism of homological complexes between

* the ind source normal form `(barResolution k G).complex.coinvariantsTensorObj
  (Rep.ind K.subtype (Res A))` (ambient `G`), the codomain of
  `(inhomogeneousChainsIso (Rep.ind K.subtype (Res A))).hom`, and
* the corLayer normal form `((resFunctor (corLayerSubgroup K U).subtype)
  .mapProjectiveResolution (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj
  (corLayerCoinvCoeff A U K)` (ambient `G ⧸ U`).

Construction: transport the coinflation-then-base-change coefficient chain map
`chainsMap (QuotientGroup.mk' U) Ψ` on inhomogeneous chains of the two induced objects
onto the two normal forms via `inhomogeneousChainsIso` and the Shapiro bridge
`coinvariantsTensorResProjectiveResolutionIso`.  The mediating coefficient morphism
`Ψ : ind K.subtype (Res A) ⟶ res (mk' U) (ind (corLayerSubgroup K U).subtype
(corLayerCoinvCoeff A U K))` is `toCoinvariantsMkQ (ind K.subtype (Res A)) U ≫
(resFunctor (mk' U)).map (quotientToCoinvariantsIndCorLayerIso A U K).hom`, identical to
the coefficient morphism of `coinflationRelabelNormalFormChainMap`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (G-side mediating chain map Φ_G)
-- The source is stated with `barComplex k G` (defeq to `(barResolution k G).complex`,
-- the form used in the mediation theorem) so that the leading
-- `(inhomogeneousChainsIso ·).inv` factor matches its domain syntactically; the
-- anonymous constructor in the mediation proof bridges the two by `rfl`.
noncomputable def coinflationIndBaseChangeNormalFormChainMap :
    ((barComplex k G).coinvariantsTensorObj
          (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)))
      ⟶ (((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
          (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj
          (corLayerCoinvCoeff A U K)) :=
  (groupHomology.inhomogeneousChainsIso
      (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).inv
    ≫ groupHomology.chainsMap (QuotientGroup.mk' U)
        (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U)
    ≫ groupHomology.chainsMap (MonoidHom.id (G ⧸ U))
        (quotientToCoinvariantsIndCorLayerIso A U K).hom
    ≫ (groupHomology.inhomogeneousChainsIso
        (Rep.ind.{_, _, _, u} (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K))).hom
    ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso (corLayerSubgroup K U)
        (corLayerCoinvCoeff A U K) (barResolution k (G ⧸ U))).inv

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (G-side coinflation(ind)+base-change+Shapiro `groupHomologyIso` mediation onto the
--  corLayer coinvariantsTensor normal form)
-- `respectTransparency false` is required: unfolding `Φ_G` exposes
-- `chainsMap (mk' U) (toCoinvariantsMkQ · U)`, whose coefficient's codomain
-- `toCoinvariants · U` is only defeq (not syntactically equal) to the expected
-- `res (mk' U) (quotientToCoinvariants · U)`, so `rw` motive typechecking at the
-- default `instances` transparency fails.
set_option backward.isDefEq.respectTransparency false in
/-- **`groupHomologyIso` mediation of the collapsed G-side change-of-group composite
onto the corLayer `coinvariantsTensor` normal form.**

This is the ambient-`G` (`G ⧸ U`) analogue of `coinflationRelabel_normalForm_mediation`.
The G-side composite of

* `coinflationHomology (Rep.ind K.subtype C) U n` (coinflate the induced object over `U`),
* `groupHomology.map (MonoidHom.id (G ⧸ U)) (quotientToCoinvariantsIndCorLayerIso A U K).hom n`
  (transport coefficients through the cross-quotient base-change iso), and
* `(groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n).hom`
  (Shapiro descent downstairs)

(`C := Rep.res K.subtype A`) is a map `Hₙ(G, Ind_K C) ⟶ Hₙ(corLayerSubgroup K U, B)`
with `B := corLayerCoinvCoeff A U K`.  This lemma transports that composite onto:

* the **source** normal form `(barResolution k G).complex.coinvariantsTensorObj
  (Rep.ind K.subtype C)` — the `Rep.ind K.subtype C` coinvariantsTensor over ambient
  `G`, i.e. the target of Shapiro's `coinvariantsTensorResProjectiveResolutionIso K C
  (barResolution k G)`, before Shapiro descends it to the corLayer form;
* the **same corLayer** normal form used by the K-side mediation,
  `((resFunctor (corLayerSubgroup K U).subtype).mapProjectiveResolution
  (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj B` over ambient `G ⧸ U`.

It states that the explicit mediating chain map
`coinflationIndBaseChangeNormalFormChainMap` (`Φ_G`), under `homologyMap`, conjugated
by the two `groupHomologyIso _ n _` identifications (`.inv` on both source and target
normal forms), intertwines the G-side composite.

Such a `Φ_G` exists because both normal-form complexes compute the respective group
homology via the projective-resolution comparison theorem, and the composite is
induced by the coinflation `chainsMap` along `QuotientGroup.mk' U` composed with the
base-change coefficient transport and the Shapiro bridge; the mediating chain map is a
comparison lift.  This is the group-change analogue, on the induced-object side, of
`indIso_homologyIsoNaturality` (HomologyRestrictionShapiroDesc.lean).  The explicit
construction of `Φ_G` (via `coinvariantsTensorResProjectiveResolutionIso`,
`inhomogeneousChainsIso`, `coinflationHomology_eq` on the first factor, and the
`indIso` hom-unfolding used in `indIso_naturality`) and the proof of the intertwining
are deferred to the sibling proof task.  Once discharged, together with the K-side
mediation this identifies both sides of `indIso_coinflation_corLayer_compat` on the
shared corLayer normal form. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (G-side normal-form mediation)
theorem coinflationIndBaseChange_normalForm_mediation :
      HomologicalComplex.homologyMap (coinflationIndBaseChangeNormalFormChainMap A U K) n
          ≫ (groupHomologyIso (corLayerCoinvCoeff A U K) n
              ((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
                (barResolution k (G ⧸ U)))).inv
        = (groupHomologyIso (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) n
              (barResolution k G)).inv
          ≫ coinflationHomology (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U n
          ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
              (quotientToCoinvariantsIndCorLayerIso A U K).hom n
          ≫ (groupHomology.indIso (corLayerSubgroup K U)
              (corLayerCoinvCoeff A U K) n).hom := by
  classical
  -- `(groupHomologyIso · n (barResolution k G)).inv` on the bar resolution collapses to
  -- `homologyMap (inhomogeneousChainsIso ·).inv n` (the `torIso` factors cancel).
  have crux : (groupHomologyIso (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) n
        (barResolution k G)).inv
      = HomologicalComplex.homologyMap
          (groupHomology.inhomogeneousChainsIso
            (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).inv n := by
    have h1 : (groupHomologyIso (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) n
          (barResolution k G)).hom
        = HomologicalComplex.homologyMap
            (groupHomology.inhomogeneousChainsIso
              (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom n := by
      simp only [groupHomologyIso, groupHomologyIsoTor, Iso.trans_hom, Iso.symm_hom,
        Category.assoc]
      rw [Iso.inv_hom_id, Category.comp_id, isoOfQuasiIsoAt_hom]; rfl
    rw [← cancel_epi (groupHomologyIso (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) n
        (barResolution k G)).hom, Iso.hom_inv_id, h1,
      ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id]
    exact (HomologicalComplex.homologyMap_id _ _).symm
  -- `(indIso _ n).hom` unfolds through the inhomogeneous-chains iso and Shapiro bridge.
  have hom_eq : (groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n).hom
      = HomologicalComplex.homologyMap
          ((groupHomology.inhomogeneousChainsIso
              (Rep.ind.{_, _, _, u} (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K))).hom
            ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso (corLayerSubgroup K U)
                (corLayerCoinvCoeff A U K) (barResolution k (G ⧸ U))).inv) n
        ≫ (groupHomologyIso (corLayerCoinvCoeff A U K) n
            ((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
              (barResolution k (G ⧸ U)))).inv := rfl
  -- Assemble: distribute `homologyMap` over the composite `Φ_G`, then identify each
  -- factor: `crux` for the leading chains iso, `coinflationHomology_eq` for the
  -- `mk' U` coefficient chains map, and `hom_eq` for the trailing Shapiro bridge.
  -- The middle `chainsMap (id) _` factor is definitionally `groupHomology.map (id) _`.
  rw [coinflationHomology_eq, coinflationIndBaseChangeNormalFormChainMap,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, crux, hom_eq]
  simp only [Category.assoc]

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (chain-level ambient-change square equating the G-side mediating chain map `Phi_G`
--  with the K-side `Phi_K` across the Shapiro comparison iso)
-- `respectTransparency false` is required (as in the G-side mediation): unfolding
-- `Phi_G` exposes `inhomogeneousChainsIso.inv` on `barComplex k G`, only *semireducibly*
-- defeq to the comparison iso's codomain `(barResolution k G).complex`, so the `rw`
-- motive typechecks only at relaxed transparency.
set_option backward.isDefEq.respectTransparency false in
-- maxRecDepth re-measured: fails at the default 512, passes at 600 (was 8000).
set_option maxRecDepth 1000 in
/-- **Chain-level ambient-change square: `Phi_K = comparison.hom ≫ Phi_G`.**

The K-side mediating chain map `coinflationRelabelNormalFormChainMap` (`Phi_K`) and
the G-side mediating chain map `coinflationIndBaseChangeNormalFormChainMap` (`Phi_G`)
agree after prepending Shapiro's comparison isomorphism
`coinvariantsTensorResProjectiveResolutionIso K (Res A) (barResolution k G)` (whose
`.hom` carries the K-normal form onto the `Ind_K (Res A)` normal form over ambient
`G`, which is exactly `Phi_G`'s domain).

Both composites share the leading Shapiro comparison and the trailing
`inhomogeneousChainsIso`/Shapiro-bridge factors; they differ only in the middle
coefficient-transport factor.  `Phi_K` uses the single `chainsMap` of the *composed*
coefficient morphism `toCoinvariantsMkQ ≫ (resFunctor (mk' U)).map
(quotientToCoinvariantsIndCorLayerIso A U K).hom` along `QuotientGroup.mk' U`, while
`Phi_G` splits it into `chainsMap (mk' U) (toCoinvariantsMkQ …)` followed by
`chainsMap (id (G ⧸ U)) (quotientToCoinvariantsIndCorLayerIso A U K).hom`.  These are
equal by the functoriality of `groupHomology.chainsMap`
(`groupHomology.chainsMap_comp`, since `(id (G ⧸ U)).comp (mk' U) = mk' U`).  This is
the lemma passed to homology in
`profinite-cohom-18-2-4-1-1-1-3-2-1-2-1-2-2` to discharge the `sorry` in
`indIso_coinflation_corLayer_compat`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Phi_K = comparison.hom ≫ Phi_G)
theorem coinflationRelabelNormalFormChainMap_eq_comp :
    coinflationRelabelNormalFormChainMap A U K
      = (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
            (barResolution k G)).hom
        ≫ coinflationIndBaseChangeNormalFormChainMap A U K := by
  -- The only genuine content: split the composed coefficient `chainsMap` along
  -- `mk' U` into `chainsMap (mk' U) _ ≫ chainsMap (id) _` by `chainsMap` functoriality.
  have key : groupHomology.chainsMap (QuotientGroup.mk' U)
        (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U
          ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map
              (quotientToCoinvariantsIndCorLayerIso A U K).hom)
      = groupHomology.chainsMap (QuotientGroup.mk' U)
          (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U)
        ≫ groupHomology.chainsMap (MonoidHom.id (G ⧸ U))
            (quotientToCoinvariantsIndCorLayerIso A U K).hom := by
    -- `chainsMap` functoriality on generators `single x a`, avoiding the expensive
    -- object-level base-change `whnf`: split the composed coefficient `chainsMap`
    -- along `mk' U` into `chainsMap (mk' U) _ ≫ chainsMap (id (G ⧸ U)) _`.
    ext i : 1
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
    change (groupHomology.chainsMap (QuotientGroup.mk' U)
          (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U
            ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map
                (quotientToCoinvariantsIndCorLayerIso A U K).hom)).f i (Finsupp.single x a)
      = (groupHomology.chainsMap (MonoidHom.id (G ⧸ U))
            (quotientToCoinvariantsIndCorLayerIso A U K).hom).f i
          ((groupHomology.chainsMap (QuotientGroup.mk' U)
            (Rep.toCoinvariantsMkQ (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) U)).f i
              (Finsupp.single x a))
    rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
      groupHomology.chainsMap_f_single]
    rfl
  rw [coinflationRelabelNormalFormChainMap, coinflationIndBaseChangeNormalFormChainMap, key]
  simp only [Category.assoc]

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Collapse of the K-side mediating chain map `Φ_K` to the cross-group res-based
normal-form chain map `D`.**

The explicit mediating chain map `coinflationRelabelNormalFormChainMap` (`Φ_K`) equals
the cross-group res-based normal-form chain map
`HomologyRestrictionShapiroDesc.D` along `QuotientGroup.mk' U`,
`coinflationRelabelMap U K` (with compatibility `coinflationRelabelMap_subtype_compat`)
and coefficient `coinflationRelabelCoeff A U K`.

Proof route (parent `-4-2` notes): unfold `Φ_K`, rewrite its composed coefficient
`chainsMap` via the coefficient identity
`toCoinvariantsMkQ_quotientToCoinvariantsIndCorLayerIso_eq_indChangeOfGroupMap` into
`groupHomology.chainsMap (mk' U) (indChangeOfGroupMap …)`, cancel the leading Shapiro
comparison `bK.hom` against a `bK.inv` split off from `D` (via
`Iso.cancel_iso_hom_left`, which pattern-matches on the already-typechecked composite
and never re-forms the `bK.hom ≫ inhomogeneousChainsIso.inv` boundary), then apply the
cross-group chain-naturality square `indChangeOfGroup_chainNaturality` and collapse the
`inhomogeneousChainsIso.inv ≫ .hom = 𝟙` factor. Consumed by parent `-4-2` (which takes
`homologyMap` of both sides). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Φ_K = D at chain level)
-- blueprint.tex foundations:shapiro (Prop 1.13) (cross-group res normal-form map D)
-- Long proof (51 lines, half of them comments), the three questions.  (1) Necessary?  The
-- tactic part is ~25 lines: unfold, cancel the Shapiro comparison, then a generator descent
-- (`hom_ext` → `inhomogeneousChains.ext` → `IndV.hom_ext` → `LinearMap.ext`); the comments
-- record why the whole-equation route (`exact nat`) times out.  (2) Lemma or construction?
-- The generator identity is already extracted (`indChangeOfGroup_chainNaturality_gen`, in the
-- Shapiro file); the remaining length is the `barComplex`/`(barResolution).complex` object
-- seam, a Mathlib-side spelling difference, not a construction of ours.  (3) Not circular: it
-- consumes only the chain-naturality generator lemma and the coefficient identity above.
theorem coinflationRelabelNormalFormChainMap_eq_D :
    coinflationRelabelNormalFormChainMap A U K
      = D (QuotientGroup.mk' U) (coinflationRelabelMap U K)
          (coinflationRelabelMap_subtype_compat U K) (coinflationRelabelCoeff A U K) := by
  classical
  rw [coinflationRelabelNormalFormChainMap,
    toCoinvariantsMkQ_quotientToCoinvariantsIndCorLayerIso_eq_indChangeOfGroupMap]
  -- Split a `bK.inv` off the target `D` so the leading Shapiro comparison can cancel.
  rw [← Iso.hom_inv_id_assoc
      (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
        (barResolution k G))
      (D (QuotientGroup.mk' U) (coinflationRelabelMap U K)
          (coinflationRelabelMap_subtype_compat U K) (coinflationRelabelCoeff A U K))]
  -- Cancel `bK.hom` (pure pattern match on the existing composite, no boundary re-check).
  rw [Iso.cancel_iso_hom_left]
  -- Remaining goal is in `barComplex`-land: apply the chain-naturality square and collapse.
  rw [Iso.inv_comp_eq]
  -- blueprint.tex foundations:shapiro (Prop 1.13)
  -- Consuming `nat` (`indChangeOfGroup_chainNaturality (mk' U) (coinflationRelabelMap U K) …`)
  -- as a *whole* equation is not viable: `inhomogeneousChainsIso` presents the seam vertices in
  -- `barComplex k G` form while `coinvariantsTensorResProjectiveResolutionIso.inv` carries the
  -- only-semireducibly-defeq `(barResolution k G).complex` form, so `exact nat`/`rw [nat]`/
  -- `simpa` all force the huge `Ind`/`coinvariantsTensor` boundary through `whnf` (deterministic
  -- timeout even at 12.8M) or fail the `instances`-transparency re-typecheck.  Instead we re-run
  -- the *generator* descent that `indChangeOfGroup_chainNaturality` itself uses: `hom_ext` →
  -- per-degree `inhomogeneousChains.ext` → `IndV.hom_ext` → `LinearMap.ext`, where each vertex
  -- `.X i` is a single free module and the `barComplex`/`(barResolution).complex` seam is
  -- trivial, closing on the (now public) generator lemma `crossIndHom_Df_gen`.  This never forms
  -- the whole composite, so the object seam never reaches `whnf`.
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f]
  refine groupHomology.inhomogeneousChains.ext
    (A := Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) (n := i)
    fun (g : Fin i → G) => ?_
  refine ModuleCat.hom_ext ?_
  refine Representation.IndV.hom_ext _ _ fun h => ?_
  refine LinearMap.ext fun a => ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, TensorProduct.mk_apply]
  rw [groupHomology.chainsMap_f_single]
  rw [indChangeOfGroupMap_hom_mk]
  -- The goal is now the *folded*-factor generator identity (the two comparison isos
  -- `inhomogeneousChainsIso.hom.f i` / `coinvariantsTensorResProjectiveResolutionIso.inv.f i`
  -- still applied to `Finsupp.single …`), exactly the statement of the Shapiro-file lemma
  -- `indChangeOfGroup_chainNaturality_gen`.  We do NOT unfold those factors here: downstream the
  -- `D.f i` codomain is presented in `(barResolution _).complex.coinvariantsTensorObj` object form,
  -- so unfolding `resIso_inv_f` to `barComplex` form leaves the surrounding `D.f i` application
  -- not type-correct at `instances` transparency and blocks/`whnf`-times-out any `rw`/`erw` on the
  -- residual `inhomogeneousChainsIso.hom.f i` factor.  `indChangeOfGroup_chainNaturality_gen`
  -- performs those unfolding rewrites in the Shapiro file's native (small `.X i`) object form and
  -- closes on `crossIndHom_Df_gen`; its folded statement then transports here by a plain `exact`
  -- (a generator identity has no `≫` intermediate object to disambiguate, so no `whnf` blowup),
  -- matching `chainsIso_hom_f_single'` via the ambient `[DecidableEq G] [DecidableEq (G ⧸ U)]`.
  exact indChangeOfGroup_chainNaturality_gen (QuotientGroup.mk' U) (coinflationRelabelMap U K)
    (coinflationRelabelMap_subtype_compat U K) (coinflationRelabelCoeff A U K) i h a g

-- blueprint.tex profinite-cohom:functor-limit (c) (Φ_K vs Φ_w on homology)
-- blueprint.tex foundations:shapiro (Prop 1.13)
/-- **Identification of the K-side induced-route witness `Φ_K` with the general-lemma
witness `Φ_w` at the level of `homologyMap`.**

The explicit mediating chain map `coinflationRelabelNormalFormChainMap` (`Φ_K`) and the
named change-of-group witness `changeOfGroupNormalFormWitness (coinflationRelabelMap U K)
(coinflationRelabelCoeff A U K) P_K P_cor` (`Φ_w`, from
`groupHomologyIso_changeOfGroup_naturality`, exposed as a `def` in
`HomologyRestrictionShapiroDesc.lean`) induce the *same* map on homology in every degree.

Proof (chain-level, NON-circular — no `groupHomologyIso` conjugation): first collapse
`Φ_K` to the res-based cross-group normal-form chain map `D` at chain level
(`coinflationRelabelNormalFormChainMap_eq_D`, via the cross-group chain-naturality square),
then identify `homologyMap D = homologyMap Φ_w`
(`homologyMap_D_eq_changeOfGroupNormalFormWitness`, via the chain-homotopy of the two
trivial-augmentation lifts).  Consumed by task `…-1-1-1-1-2` (`-2`) to discharge the
committed `coinflationRelabel_normalForm_mediation` sorry. -/
theorem coinflationRelabelNormalFormChainMap_homologyMap_eq :
    HomologicalComplex.homologyMap (coinflationRelabelNormalFormChainMap A U K) n
      = HomologicalComplex.homologyMap
          (changeOfGroupNormalFormWitness (coinflationRelabelMap U K)
            (coinflationRelabelCoeff A U K)
            ((Rep.resFunctor.{u} K.subtype).mapProjectiveResolution (barResolution k G))
            ((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
              (barResolution k (G ⧸ U)))) n := by
  rw [coinflationRelabelNormalFormChainMap_eq_D]
  exact homologyMap_D_eq_changeOfGroupNormalFormWitness (QuotientGroup.mk' U)
    (coinflationRelabelMap U K) (coinflationRelabelMap_subtype_compat U K)
    (coinflationRelabelCoeff A U K) n

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (K-side coinflation+relabel `groupHomologyIso` mediation onto coinvariantsTensor normal forms)
/-- **`groupHomologyIso` mediation of the collapsed K-side change-of-group map onto
the `coinvariantsTensor` normal forms.**

By `coinflationRelabel_eq_map`, the K-side coinflation-then-relabel is the single
change-of-group map `groupHomology.map (coinflationRelabelMap U K)
(coinflationRelabelCoeff A U K) n : Hₙ(K, Res A) ⟶ Hₙ(corLayerSubgroup K U, B)`
(`B := corLayerCoinvCoeff A U K`).  This lemma transports that map onto the two
`coinvariantsTensor` normal forms used by the chain-level ambient-change square
(`profinite-cohom-18-2-4-1-1-1-3-2-1-2-1-2`):

* the K-normal form `((resFunctor K.subtype).mapProjectiveResolution
  (barResolution k G)).complex.coinvariantsTensorObj (Res A)` over ambient `G`;
* the corLayer-normal form `((resFunctor (corLayerSubgroup K U).subtype)
  .mapProjectiveResolution (barResolution k (G ⧸ U))).complex.coinvariantsTensorObj B`
  over ambient `G ⧸ U`.

It states that the explicit mediating chain map `coinflationRelabelNormalFormChainMap`
(`Φ_K`), under `homologyMap`, conjugated by the two `groupHomologyIso _ n _`
identifications (`.inv` on both source and target normal forms), intertwines
`groupHomology.map (coinflationRelabelMap U K) (coinflationRelabelCoeff A U K) n`.

Proof (proof child `…-1-1-1-1-2`): `Φ_K` and the general change-of-group witness
`changeOfGroupNormalFormWitness (coinflationRelabelMap U K) (coinflationRelabelCoeff A U K) …`
(`Φ_w`) induce the *same* map on homology
(`coinflationRelabelNormalFormChainMap_homologyMap_eq`, a chain-level,
NON-circular identification via the cross-group chain-naturality square).
Rewriting through that identification reduces the goal to the named-witness
change-of-group naturality lemma `changeOfGroupNormalFormWitness_naturality`
(the group-change analogue of `indIso_homologyIsoNaturality`,
HomologyRestrictionShapiroDesc.lean). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (K-side normal-form mediation)
theorem coinflationRelabel_normalForm_mediation :
      HomologicalComplex.homologyMap (coinflationRelabelNormalFormChainMap A U K) n
          ≫ (groupHomologyIso (corLayerCoinvCoeff A U K) n
              ((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
                (barResolution k (G ⧸ U)))).inv
        = (groupHomologyIso (Rep.res K.subtype A) n
              ((Rep.resFunctor.{u} K.subtype).mapProjectiveResolution (barResolution k G))).inv
          ≫ groupHomology.map (coinflationRelabelMap U K) (coinflationRelabelCoeff A U K) n := by
  -- Identify `homologyMap Φ_K` with `homologyMap Φ_w` (chain-level, non-circular),
  -- then apply the named-witness change-of-group naturality lemma.
  rw [coinflationRelabelNormalFormChainMap_homologyMap_eq]
  exact changeOfGroupNormalFormWitness_naturality (coinflationRelabelMap U K)
    (coinflationRelabelCoeff A U K) n
    ((Rep.resFunctor.{u} K.subtype).mapProjectiveResolution (barResolution k G))
    ((Rep.resFunctor.{u} (corLayerSubgroup K U).subtype).mapProjectiveResolution
      (barResolution k (G ⧸ U)))

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (Shapiro `indIso` vs coinflation, cross-quotient `G` vs `G/U`)
-- The large `Ind`/coinvariants coefficient objects make the statement's (co)domain
-- defeq checks (a `whnf`/`isDefEq` on the `Ind` coefficient objects, cf. the errors
-- at the `have homInd`/`homK` steps) genuinely exceed the default budget.
-- MEASURED (`#count_heartbeats in`): 424323 heartbeats -- genuine statement-size cost,
-- not a divergent loop (stable across budgets), so a documented bump is legitimate.
-- This is a Shapiro/coinflation defeq, not a cup degree-cast/seam pattern, so the
-- TRANSPORT-API `tateDegCast`/seam operations do not apply. Re-measured after the
-- `Rep.{u}` pin of `indUnitCoeff`: #count_heartbeats 333641; fails at 300000, passes at
-- 350000 (was 800000).
set_option maxHeartbeats 400000 in
-- Heartbeat budget: measured cost and reason in the comment block above.
set_option backward.isDefEq.respectTransparency false in
/-- **Cross-quotient compatibility of Shapiro's `groupHomology.indIso` with
coinflation across `QuotientGroup.mk' U : G → G ⧸ U`.**

Both composites go `Hₙ(G, Ind_K C) → Hₙ(corLayerSubgroup K U, corLayerCoinvCoeff A U K)`
with `C = Rep.res K.subtype A`:

* LHS — coinflate over `U`, transport coefficients through the base-change iso
  `quotientToCoinvariantsIndCorLayerIso A U K`, then Shapiro downstairs;
* RHS — Shapiro upstairs (for `K`), coinflate over `U.subgroupOf K`, then relabel
  the group along `corLayerEquiv K U`.

Getting the (co)domains and coefficient transports to typecheck is the
deliverable; the mathematical proof is deferred. -/
-- Long proof (49 lines, a third comments), the three questions.  (1) Necessary?  Yes: it
-- assembles four independently proven squares (two normal-form mediations, the chain-level
-- ambient-change square, the K-side collapse) and needs the two `groupHomologyIso`
-- unfoldings `homInd`/`homK` and the chain-level cancellation `key` as glue.  (2) Lemma or
-- construction?  The mathematical content already lives in the extracted lemmas above; `homInd`
-- duplicates the `crux.h1` step of `coinflationIndBaseChange_normalForm_mediation` and could be
-- shared, but it is 4 lines and stated on a different object.  (3) Not circular: every input
-- is proved above without this theorem.
theorem indIso_coinflation_corLayer_compat :
    coinflationHomology (Rep.ind K.subtype (Rep.res K.subtype A)) U n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
            (quotientToCoinvariantsIndCorLayerIso A U K).hom n
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
            (corLayerCoinvCoeff A U K) n).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) n).hom
        ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom := by
  classical
  -- `(groupHomologyIso · n (barResolution k G)).hom` on the induced object collapses
  -- to `homologyMap (inhomogeneousChainsIso ·).hom n` (the `torIso` factors cancel).
  have homInd :
      (groupHomologyIso (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A)) n
          (barResolution k G)).hom
        = HomologicalComplex.homologyMap
            (groupHomology.inhomogeneousChainsIso
              (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom n := by
    simp only [groupHomologyIso, groupHomologyIsoTor, Iso.trans_hom, Iso.symm_hom,
      Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, isoOfQuasiIsoAt_hom]; rfl
  -- `(indIso K C n).hom` unfolds through the inhomogeneous-chains iso and Shapiro bridge
  -- (the ambient-`G` analogue of the `hom_eq` step in the G-side mediation).
  have homK :
      (groupHomology.indIso K (Rep.res K.subtype A) n).hom
        = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso
                (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso K
                  (Rep.res K.subtype A) (barResolution k G)).inv) n
          ≫ (groupHomologyIso (Rep.res K.subtype A) n
              ((Rep.resFunctor.{u} K.subtype).mapProjectiveResolution (barResolution k G))).inv :=
    rfl
  -- Chain-level cancellation: prepending the K-side chains-iso/comparison-inverse factor
  -- to `Φ_K = comparison.hom ≫ Φ_G` collapses (via `comparison.inv ≫ comparison.hom = 𝟙`)
  -- onto the induced-object chains iso followed by `Φ_G`.
  have key :
      ((groupHomology.inhomogeneousChainsIso
            (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom
          ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso K
              (Rep.res K.subtype A) (barResolution k G)).inv)
        ≫ coinflationRelabelNormalFormChainMap A U K
      = (groupHomology.inhomogeneousChainsIso
            (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom
          ≫ coinflationIndBaseChangeNormalFormChainMap A U K := by
    rw [coinflationRelabelNormalFormChainMap_eq_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Collapse the K-side coinflation-then-relabel into the single change-of-group map,
  -- unfold `(indIso K C n).hom`, feed in the K-side normal-form mediation
  -- (`I_ResA.inv ≫ map = homologyMap Φ_K ≫ I_cor.inv`), collapse the two `homologyMap`
  -- factors with `key`, split off `homologyMap Φ_G`, identify the induced-object chains
  -- iso with `I_ind.hom` (`homInd`), and finally apply the G-side normal-form mediation.
  rw [coinflationRelabel_eq_map, homK, Category.assoc,
    ← coinflationRelabel_normalForm_mediation A U K n,
    ← HomologicalComplex.homologyMap_comp_assoc, key,
    HomologicalComplex.homologyMap_comp, ← homInd, Category.assoc,
    coinflationIndBaseChange_normalForm_mediation A U K n,
    Iso.hom_inv_id_assoc]

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- The sealed statement below re-elaborates its (co)domain over the sealed core
-- `corLayerIndCoeff A K`; the proof is a single `exact` over the already-proven raw
-- `indIso_coinflation_corLayer_compat`, so the ~424k proof cost is NOT re-run here — the
-- only cost is elaborating the folded statement's `map(id)` seam once.
-- MEASURED (`#count_heartbeats in`, after the `Rep.{u}` pin of `indUnitCoeff`): 218473
-- heartbeats; fails at 210000, passes at 250000 (was 400000).
-- Not a cup degree-cast/seam pattern, so the TRANSPORT-API operations do not apply.
-- Its `maxHeartbeats 300000` (218473 measured) is gone since the `Rep.{u}` pin of
-- `corLayerIndCoeff` (CoinvariantsIndCorLayer.lean): the cost was a postponed `max ?v u =?= u`.
/-- **Sealed-carrier form of `indIso_coinflation_corLayer_compat`.**  Identical statement,
but the coinflation coefficient and the base-change iso are named through the sealed core
`corLayerIndCoeff A K` (via `coinflationHomology (corLayerIndCoeff A K) U n` and
`quotientToCoinvariantsIndCorLayerIsoSealed`) instead of the raw `Rep.ind K.subtype …`.

The sealed statement's `≫` seams match *syntactically* (both the coinflation codomain and
the base-change iso domain read
`groupHomology (quotientToCoinvariants (corLayerIndCoeff A K) U) n`),
so a consumer that marks `corLayerIndCoeff` `local irreducible` can `rw` past the
coinflation slide without the `Rep.res(id)(Ind)` / `functor.obj(Ind)` whnf reconciliation
that blows past 800000.  The proof discharges to the raw lemma by a single delta-unfold of
`corLayerIndCoeff` (cheap: the two statements differ only by that substitution, so no seam
reconciliation is performed here — the expensive ~424k proof lives entirely in the raw
lemma and is **not** re-run). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier coinflation–Shapiro compat)
theorem indIso_coinflation_corLayer_compat_sealed :
    coinflationHomology (corLayerIndCoeff A K) U n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
            (quotientToCoinvariantsIndCorLayerIsoSealed A U K).hom n
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
            (corLayerCoinvCoeff A U K) n).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) n).hom
        ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom :=
  indIso_coinflation_corLayer_compat A U K n

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- The proof is `rw [groupHomology.functor_map]; exact …_sealed`, so the raw ~424k proof is not
-- re-run.  Its former `maxHeartbeats 600000` (statement elaboration, 444668 measured) is gone
-- since the `Rep.{u}` pin of `corLayerIndCoeff` (CoinvariantsIndCorLayer.lean): the cost was a
-- postponed `max ?v u =?= u` (green at 200000).  That marker also declared the seam, which
-- stays: the `exact` reconciles functor-form and map-form carriers through one delta of the
-- deliberate seal `corLayerIndCoeff` (verdict api-lemma), so it is declared here instead.
set_option backward.isDefEq.respectTransparency false in
/-- **Functor-form of the sealed coinflation–Shapiro compatibility.**  The second factor is
phrased through `(groupHomology.functor k (G ⧸ U) n).map` (matching the
`transportTailPrefix` / Mackey-coinvariants-side normal form) rather than
`groupHomology.map (MonoidHom.id (G ⧸ U)) … n`, and both the coinflation coefficient and
the base-change iso are named through the sealed core `corLayerIndCoeff A K`.

Crucially, *stating* this functor-form square with **raw** `Rep.ind K.subtype …` carriers
times out at whnf/isDefEq 800000 at the `coinflationHomology(Ind) ≫ (functor).map(J)`
composition seam (measured by the parent task).  With the sealed carrier the seam reads
`groupHomology (quotientToCoinvariants (corLayerIndCoeff A K) U) n` on both sides
*syntactically*, so no induced-object whnf reconciliation is triggered and the statement
elaborates cheaply; the equality then reduces to the map-form sealed lemma by
`groupHomology.functor_map`.  This is the functor↔map bridge input the Mackey-coinvariants
reroute (`…-3-2-2-2-1`) consumes. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (functor-form sealed coinflation–Shapiro compat)
theorem indIso_coinflation_corLayer_compat_functorForm_sealed :
    coinflationHomology (corLayerIndCoeff A K) U n
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            (quotientToCoinvariantsIndCorLayerIsoSealed A U K).hom
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
            (corLayerCoinvCoeff A U K) n).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) n).hom
        ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom := by
  rw [groupHomology.functor_map]
  exact indIso_coinflation_corLayer_compat_sealed A U K n

/-- **Sealed-carrier form of Shapiro's `groupHomology.indIso`** for
`corLayerSubgroup K U` and coefficient `corLayerCoinvCoeff A U K`.  Its *stated*
domain names the sealed Shapiro core `corLayerShapiroCoeff A U K` (definitionally
the raw `Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K)`, one
delta).  With both the base-change iso codomain
(`quotientToCoinvariantsIndCorLayerShapiroIsoSealed`) and this iso's domain named
through the same sealed core, the reassociation seam
`(functor).map J.hom ≫ indIso.hom` reconciles
`(functor).obj (corLayerShapiroCoeff …)` with `groupHomology (corLayerShapiroCoeff …) n`
as a single cheap `functor`-projection delta, with no whnf of the induced body. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier Shapiro indIso)
@[implicit_reducible]
noncomputable def indIsoShapiroSealed :
    groupHomology (corLayerShapiroCoeff A U K) n
      ≅ groupHomology (corLayerCoinvCoeff A U K) n :=
  groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n

omit [DecidableEq (G ⧸ U)] in
omit [DecidableEq G] in
/-- The sealed-carrier Shapiro iso equals the raw one by `rfl`. -/
theorem indIsoShapiroSealed_eq :
    indIsoShapiroSealed A U K n
      = groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n :=
  rfl

/-- **Sealed-carrier form of the K-level `groupHomology.indIso`** for the subgroup `K`
and coefficient `Rep.res K.subtype A`.  Its *stated* domain names the sealed core
`corLayerIndCoeff A K` (definitionally the raw `Rep.ind K.subtype (Rep.res K.subtype A)`,
one delta).  This is the K-level analogue of `indIsoShapiroSealed`: with the domain named
through the sealed core, the RHS seam `map(id) φ ≫ indIsoKSealed` reconciles
`groupHomology (corLayerIndCoeff A K) n` on both sides as a single cheap delta, with no
whnf of the induced body.  Introduced *before* the `local irreducible` attribute so the
def unfolds `corLayerIndCoeff` once (its body's type reads the raw induced object). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed-carrier K-level indIso)
@[implicit_reducible]
noncomputable def indIsoKSealed :
    groupHomology (corLayerIndCoeff A K) n
      ≅ groupHomology (Rep.res K.subtype A) n :=
  groupHomology.indIso K (Rep.res K.subtype A) n

omit [DecidableEq G] in
/-- The sealed-carrier K-level indIso equals the raw one by `rfl`. -/
theorem indIsoKSealed_eq :
    indIsoKSealed A K n = groupHomology.indIso K (Rep.res K.subtype A) n :=
  rfl

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- Restating the functor-form compat with the Shapiro-sealed carriers still elaborates
-- the `coinflationHomology(core) ≫ (functor).map(Jsealed) ≫ indIsoShapiroSealed` chain;
-- every seam is syntactically sealed, so the induced body is never whnf-expanded and the
-- proof discharges to `..._functorForm_sealed` by cheap wrapper deltas (Shapiro iso ↔
-- sealed iso, `indIsoShapiroSealed` ↔ raw `indIso`).  Measured (after the `Rep.{u}` pin
-- of `indUnitCoeff`): #count_heartbeats 438915; fails at 400000, passes at 500000 (was
-- 800000).  Not a cup degree-cast/seam pattern, so the TRANSPORT-API operations do not apply.
-- Its `maxHeartbeats 600000` is gone since the `Rep.{u}` pin of `corLayerIndCoeff`
-- (CoinvariantsIndCorLayer.lean): the cost was a postponed `max ?v u =?= u` (green at 200000).
/-- **Shapiro-carrier functor-form of the sealed coinflation–Shapiro compatibility.**
Identical to `indIso_coinflation_corLayer_compat_functorForm_sealed`, but the
base-change iso is `quotientToCoinvariantsIndCorLayerShapiroIsoSealed` (codomain the
sealed Shapiro core `corLayerShapiroCoeff A U K`) and Shapiro's `indIso` is the
sealed `indIsoShapiroSealed` (domain the same sealed core).  With both named through
the sealed core the `(functor).map J.hom ≫ indIso.hom` seam is a single cheap
`functor`-projection delta, so the consumer bridge can traverse the reassociation
without whnf-expanding the induced representation. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro-carrier functor-form sealed compat)
theorem indIso_coinflation_corLayer_compat_functorForm_sealed2 :
    coinflationHomology (corLayerIndCoeff A K) U n
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom
        ≫ (indIsoShapiroSealed A U K n).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) n).hom
        ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom :=
  indIso_coinflation_corLayer_compat_functorForm_sealed A U K n

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- Discharging to `..._sealed2` reconciles the RHS's leading `(indIsoKSealed A K n).hom`
-- (domain named `corLayerIndCoeff A K`) with the raw `(indIso K …).hom` (domain the raw
-- `Rep.ind …`) by one delta-unfold of the still-reducible `corLayerIndCoeff`; that whnf
-- exceeds the 200000 default.  Measured (after the `Rep.{u}` pin of `indUnitCoeff`):
-- #count_heartbeats 435940; fails at 400000, passes at 500000 (was 800000).
-- Not a cup degree-cast/seam pattern, so the TRANSPORT-API operations do not apply.
-- Its `maxHeartbeats 600000` is gone since the `Rep.{u}` pin of `corLayerIndCoeff`
-- (CoinvariantsIndCorLayer.lean): the cost was a postponed `max ?v u =?= u` (green at 200000).
/-- **Shapiro-carrier functor-form sealed compat, with the RHS's leading K-level Shapiro
`indIso` named through the sealed core.**  Identical to
`indIso_coinflation_corLayer_compat_functorForm_sealed2`, but the RHS's leading
`(groupHomology.indIso K …).hom` is replaced by `(indIsoKSealed A K n).hom` (its domain
names `corLayerIndCoeff A K`).  This is the K-level analogue of the base-change/Shapiro
sealing already performed on the LHS; it lets the seam lemma below produce a fully
sealed-named RHS.  The two statements differ only by the `indIsoKSealed` wrapper delta,
so the proof is a single `exact`; stated *before* the `local irreducible` attribute so
that delta is available. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (Shapiro-carrier functor-form sealed compat, sealed K-indIso)
theorem indIso_coinflation_corLayer_compat_functorForm_sealed3 :
    coinflationHomology (corLayerIndCoeff A K) U n
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom
        ≫ (indIsoShapiroSealed A U K n).hom
      = (indIsoKSealed A K n).hom
        ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) n).hom :=
  indIso_coinflation_corLayer_compat_functorForm_sealed2 A U K n

omit [DecidableEq (G ⧸ U)] in
-- Forming the LEFT-grouped LHS `(coinf ≫ (functor).map(Jsealed)) ≫ indIsoShapiroSealed`
-- is the only expensive step: it elaborates the `(functor).obj(corLayerShapiroCoeff) =?=
-- groupHomology(corLayerShapiroCoeff) n` seam.  Sealing BOTH cores `local irreducible`
-- (ELABORATION.md technique 4) is what keeps this cheap: `(functor).obj X` unfolds to
-- `groupHomology X n` for any `X` without touching the sealed body, so both the middle seam
-- (`coinflationHomology(corLayerIndCoeff) ≫ (functor).map J`) and the Shapiro seam
-- (`(functor).map J ≫ indIsoShapiroSealed`) match syntactically with no induced-object whnf.
-- The two sealed carriers must be introduced (their defs unfold the core once) BEFORE this
-- attribute; hence `indIsoShapiroSealed` / `..._functorForm_sealed2` are stated above.
-- (The seal is applied per declaration with `attribute … in`, not section-wide.)
attribute [local irreducible] corLayerShapiroCoeff corLayerIndCoeff in
omit [DecidableEq G] in
/-- **Reassociation bridge across the sealed Shapiro seam.**  Pure `Category.assoc`
for `coinflationHomology (corLayerIndCoeff A K) U n`, the functor-form base-change
factor `(functor).map (quotientToCoinvariantsIndCorLayerShapiroIsoSealed).hom`, and
the sealed Shapiro iso `indIsoShapiroSealed`.  The mathematical content is trivial;
the value of proving it *here*, in the native Shapiro context with the sealed core
carriers, is that forming the left-grouped LHS — which the consumer bridge cannot
form on the raw carriers without whnf-exploding the induced representation past
800000 heartbeats — is cheap once every seam is syntactically sealed. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (sealed Shapiro-seam reassociation bridge)
theorem coinflation_functorMap_indIsoShapiro_assoc :
    (coinflationHomology (corLayerIndCoeff A K) U n
          ≫ (groupHomology.functor k (G ⧸ U) n).map
              (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom)
        ≫ (indIsoShapiroSealed A U K n).hom
      = coinflationHomology (corLayerIndCoeff A K) U n
          ≫ (groupHomology.functor k (G ⧸ U) n).map
              (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom
          ≫ (indIsoShapiroSealed A U K n).hom :=
  Category.assoc _ _ _

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
open scoped Classical in
-- Forming the left-grouped LHS on the sealed carriers (see the comment block above
-- `coinflation_functorMap_indIsoShapiro_assoc`) elaborates every `≫` seam once; with both
-- cores sealed this fits the default heartbeat budget.
attribute [local irreducible] corLayerShapiroCoeff corLayerIndCoeff in
/-- **Both-cores-sealed slide/compat seam lemma.**  With BOTH cores
`corLayerShapiroCoeff` and `corLayerIndCoeff` sealed `local irreducible`, every carrier
in this square is named through a sealed core, so forming the expensive LEFT-grouped LHS
`(map ≫ coinf ≫ (functor).map J) ≫ indIsoShapiroSealed` — which the consumer bridge cannot
form on the raw carriers without whnf-exploding the induced representation past 800000
heartbeats — is cheap here: each `≫` seam is a syntactic sealed-core match, and the whole
equality is a pure reassociation (`Category.assoc`) followed by the Shapiro-seam
reassociation bridge and the K-level-sealed functor-form compat.

The left prefix `groupHomology.map (MonoidHom.id G) φ n` is generic over *any* coefficient
morphism `φ : A ⟶ corLayerIndCoeff A K`: its codomain reads `groupHomology (corLayerIndCoeff
A K) n` syntactically (φ's codomain literally names the sealed core), so it composes with
the sealed middle carriers without triggering the induced-object whnf.  The consumer
instantiates `φ := indUnitCoeffSealed A K` (which lives in the downstream bridge module and
cannot be imported here); with the cores reducible in the bridge, its final `exact`
reconciles the raw goal carriers with these sealed ones by one wrapper delta each. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (both-cores-sealed slide/compat seam)
theorem coinflation_slide_compat_seam_shapiro (φ : A ⟶ corLayerIndCoeff A K) :
    (groupHomology.map (MonoidHom.id G) φ n
        ≫ coinflationHomology (corLayerIndCoeff A K) U n
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom)
      ≫ (indIsoShapiroSealed A U K n).hom
      = groupHomology.map (MonoidHom.id G) φ n
          ≫ (indIsoKSealed A K n).hom
          ≫ coinflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (corLayerCoinvCompatIso A U K) n).hom :=
  (Category.assoc _ _ _).trans
    (groupHomology.map (MonoidHom.id G) φ n ≫=
      ((coinflation_functorMap_indIsoShapiro_assoc A U K n).trans
        (indIso_coinflation_corLayer_compat_functorForm_sealed3 A U K n)))

end IndIsoCoinf

end ContinuousCohomology
