/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc


/-!
# Base-degree (`n = 0`) value of Mathlib's `groupHomology.indIso` on coinvariants

This module is the *pure Mathlib-object substrate* for the Shapiro base-degree
read-off used by `profinite-cohom-18-2-4-1-1-1-3-2-1-2-2-2-1-1-1-3-2-2-1-2-1-2-1-2`
(FACTOR-2 base-degree; read its `notes:`): no `homologyRes`, no adjunction unit,
no CFT double-coset context — just the base-degree value of Shapiro's
group-homology isomorphism.

For a group `G`, a subgroup `S ≤ G` and `A' : Rep k S`, Mathlib defines
Shapiro's iso (`Mathlib/RepresentationTheory/Homological/GroupHomology/Shapiro.lean`)

    groupHomology.indIso S A' n :
      groupHomology (Rep.ind S.subtype A') n ≅ groupHomology A' n
    = homologyFunctor.mapIso
        (inhomogeneousChainsIso (ind S.subtype A') ≪≫
          (coinvariantsTensorResProjectiveResolutionIso S A' (barResolution k G)).symm)
      ≪≫ (groupHomologyIso A' n
            ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G))).symm.

At `n = 0` this collapses to the degree-`0` component of the module-level
coordinate read-off `Rep.coinvariantsTensorIndIso`, which sends
`⟦IndV.mk h x⟧ ⊗ y ↦ ⟦x ⊗ B.ρ h y⟧` (`coinvariantsTensorIndHom_mk_tmul_indVMk`).
Since the degree-`0` bar term augments to the trivial coefficient `k`, the
resolution coordinate `y` is discarded and Shapiro reads off the genuine
`S`-coinvariants coordinate of the induced class.

## Main definitions / results

* `ContinuousCohomology.indCoinvReadoff S A'` : the genuine base-degree
  coordinate read-off `(Ind_S^G A')_V → A'`-coinvariants, sending
  `⟦IndV.mk g a⟧ ↦ ⟦a⟧` (`indCoinvReadoff_indVMk`).  This is the base value of
  the double-coset/transfer sum — never a Rep-level collapse: the `g`-coordinate
  is discarded precisely because the degree-`0` resolution term augments to `k`,
  which is exactly what Shapiro does at base degree.
* `groupHomology.indIso_hom_zero_eq_chainMap_comp` : the `n = 0` definitional
  normal form of `(groupHomology.indIso S A' 0).hom` (analogue at `n = 0` of the
  degree-`1` `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv`).

## Reuse

`groupHomology.indIso` / `coinvariantsTensorResProjectiveResolutionIso`
(Mathlib `GroupHomology/Shapiro.lean`), `Rep.coinvariantsTensorIndIso` /
`coinvariantsTensorIndHom_mk_tmul_indVMk` / `Rep.ind` / `IndV.mk`
(Mathlib `RepresentationTheory/Induced.lean`), `groupHomology.H0Iso`
(Mathlib `GroupHomology/LowDegree.lean`), `groupHomologyIso` / `barResolution`
(Mathlib `GroupHomology/Basic.lean`).

-- blueprint.tex foundations:shapiro (Prop 1.13); profinite-cohom:functor-limit (b)
-/

@[expose] public section

open CategoryTheory Rep Representation Finsupp TensorProduct

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (A' : Rep.{u} k S)

/-- The augmentation `k[G] → k`, `single g r ↦ r`. -/
-- BUMP (B.1): `k[G]` is no longer `G →₀ k`; precompose with `MonoidAlgebra.coeffLinearEquiv`.
noncomputable abbrev augMap : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.linearCombination k (fun _ : G => (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [Group G] in
@[simp]
lemma augMap_single (g : G) (r : k) : augMap (MonoidAlgebra.single g r) = r := by
  simp only [augMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The underlying `k`-linear map `k[G] ⊗ A' → (A')-coinvariants` used to build the
base-degree Shapiro read-off: `single g r ⊗ a ↦ r • ⟦a⟧`. -/
-- `@[implicit_reducible]`: transparent wrapper, a composite of three known linear maps.
@[implicit_reducible]
noncomputable def indCoinvReadoffUnderlying :
    TensorProduct k (MonoidAlgebra k G) A'.V →ₗ[k] Representation.Coinvariants A'.ρ :=
  (Representation.Coinvariants.mk A'.ρ)
    ∘ₗ (TensorProduct.lid k A'.V).toLinearMap
    ∘ₗ (augMap (k := k) (G := G)).rTensor A'.V

@[simp]
lemma indCoinvReadoffUnderlying_single_tmul (g : G) (r : k) (a : A'.V) :
    indCoinvReadoffUnderlying S A' (MonoidAlgebra.single g r ⊗ₜ[k] a)
      = r • Representation.Coinvariants.mk A'.ρ a := by
  simp [indCoinvReadoffUnderlying]

/-- **Base-degree Shapiro coordinate read-off.**
`(Ind_S^G A')_V → (A')`-coinvariants, sending `⟦IndV.mk g a⟧ ↦ ⟦a⟧`.
This is the genuine transversal coordinate read-off (base value of the
Shapiro/double-coset sum): the group coordinate `g` is discarded because the
degree-`0` resolution term augments to the trivial coefficient `k`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
-- `@[implicit_reducible]`: transparent wrapper, `Coinvariants.lift` of the map above.
@[implicit_reducible]
noncomputable def indCoinvReadoff :
    (Rep.ind S.subtype A').V →ₗ[k] Representation.Coinvariants A'.ρ :=
  Representation.Coinvariants.lift _ (indCoinvReadoffUnderlying S A') <| by
    intro s
    apply TensorProduct.ext'
    intro v a
    refine MonoidAlgebra.induction_linear v ?_ ?_ ?_
    · simp
    · intro y z hy hz
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.add_tmul,
        map_add] at hy hz ⊢
      rw [hy, hz]
    · intro g r
      -- `(leftRegular k G).comp S.subtype` acts on `k[G]` by `ofMulAction` at `φ s`,
      -- i.e. `single g r ↦ single (φ s * g) r`; the augmentation discards the shift.
      simp [Representation.tprod, Representation.ofMulAction_single,
        indCoinvReadoffUnderlying]

@[simp]
lemma indCoinvReadoff_indVMk (g : G) (a : A'.V) :
    indCoinvReadoff S A' (Representation.IndV.mk S.subtype A'.ρ g a)
      = Representation.Coinvariants.mk A'.ρ a := by
  simp [indCoinvReadoff, Representation.IndV.mk, indCoinvReadoffUnderlying]

open scoped Classical in
/-- **`indIso` degree-`0` in chain-level normal form (definitional, general form).**

Analogue at `n = 0` of the degree-`1` normal form
`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv`
(`HomologyRestrictionShapiroIndIsoBarPresentationDegOne.lean`): by definition of
`groupHomology.indIso`, its `.hom` at degree `0` is the degree-`0` chain-level
Shapiro map followed by the inverse of the restricted-bar `groupHomologyIso`
presentation.  The `Rep.ind.{_,_,_,u}` / `Rep.resFunctor.{u}` annotations match
Mathlib's own, keeping the definitional check cheap.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem groupHomology.indIso_hom_zero_eq_chainMap_comp
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) :
    (groupHomology.indIso S C 0).hom
      = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                  (Rep.barResolution k G)).inv) 0
        ≫ (groupHomologyIso C 0
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (Rep.barResolution k G))).inv :=
  rfl

-- The **base-degree (`n = 0`) value of `groupHomology.indIso` on coinvariants**,
-- `indIso_zero_coinv_readoff`, is *stated* in the downstream sibling module
-- `CFT/ProfiniteCohomology/IndIsoBaseDegreeCyclesReadoff.lean` with its proof still
-- *deferred* via `sorry -- proof: <task-id>` (the residual route-A homology glue).
-- It was moved there to break an import cycle: it needs the cycles-level Shapiro
-- read-off `indShapiroCyclesReadoff` and the homology-side resolution glue
-- `TateCohomology.homologyπ_comp_groupHomologyIso_inv_H0Iso`, both of which import
-- this module, so the theorem cannot live here.

end ContinuousCohomology
