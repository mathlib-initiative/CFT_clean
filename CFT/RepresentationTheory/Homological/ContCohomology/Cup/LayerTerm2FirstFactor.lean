/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumnDeltaNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProjectionNaturality


/-!
# Term2 first-factor reconciliation for the divisible-neg layer assembly
(`profinite-cup-10-5-3-4-2`)

Reconciliation lemma **(R1)** for the mixed-regime layer→profinite final assembly
`profiniteCup_compat_evalDelta_divisible_neg` (blueprint.tex
`prop:profinite-cup-compat-divisible-neg`, LAYER route, STEP (3) pull-out).

The second-cup (`cupAlpha`) peel `cupAlpha_layer_peel` delivers the first factor of
its finite-layer term as the *raw* Tate limit projection
`(tateProfiniteπ (dualSC).X₃ m V).hom ahat`, whereas the finite per-layer identity
`profiniteLayerCup_evalDelta_two_term_sum_eq_zero`
(`LayerEvalPairingAssembly.lean`) feeds its `term2` first factor through the
flexibility/universal-norm reading of the negative-degree class, presented as

  `(Tₘ.map (layerHomFixedRepIso.hom ≫ layerUniversalNormsSubtype))`
    `((Tₘ.map cruxHom.τ₃) ((flexibility ≫ flexibilityLimitπ) ahat))`,

with `Tₘ = tateCohomologyFunctor m`.  This module proves the two coincide.

## Route

* `cruxHom.τ₃ = (layerHomFixedRepIso SA.X₁ C V hVfix1).inv` by definition, so the
  outer `Tₘ.map (layerHomFixedRepIso.hom ≫ …)` cancels the `Tₘ.map cruxHom.τ₃`
  prefactor via functoriality (`inv ≫ hom = 𝟙`), collapsing the two carrier-bridge
  maps to `Tₘ.map (layerUniversalNormsSubtype (homRep SA.X₁ C) V)`.
* `layerUniversalNormsSubtype (homRep SA.X₁ C) V` is (defeq to)
  `(univNormFamily (dualSC).X₃).inclusion V`, and
  `(unUnivNormFamily (dualSC).X₃).flexibilityLimitπ` is (defeq to)
  `(univNormFamily (dualSC).X₃).flexibilityLimitπ` (both limits of the same
  modified-deflation inverse system).
* The residual result is then exactly the projection-naturality core of the
  flexibility isomorphism,
  `flexibility_hom_comp_flexibilityLimitπ_comp_inclusion`, which recovers
  `tateProfiniteπ (dualSC).X₃ m V`.

blueprint.tex prop:profinite-cup-compat-divisible-neg
blueprint.tex rem:profinite-cup-fingen
blueprint.tex cf:tate-les-lc (i)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TateCohomology (homRep)
open TateCohomology ContinuousCohomology
open ClassFieldTheory

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {SA : ShortComplex (Rep ℤ G)} {C : Rep ℤ G} {V : OpenNormalSubgroup G}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
  [Module.Finite ℤ SA.X₃]

/-- **Generic two-map carrier cancellation (arrow level).**  For a functor `T`,
an iso `e : Y ≅ X`, and `g : X ⟶ W`, the composite `T.map e.inv ≫ T.map (e.hom ≫ g)`
collapses to `T.map g` (`e.inv ≫ e.hom = 𝟙`).  Used to cancel the free-leg carrier
bridge `cruxHom.τ₃ = e.inv` against its inverse `e.hom` sitting inside
`Tₘ.map (e.hom ≫ layerUniversalNormsSubtype)`.  Stated at the arrow level so the
rewrite does not hit the `ConcreteCategory.hom` element-coercion friction. -/
theorem functor_map_inv_hom_cancel {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (T : 𝒞 ⥤ 𝒟) {Y X W : 𝒞} (e : Y ≅ X) (g : X ⟶ W) :
    T.map e.inv ≫ T.map (e.hom ≫ g) = T.map g := by
  rw [← CategoryTheory.Functor.map_comp, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- **Generic term2 first-factor reconciliation.**  For a level-compact `A` and any carrier
bridge `e : Y ≅ UN_V(A)`, the raw Tate limit projection of `ahat` to the `V`-layer equals the
flexibility/universal-norm reading of `ahat`, transported along `e.inv` and back along
`e.hom ≫ layerUniversalNormsSubtype A V`: the carriers cancel (`functor_map_inv_hom_cancel`),
leaving the projection-naturality core of the flexibility iso
(`flexibility_hom_comp_flexibilityLimitπ_comp_inclusion`).  Stated over a generic `A` so that
every object is spelled once; `tateProfiniteπ_eq_term2_first_factor` is its instance at
`A := (groupCohomology.dualSC SA C).X₃`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (R1, term2 first-factor)
-- blueprint.tex cf:tate-les-lc (i) (flexibility/universal-norm reading of the neg-degree class)
theorem tateProfiniteπ_eq_flexibility_carrier {A : Rep ℤ G} (hLC : IsLevelCompact A)
    {Y : Rep ℤ (G ⧸ V.toSubgroup)} (e : Y ≅ layerUniversalNormsRep A V)
    {m : ℤ} (hm : m ≤ -1) (ahat : tateProfinite A m) :
    (tateProfiniteπ A m (by omega) V).hom ahat
      = ((tateCohomologyFunctor m).map (e.hom ≫ layerUniversalNormsSubtype A V))
          (((tateCohomologyFunctor m).map e.inv)
            (((flexibility hLC (univNormFamily A)
                  (fun W => layerUniversalNorms_isClosed hLC W) hm).hom
                ≫ (unUnivNormFamily A).flexibilityLimitπ m hm V) ahat)) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  refine ConcreteCategory.congr_hom ?_ ahat
  rw [Category.assoc, functor_map_inv_hom_cancel]
  exact (flexibility_hom_comp_flexibilityLimitπ_comp_inclusion hLC (univNormFamily A)
    (fun W => layerUniversalNorms_isClosed hLC W) hm V).symm.trans (Category.assoc _ _ _).symm

omit [Module.Finite ℤ SA.X₃] in
/-- **Term2 first-factor reconciliation (R1)** for the divisible-neg
layer→profinite assembly (`profinite-cup-10-5-3-4-2`).

The raw Tate limit projection of `ahat : tateProfinite (dualSC).X₃ m` to the
`V`-layer (the first factor produced by `cupAlpha_layer_peel`) equals the finite
identity `term2` first factor: the flexibility/universal-norm reading of `ahat`
transported through the free-leg carrier bridge `cruxHom.τ₃` and back through
`layerHomFixedRepIso.hom ≫ layerUniversalNormsSubtype`.

The two carrier-bridge maps cancel (`cruxHom.τ₃ = layerHomFixedRepIso.inv`),
leaving the projection-naturality core of the flexibility isomorphism
(`flexibility_hom_comp_flexibilityLimitπ_comp_inclusion`). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (R1, term2 first-factor)
-- blueprint.tex rem:profinite-cup-fingen (free-leg carrier re-reading of the first factor)
-- blueprint.tex cf:tate-les-lc (i) (flexibility/universal-norm reading of the neg-degree class)
theorem tateProfiniteπ_eq_term2_first_factor
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (m : ℤ) (hm : m ≤ -1)
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ m) :
    (tateProfiniteπ (groupCohomology.dualSC SA C).X₃ m (by omega) V).hom ahat
      = ((tateCohomologyFunctor m).map
            ((layerHomFixedRepIso SA.X₁ C V hVfix1).hom ≫
              layerUniversalNormsSubtype (homRep SA.X₁ C) V))
          (((tateCohomologyFunctor m).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
            (((flexibility hLCd₃ (univNormFamily (groupCohomology.dualSC SA C).X₃)
                  (fun W => layerUniversalNorms_isClosed hLCd₃ W) hm).hom
                ≫ (unUnivNormFamily (groupCohomology.dualSC SA C).X₃).flexibilityLimitπ m hm V)
              ahat)) := by
  -- `cruxHom.τ₃` is definitionally the inverted carrier bridge `iso.inv` (`.implicit`: `cruxHom`
  -- is a tagged wrapper); the rest is the generic reconciliation at `A := (dualSC).X₃`, read along
  -- Mathlib's `ihom A = Rep.ihom A` (`(groupCohomology.dualSC SA C).X₃` is `ihom`, `homRep` is
  -- `Rep.ihom`).
  have hτ₃ : (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃
      = (layerHomFixedRepIso SA.X₁ C V hVfix1).inv := rfl
  rw [hτ₃]
  exact tateProfiniteπ_eq_flexibility_carrier hLCd₃ (layerHomFixedRepIso SA.X₁ C V hVfix1) hm ahat

end ContinuousCohomology

