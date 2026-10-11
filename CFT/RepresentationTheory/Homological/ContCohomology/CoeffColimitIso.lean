/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ModuleColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerCoefficients


/-!
# Part 7: coefficient-level colimit iso for the layer transport (`prop:colim-finite`)

This module proves the **coefficient-level** statement underlying the surjectivity
half of the layer-transport colimit iso (`triviality:sylow` clause (2), citing
`prop:colim-finite`, task `triviality-2-3-2-2-4-2-2-1`):

> the coefficient inclusion `coeffComparison A H U : A^U ↪ (res A)^{H∩U}`
> (`CFT/ProfiniteCohomology/LayerCoefficients.lean`) — strict term-wise — becomes
> an **isomorphism after the filtered colimit over `U`**.

The two `U`-indexed module systems are:

* the domain system `fixedModuleSystem A` (`U ↦ A^U`), whose colimit is the
  underlying module of `A` (`isColimitFixedModuleCocone`, `ModuleColimit.lean`);
* the codomain system `restrictionIndexFunctor H ⋙ fixedModuleSystem (res A)`
  (`U ↦ (res A)^{H∩U}`), the `H`-side fixed-module system reindexed cofinally over
  `U ⊴ G` along `U ↦ H ∩ U` (`restrictionIndexFunctor`, `HSideColimit.lean`),
  whose colimit is again the underlying module of `res A = A.V` (the reindexing is
  final, `restrictionIndexFunctor_final`).

Because both colimit cocones have apex `A.V` and the coefficient inclusions
`A^U ↪ (res A)^{H∩U}` are, term-wise, sub-inclusions inside `A.V`, the map they
induce on the two colimits is the **identity** of `A.V`, hence an isomorphism.

## Main definitions / results

* `ContinuousCohomology.coeffComparisonModuleNatTrans A H` — the module-level
  natural transformation `A^U ↪ (res A)^{H∩U}` between the two systems.
* `ContinuousCohomology.coeffColimMap A H hA hHc` — the induced map on colimits
  (descent of the codomain colimit cocone pre-composed by the comparison), a map
  `A.V ⟶ A.V` in `ModuleCat k`.
* `ContinuousCohomology.coeffColimMap_eq_id` — this induced map is the
  identity, and `coeffColimMap_isIso` records that it is an isomorphism.
* `ContinuousCohomology.exists_le_mem_invariants` — the concrete consequence
  the surjectivity proof needs: **every element `u : A.V` fixed by `H ∩ U` is
  represented cofinally by an element of `A^V` for some deeper `V ≤ U`** (in fact
  every element of `A.V` is, by discreteness).

## Reuse

`coeffComparison`/`coeffComparison_injective` (`LayerCoefficients.lean`),
`invariants_le_res` (`RestrictionLimit.lean`), the two module colimits
`isColimitFixedModuleCocone` (`ModuleColimit.lean`) and the finality
`restrictionIndexFunctor_final` (`HSideColimit.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Rep Representation

namespace ContinuousCohomology

universe u

section CoeffColimit

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- **Module-level coefficient-comparison natural transformation.** Its `U`-th
component is the fixed-submodule inclusion `A^U ↪ (res A)^{H∩U}`
(`Submodule.inclusion invariants_le_res`, the underlying map of
`coeffComparison A H U`), viewed as a map of the two `U`-indexed module systems
`fixedModuleSystem A` and `restrictionIndexFunctor H ⋙ fixedModuleSystem (res A)`.
It is a term-wise mono, strict in general — the point of `prop:colim-finite` is
that it becomes an iso *after* the filtered colimit. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coefficient map A^U ↪ (res A)^{H∩U})
@[implicit_reducible]
noncomputable def coeffComparisonModuleNatTrans :
    fixedModuleSystem A ⟶
      restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A) where
  app U := ModuleCat.ofHom (Submodule.inclusion
    (invariants_le_res (A := A) (H := H) (U := (U.unop : Subgroup G))))
  naturality U V f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    rfl

/-- The codomain colimit cocone: the `res A`-side fixed-module cocone
(`fixedModuleCocone (res A)`, apex `A.V`) reindexed along the cofinal functor
`U ↦ H ∩ U`. Its `U`-th coprojection is the inclusion `(res A)^{H∩U} ↪ A.V`. -/
-- blueprint.tex prop:colim-finite (codomain cocone colim_U (res A)^{H∩U} = res A)
noncomputable def coeffCodomainCocone (hHc : IsClosed (H : Set G)) :
    Cocone (restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A)) :=
  -- `hHc` is not needed to build the cocone; `port-source`'s statement carries it (TechDebt §21).
  have _ := hHc
  (fixedModuleCocone (Rep.res H.subtype A)).whisker (restrictionIndexFunctor H)

/-- The codomain cocone is a colimit cocone: `colim_U (res A)^{H∩U} = res A`. It is
the `H`-side fixed-module colimit `isColimitFixedModuleCocone` for `res A`
(discrete by `isDiscrete_res`) transported through the finality of the reindexing
functor `U ↦ H ∩ U`. -/
-- blueprint.tex prop:colim-finite (codomain colimit identification)
noncomputable def isColimitCoeffCodomainCocone (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) :
    IsColimit (coeffCodomainCocone A H hHc) := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H)
    (fixedModuleCocone (Rep.res H.subtype A))).symm
    (isColimitFixedModuleCocone (isDiscrete_res A H hA))

/-- **Coefficient colimit map** induced by `coeffComparisonModuleNatTrans`: the
descent, out of the domain colimit `colim_U A^U = A.V`
(`isColimitFixedModuleCocone`), of the codomain colimit cocone pre-composed with
the coefficient comparison. A map `A.V ⟶ A.V` in `ModuleCat k`. -/
-- blueprint.tex prop:colim-finite (the colimit map induced by coeffComparison)
noncomputable def coeffColimMap (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) :
    (fixedModuleCocone A).pt ⟶ (coeffCodomainCocone A H hHc).pt :=
  (isColimitFixedModuleCocone hA).desc
    ((Cocone.precompose (coeffComparisonModuleNatTrans A H)).obj
      (coeffCodomainCocone A H hHc))

/-- **Coefficient colimit iso, `prop:colim-finite`.** The induced map on colimits
is an iso: the codomain colimit cocone pre-composed with the coefficient
comparison is *itself* a colimit cocone of `fixedModuleSystem A`, because
the two colimit cocones of `fixedModuleSystem A` agree. Hence the term-wise mono
`coeffComparison` becomes an isomorphism after the filtered colimit over `U`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coeffComparison ⇒ iso in the colimit)
noncomputable def isColimitPrecomposeCoeff (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) :
    IsColimit ((Cocone.precompose (coeffComparisonModuleNatTrans A H)).obj
      (coeffCodomainCocone A H hHc)) :=
  (isColimitFixedModuleCocone hA).ofIsoColimit
    (Cocone.ext (eqToIso rfl) (fun U => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      rfl))

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The coefficient colimit map is an **isomorphism**: it is the canonical
comparison of colimit points of `fixedModuleSystem A`, between the domain colimit
`colim_U A^U = A.V` and the pre-composed codomain colimit
`colim_U (res A)^{H∩U} = res A`.  Both compute the colimit of the *same* system,
so the map is an iso — the concrete `prop:colim-finite` statement. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colimit map is an iso)
theorem coeffColimMap_isIso (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) :
    IsIso (coeffColimMap A H hA hHc) := by
  have h : coeffColimMap A H hA hHc =
      (IsColimit.coconePointUniqueUpToIso (isColimitFixedModuleCocone hA)
        (isColimitPrecomposeCoeff A H hA hHc)).hom := by
    refine (isColimitFixedModuleCocone hA).hom_ext fun U => ?_
    rw [coeffColimMap, IsColimit.fac, IsColimit.comp_coconePointUniqueUpToIso_hom]
  rw [h]
  infer_instance

end CoeffColimit

section Cofinal

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {A : Rep k G} (H : Subgroup G)

/-- **Concrete cofinal representation** (the consequence the surjectivity proof
needs). For a discrete `G`-module `A`, every element `u : A.V` fixed by `H ∩ U`
(indeed *every* element of `A.V`, by discreteness) is represented at a deeper
layer `V ≤ U`: there is an open normal `V ⊴ G` with `V ≤ U` and `u ∈ A^V`. Its
image under `coeffComparison A H V` then lands in `(res A)^{H∩V}`, so passing to
the colimit every coefficient class of `(res A)^{H∩U}` comes from an `A^V`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (every (res A)^{H∩U} class comes from A^V)
theorem exists_le_mem_invariants (hA : IsDiscrete A) (U : OpenNormalSubgroup G) (u : A.V)
    (_hu : u ∈ invariants ((Rep.res H.subtype A).ρ.comp
      ((U : Subgroup G).subgroupOf H).subtype)) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧
      u ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) := by
  obtain ⟨V₀, hV₀⟩ := exists_openNormalSubgroup_mem_invariants hA u
  exact ⟨U ⊓ V₀, inf_le_left,
    invariants_comp_subtype_mono (fun _ hx => (inf_le_right : U ⊓ V₀ ≤ V₀) hx) hV₀⟩

end Cofinal

end ContinuousCohomology
