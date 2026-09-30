/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.LayerPontryaginDual
import CFT.Foundations.HMinusTwoNaturality

/-!
# Naturality of the coefficient-identification `layerCohIso`

`CFT.ProfiniteCohomology.layerCohIso G U`
(`CFT/ProfiniteCohomology/LayerPontryaginDual.lean`) is the `ℤ`-linear
equivalence
`H²(ℤ^U) ≅ H²(G ⧸ U, ℤ)`
induced by the coefficient identification `layerRepIso G U`
(`(ℤ)^U = ℤ` as `G ⧸ U`-representations). It is the coefficient factor of the
pointwise layer duality `layerPontryaginDualEquiv` (its `eAdd`/`congrAdd` input).

This module proves that `layerCohIso` is **natural in `U`** with respect to the
transition (inflation) maps of `finiteLayerSystem (Rep.trivial ℤ G ℤ) 2`: for
`f : U ⟶ K` (i.e. `U ≤ K`) the square

```
   H²(ℤ^K) --(finiteLayerSystem …).map f.op--> H²(ℤ^U)
      | layerCohIso G K                            | layerCohIso G U
   H²(G/K, ℤ) --hTwoZInduced φ (inflation)--> H²(G/U, ℤ)
```

commutes, where `φ : G ⧸ U →* G ⧸ K` is the induced quotient map and
`hTwoZInduced φ = groupCohomology.map φ (trivialResHom φ ℤ) 2`
(`CFT/Foundations/HMinusTwoNaturality.lean`) is the group-cohomology transition
on the trivial modules — the *same* bottom edge that the finite-level duality
naturality `CFT.Foundations.hTwoZDualIsoAbelianization_naturality` uses.

The commutation reduces to the functoriality of `groupCohomology.map`
(`map_comp`) plus the observation that both composite coefficient morphisms
`res φ (ℤ^K) ⟶ ℤ` are the identity on underlying vectors: including `A^K ↪ A^U`
then reading off the underlying value equals reading off the value directly.

* `layerCohIso_naturality_hom` — the `ModuleCat ℤ` morphism square.
* `layerCohIso_naturality` — its element form, matching how `congrAdd`/`eAdd`
  enter `layerPontryaginDualEquiv`; consumed by the glue task
  `foundations-14-3-4-3-1-2-4`.

Anchor: `blueprint.tex foundations:H-2-ab (Prop. 1.20)`.
-/

open CategoryTheory Opposite CFT.Foundations

namespace CFT.ProfiniteCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section

variable {G}

/-- The induced quotient map `G ⧸ U →* G ⧸ K` for `U ≤ K` (both open normal),
i.e. `QuotientGroup.map` along the identity of `G`. This is `φ` in the
`hTwoZInduced` bottom edge below. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), induced quotient map G/U → G/K
noncomputable abbrev layerQuotMap {U K : OpenNormalSubgroup G}
    (h : U.toSubgroup ≤ K.toSubgroup) : G ⧸ U.toSubgroup →* G ⧸ K.toSubgroup :=
  QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G) (by simpa using h)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient-morphism identity underlying the naturality of `layerCohIso`.**
The two composite coefficient morphisms `res φ (ℤ^K) ⟶ (ℤ trivial on G/U)` have
equal underlying linear maps: including the invariants `A^K ↪ A^U` (`fixedIncl`)
then applying `layerRepIso G U`, versus applying `layerRepIso G K` then the
identity coefficient `trivialResHom φ ℤ`. Both are the identity on underlying
vectors of `A = ℤ`. -/
theorem layerRepIso_coeff_naturality {U K : OpenNormalSubgroup G}
    (h : U.toSubgroup ≤ K.toSubgroup) :
    (((Rep.resFunctor (MonoidHom.id (G ⧸ U.toSubgroup))).map
          (fixedIncl (A := Rep.trivial ℤ G ℤ) h)) ≫ (layerRepIso G U).hom).hom.toLinearMap =
      (((Rep.resFunctor (layerQuotMap h)).map (layerRepIso G K).hom) ≫
        trivialResHom (layerQuotMap h) ℤ).hom.toLinearMap := by
  ext x
  rfl

end

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of `layerCohIso` (morphism form).** For `U ≤ K` open normal, the
inflation transition `H²(ℤ^K) → H²(ℤ^U)` of `finiteLayerSystem` followed by the
coefficient identification `layerCohIso G U` equals `layerCohIso G K` followed by
the trivial-module inflation `hTwoZInduced φ`, with `φ = layerQuotMap h`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
theorem layerCohIso_naturality_hom {U K : OpenNormalSubgroup G}
    (h : U.toSubgroup ≤ K.toSubgroup) :
    haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
    haveI := Fintype.ofFinite (G ⧸ K.toSubgroup)
    inflationMap (A := Rep.trivial ℤ G ℤ) h 2 ≫
        groupCohomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (layerRepIso G U).hom 2 =
      groupCohomology.map (MonoidHom.id (G ⧸ K.toSubgroup)) (layerRepIso G K).hom 2 ≫
        hTwoZInduced (layerQuotMap h) := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have := Fintype.ofFinite (G ⧸ K.toSubgroup)
  -- Rewrite both edges as `groupCohomology.map`.
  simp only [inflationMap, hTwoZInduced]
  -- Fold each composite into a single `map` via functoriality.
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  -- The two group homs agree, and the coefficient morphisms agree on vectors.
  refine groupCohomology.map_congr ?_ ?_ 2
  · ext g; rfl
  · exact layerRepIso_coeff_naturality h

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of `layerCohIso` (element form).** For `f : U ⟶ K` (i.e.
`U ≤ K`) and `x : H²(ℤ^K)`,
`layerCohIso G U ((finiteLayerSystem …).map f.op x) = hTwoZInduced φ (layerCohIso G K x)`,
where `φ : G ⧸ U →* G ⧸ K` is the induced quotient map. This is the coefficient
factor consumed by the glue task `foundations-14-3-4-3-1-2-4`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
theorem layerCohIso_naturality {U K : OpenNormalSubgroup G} (f : U ⟶ K)
    (x : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) :
    haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
    haveI := Fintype.ofFinite (G ⧸ K.toSubgroup)
    (layerCohIso G U) (((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op) x)
      = (hTwoZInduced (layerQuotMap (leOfHom f))) ((layerCohIso G K) x) := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have := Fintype.ofFinite (G ⧸ K.toSubgroup)
  have hmap := layerCohIso_naturality_hom (G := G) (leOfHom f)
  -- Rewrite both sides as the two composites of the morphism square (defeq:
  -- `layerCohIso = (functor.mapIso _).toLinearEquiv`,
  -- `finiteLayerSystem.map f.op = inflationMap`, `ModuleCat.comp_apply`), then `hmap`.
  rw [show (layerCohIso G U) (((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op) x)
        = (inflationMap (A := Rep.trivial ℤ G ℤ) (leOfHom f) 2 ≫
            groupCohomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (layerRepIso G U).hom 2) x
        from (ModuleCat.comp_apply _ _ x).symm,
    show (hTwoZInduced (layerQuotMap (leOfHom f))) ((layerCohIso G K) x)
        = (groupCohomology.map (MonoidHom.id (G ⧸ K.toSubgroup)) (layerRepIso G K).hom 2 ≫
            hTwoZInduced (layerQuotMap (leOfHom f))) x
        from (ModuleCat.comp_apply _ _ x).symm]
  rw [hmap]

end CFT.ProfiniteCohomology
