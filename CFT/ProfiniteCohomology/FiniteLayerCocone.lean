/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Inflation

/-!
# Part 7: the finite-layer inflation cocone (objects and legs)

This module supplies the *cocone objects* for the colimit description of
continuous group cohomology of a profinite group `G` with discrete coefficients
`A` (`blueprint.tex \label{profinite-cohom:colim}`):

* `finiteLayerSystemCont A n` — the continuous finite-layer inflation direct
  system `U ↦ Hⁿ_cont(G ⧸ U, A^U)` over the open normal subgroups `U`;
* `finiteLayerCocone A n` — its inflation cocone into `Hⁿ_cont(G, A)`;
* `finiteLayerCoconeDiscrete A n` — the analogous *discrete* inflation cocone
  into `groupCohomology A n` (a pure cocone object, no colimit claim).

The colimit universal property of `finiteLayerCocone` (i.e. that this cocone is a
colimit) is `isColimit_finiteLayerCocone` in `CFT/ProfiniteCohomology/Colimit.lean`;
it is split off into that separate file because its proof consumes the homology
bridge (`ColimitBridge.lean`), the `ModuleCat`-level homology colimit
(`HomologyCochainColimit.lean`) and the reflection step (`ColimitReflect.lean`),
all of which in turn depend on the cocone objects defined here.

## The apex is *continuous* cohomology

The blueprint's `Hⁿ(G, A)` for a **profinite** `G` (`\label{profinite-cohom:colim}`,
`\label{prop:colim-finite}`) is **continuous** group cohomology: cochains
`Gⁿ → A` are required to be continuous. Modelling `A` as `Rep k G` and taking the
apex to be the discrete/abstract-group `groupCohomology A n` would state a
**false** proposition — with `A = ℚ/ℤ`, `G = Ẑ` (trivial action) one has
`colim_U H¹(Ẑ/U,(ℚ/ℤ)^U) = Hom_cont(Ẑ,ℚ/ℤ) = ℚ/ℤ`, strictly smaller than
`H¹(Ẑ_abstract, ℚ/ℤ) = Hom(Ẑ_abstract, ℚ/ℤ)`, so the canonical map is not
surjective. Accordingly the apex here is Mathlib's continuous cohomology
`(continuousCohomology k G n).obj (discreteModel A)`
(`Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`), with `A` given the
discrete topology (`discreteModel`).

Each finite layer `G ⧸ U` is finite (hence discrete), so continuous cohomology
there is the ordinary group cohomology; the topological model is `fixedRepTop A U`
and the layer object is `(continuousCohomology k (G ⧸ U) n).obj (fixedRepTop A U)`.

The finite-layer direct system `finiteLayerSystemCont A n`, its transition maps
`continuousInflationMap` and its cocone legs `continuousInf` (with the cocone
compatibility `continuousInflationMap_comp_continuousInf`) are supplied by
`CFT/ProfiniteCohomology/Inflation.lean`.
-/

open CategoryTheory CategoryTheory.Limits Rep

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  -- The coefficient module is taken in the same universe as the group. This is
  -- the setting in which the colimit universal property `isColimit_finiteLayerCocone`
  -- (`Colimit.lean`) is available (its cochain-level proof route
  -- `finiteLayerCochainCocone` is single-universe), and the setting in which every
  -- consumer instantiates the colimit description. It is no mathematical
  -- restriction: for any concrete profinite group and discrete module everything
  -- lives in one universe.
  (A : Rep.{u, u, u} k G)


-- blueprint.tex profinite-cohom:colim (the inflation direct system over `U`)
set_option maxHeartbeats 400000 in
-- heartbeats raised: the continuous-cohomology layer objects are heavy, so
-- functor-law whnf/defeq checks exceed the default budget (measured 312553 hb).
/-- The **continuous finite-layer direct system** as a functor on the poset of
open normal subgroups (ordered by reverse inclusion, i.e. the opposite category),
sending `U` to the continuous cohomology `Hⁿ_cont(G ⧸ U, A^U)` (which agrees with
ordinary cohomology since `G ⧸ U` is finite) with the continuous inflation maps
`continuousInflationMap` as transition morphisms. Its cocone into
`Hⁿ_cont(G, A)` is given by `continuousInf` (compatibility:
`continuousInflationMap_comp_continuousInf`). -/
noncomputable def finiteLayerSystemCont (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ TopModuleCat k where
  obj U := (continuousCohomology k (G ⧸ (U.unop : Subgroup G)) n).obj (fixedRepTop A U.unop)
  map {U V} f := continuousInflationMap A n
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id U := continuousInflationMap_refl A n U.unop
  map_comp _ _ := (continuousInflationMap_comp A n _ _).symm

-- blueprint.tex profinite-cohom:colim (the canonical maps `Hⁿ(G/U,A^U) → Hⁿ(G,A)`)
/-- The cocone over the continuous finite-layer inflation system
`finiteLayerSystemCont A n` with apex the continuous cohomology `Hⁿ_cont(G, A)`
and structure maps the canonical inflations `continuousInf`. Cocone compatibility
is `continuousInflationMap_comp_continuousInf`. -/
noncomputable def finiteLayerCocone (n : ℕ) : Cocone (finiteLayerSystemCont A n) where
  pt := (continuousCohomology k G n).obj (discreteModel A)
  ι :=
    { app := fun U => continuousInf A n U.unop
      naturality := fun U V f => by
        change (finiteLayerSystemCont A n).map f ≫ continuousInf A n V.unop
          = continuousInf A n U.unop ≫ 𝟙 _
        rw [Category.comp_id]
        exact continuousInflationMap_comp_continuousInf A n _ }

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem finiteLayerCocone_pt (n : ℕ) :
    (finiteLayerCocone A n).pt = (continuousCohomology k G n).obj (discreteModel A) := rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem finiteLayerCocone_ι_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerCocone A n).ι.app U = continuousInf A n U.unop := rfl

-- blueprint.tex profinite-cohom:colim (discrete finite-layer inflation cocone)
/-- The **discrete finite-layer inflation cocone**: the cocone over the ordinary
(`ModuleCat`-valued) finite-layer inflation system `finiteLayerSystem A n` with
apex the discrete/abstract-group cohomology `groupCohomology A n` and structure
maps the inflations `canonicalInf`.

This is a *pure `Cocone` object* — it makes **no** colimit claim. The blueprint's
colimit description `profinite-cohom:colim` is about **continuous** cohomology and
is stated as `isColimit_finiteLayerCocone` on the continuous cocone above; the
discrete inflation cocone here is retained only because clause (b) of
`profinite-cohom:functor-limit` (`RestrictionColimit.lean`) characterises
restriction against an *arbitrary* colimit witness of this discrete inflation
diagram (a hypothesis-guarded statement that asserts no false colimit). -/
noncomputable def finiteLayerCoconeDiscrete (n : ℕ) : Cocone (finiteLayerSystem A n) where
  pt := groupCohomology A n
  ι :=
    { app := fun U => canonicalInf A (U.unop : Subgroup G) n
      naturality := fun U V f => by
        change (finiteLayerSystem A n).map f ≫ canonicalInf A (V.unop : Subgroup G) n
          = canonicalInf A (U.unop : Subgroup G) n ≫ 𝟙 (groupCohomology A n)
        rw [Category.comp_id]
        exact inflationMap_comp_canonicalInf _ n }

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem finiteLayerCoconeDiscrete_pt (n : ℕ) :
    (finiteLayerCoconeDiscrete A n).pt = groupCohomology A n := rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem finiteLayerCoconeDiscrete_ι_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerCoconeDiscrete A n).ι.app U
      = canonicalInf A (U.unop : Subgroup G) n := rfl

end CFT.ProfiniteCohomology
