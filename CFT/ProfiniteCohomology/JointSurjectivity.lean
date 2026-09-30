/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Colimit
import CFT.ProfiniteCohomology.ContinuousCochain
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Part 7 infra: joint surjectivity of the continuous inflation colimit legs

This module extracts, from the colimit description of profinite cohomology
`isColimit_finiteLayerCocone` (`profinite-cohom:colim`, deferred to
`profinite-cohom-1-2-1`), the *joint surjectivity* of the continuous inflation
cocone legs `continuousInf (discreteModel A) n U`:

> every class `ξ ∈ Hⁿ_cont(G, A)` is the inflation of some class living on a
> single finite layer `G ⧸ U` — there exist an open normal subgroup `U ⊴ G` and
> a class `ξU ∈ Hⁿ_cont(G ⧸ U, A^U)` with `continuousInf A n U (ξU) = ξ`.

This is exactly the elementwise content behind
`\label{profinite-cohom:colim}` / `\label{profinite-cohom:torsion}`: a continuous
cochain on the compact group `G` is locally constant, hence factors through a
finite quotient, so its cohomology class is inflated from that layer.

## Proof route

`TopModuleCat k`'s forgetful functor to `Type` is *not yet* known (in Mathlib) to
preserve filtered colimits, so `Concrete.isColimit_exists_rep` does not apply
directly to the `TopModuleCat`-valued cocone. Instead we transport the colimit to
`ModuleCat k`, where the forgetful functor *does* preserve filtered colimits and
`Concrete.isColimit_exists_rep` is available (this mirrors the `ModuleCat`
strategy used in `FunctorLimit.lean`):

* the underlying `ModuleCat k` diagram `finiteLayerSystemCont A n ⋙ forget₂ …`
  has an ordinary colimit `colimit.cocone` (`HasColimits (ModuleCat k)`);
* `TopModuleCat.isColimit` re-topologises that `ModuleCat` colimit into a colimit
  cocone `TopModuleCat.ofCocone` **in `TopModuleCat k`** (coinduced topology);
* `isColimit_finiteLayerCocone` gives a second `TopModuleCat` colimit of the same
  diagram, so their apexes are canonically isomorphic
  (`IsColimit.coconePointUniqueUpToIso`);
* `Concrete.isColimit_exists_rep` on the `ModuleCat` colimit produces a layer
  preimage of the transported class, which the apex isomorphism carries back to a
  preimage of `ξ` under `continuousInf`.

The index category `(OpenNormalSubgroup G)ᵒᵖ` is filtered (instance from
`ContinuousCochain.lean`), so the `ModuleCat` forgetful functor preserves the
relevant colimit.
-/

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G)

/-- **Joint surjectivity of the continuous inflation colimit legs**
(`profinite-cohom:colim` / `profinite-cohom:torsion`, elementwise form).

For a profinite group `G` and a discrete `G`-module `A`, every continuous
cohomology class `ξ ∈ Hⁿ_cont(G, A)` is inflated from a single finite layer:
there is an open normal subgroup `U ⊴ G` and a class
`ξU ∈ Hⁿ_cont(G ⧸ U, A^U)` with `continuousInf A n U (ξU) = ξ`. This is the joint
surjectivity of the filtered colimit cocone `finiteLayerCocone A n`. -/
-- blueprint.tex profinite-cohom:colim (Prop; colimit description — joint surjectivity)
theorem exists_layer_continuousInf_eq (hA : IsDiscrete A) (n : ℕ)
    (ξ : continuousCohomology n (discreteModel A)) :
    ∃ (U : OpenNormalSubgroup G)
      (ξU : continuousCohomology n
        ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))),
      (continuousInf (discreteModel A) n (U : Subgroup G)).hom ξU = ξ := by
  classical
  obtain ⟨hc⟩ := isColimit_finiteLayerCocone.{u} A hA n
  -- The underlying `ModuleCat k` diagram and its ordinary colimit.
  set FM := finiteLayerSystemCont.{u} A n ⋙
    forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k) with hFM
  have : IsFiltered (OpenNormalSubgroup G)ᵒᵖ := inferInstance
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  have hModColim : IsColimit (colimit.cocone FM) := colimit.isColimit FM
  -- Re-topologise it into a `TopModuleCat` colimit of the finite-layer system.
  have hTop : IsColimit (TopModuleCat.ofCocone (colimit.cocone FM)) :=
    TopModuleCat.isColimit hModColim
  -- Two colimits of the same diagram: canonical apex isomorphism.
  let e := hc.coconePointUniqueUpToIso hTop
  -- Represent the transported class on a single layer.
  obtain ⟨U, y, hy⟩ :=
    Concrete.isColimit_exists_rep FM hModColim (e.hom ξ)
  refine ⟨U.unop, y, ?_⟩
  -- Leg compatibility of the apex isomorphism.
  have hleg := hc.comp_coconePointUniqueUpToIso_hom hTop U
  -- Apply both sides to `y`.
  have happ := ConcreteCategory.congr_hom hleg y
  simp only [ConcreteCategory.comp_apply, finiteLayerCocone_ι_app] at happ
  -- `(ofCocone …).ι.app U y` and `(colimit.cocone FM).ι.app U y` are the same element
  -- (the coinduced-topology leg shares the `ModuleCat` underlying map), which `hy`
  -- identifies with `e.hom ξ`.
  have hRHS : (TopModuleCat.ofCocone (colimit.cocone FM)).ι.app U y = e.hom ξ := hy
  have key : e.hom (continuousInf (discreteModel A) n (U.unop : Subgroup G) y) = e.hom ξ :=
    happ.trans hRHS
  -- Cancel the apex isomorphism `e`.
  have hinj := ConcreteCategory.congr_hom e.hom_inv_id
  have h1 := hinj (continuousInf (discreteModel A) n (U.unop : Subgroup G) y)
  have h2 := hinj ξ
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  rw [key] at h1
  exact h1.symm.trans h2

/-- **Filtered-colimit equalisation of the inflation legs**
(`profinite-cohom:colim`, elementwise form). If two classes `z, w` on a common
finite layer `Hⁿ_cont(G ⧸ U, A^U)` inflate to the *same* class in
`Hⁿ_cont(G, A)` (`continuousInf A n U z = continuousInf A n U w`), then they are
already equalised at some deeper finite layer `V ≤ U`:
`continuousInflationMap A n hVU z = continuousInflationMap A n hVU w`.

This is the standard filtered-colimit fact that the kernel of a colimit leg is
the union of the kernels of the transition maps. Its proof mirrors
`exists_layer_continuousInf_eq`: transport to the `ModuleCat k` colimit (where
the forgetful functor preserves filtered colimits) and apply
`Concrete.colimit_exists_of_rep_eq`; the two witnessing morphisms coincide because
the index poset `(OpenNormalSubgroup G)ᵒᵖ` is thin. -/
-- blueprint.tex profinite-cohom:colim (Prop; colimit description — leg equalisation)
theorem exists_le_continuousInflationMap_eq (hA : IsDiscrete A) (n : ℕ)
    (U : OpenNormalSubgroup G)
    (z w : continuousCohomology n
      ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)))
    (h : (continuousInf (discreteModel A) n (U : Subgroup G)).hom z =
      (continuousInf (discreteModel A) n (U : Subgroup G)).hom w) :
    ∃ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
      (continuousInflationMap (discreteModel A) n hVU).hom z =
        (continuousInflationMap (discreteModel A) n hVU).hom w := by
  classical
  obtain ⟨hc⟩ := isColimit_finiteLayerCocone.{u} A hA n
  set FM := finiteLayerSystemCont.{u} A n ⋙
    forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k) with hFM
  have : IsFiltered (OpenNormalSubgroup G)ᵒᵖ := inferInstance
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  have hModColim : IsColimit (colimit.cocone FM) := colimit.isColimit FM
  have hTop : IsColimit (TopModuleCat.ofCocone (colimit.cocone FM)) :=
    TopModuleCat.isColimit hModColim
  let e := hc.coconePointUniqueUpToIso hTop
  -- Leg-compatibility of the apex isomorphism, elementwise: the apex iso `e`
  -- carries the `continuousInf` leg to the `ModuleCat` colimit leg.
  have key : ∀ a : continuousCohomology n
        ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)),
      e.hom ((continuousInf (discreteModel A) n (U : Subgroup G)).hom a)
        = (colimit.cocone FM).ι.app (Opposite.op U) a := by
    intro a
    have hleg := hc.comp_coconePointUniqueUpToIso_hom hTop (Opposite.op U)
    have happ := ConcreteCategory.congr_hom hleg a
    simp only [ConcreteCategory.comp_apply, finiteLayerCocone_ι_app] at happ
    exact happ
  -- Same colimit leg on `z` and `w`.
  have hcol : (colimit.cocone FM).ι.app (Opposite.op U) z
      = (colimit.cocone FM).ι.app (Opposite.op U) w := by
    rw [← key, ← key, h]
  -- Filtered-colimit equalisation supplies a common deeper layer.
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq.{u} FM hModColim z w hcol
  -- The index category is a thin poset, so the two morphisms coincide.
  obtain rfl : f = g := Subsingleton.elim f g
  refine ⟨W.unop, fun x hx => (leOfHom f.unop) hx, ?_⟩
  exact hfg

end CFT.ProfiniteCohomology
