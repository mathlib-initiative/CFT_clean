/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.MixedTargetColimitIso
import CFT.ProfiniteCohomology.HSideColimitModule
import CFT.ProfiniteCohomology.LayerTransportColimitIso
import CFT.ProfiniteCohomology.UContCochainLayerColim
import CFT.ProfiniteCohomology.ColimitReflect

/-!
# Part 1 (foundations): transporting the ModuleCat colimit-iso through `forget`

This module is the **iso-on-colimits crux, final step**
(`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2`): it produces the witness

  `isColimit_precompose_mixedTargetComparison` :
    `Nonempty (IsColimit
       ((Cocone.precompose (mixedTargetComparison A Gₚ n)).obj (H-side whisker cocone)))`,

which — combined with `mixedTargetCocone_eq_precompose` (`MixedTargetCocone.lean`) —
immediately gives `isColimit_mixedTargetCocone`.

## Route

* The `forgetTopModuleCat k`-image of the H-side whisker cocone is a `ModuleCat`
  colimit of `hSideLayerSystem` (`isColimit_forget_whisker_hSideLayerSystem`,
  `HSideColimitModule.lean`).
* Under the forgetful identifications `mixedTargetForgetUSideIso`,
  `hSideWhiskerForgetIso` and the compatibility square
  `mixedTargetComparison_forget_eq_layerTransport` (`MixedTargetColimitIso.lean`),
  the `forget`-whiskered comparison `whiskerRight (mixedTargetComparison A Gₚ n)
  (forgetTopModuleCat k)` factors as
  `(mixedTargetForgetUSideIso).hom ≫ layerTransportNatTrans ≫ (hSideWhiskerForgetIso).inv`,
  whose colimit map is an iso: the middle factor is
  `layerTransport_colimMap_isIso` (`LayerTransportColimitIso.lean`) and the outer
  factors are colimit maps of isomorphisms.
* Hence, by `isColimitPrecomposeOfColimMapIso` (`UContCochainLayerColim.lean`),
  the `ModuleCat`-precomposed cocone is a colimit; a `mapCocone`/`precompose`
  bookkeeping identifies it with `forget.mapCocone` of the precomposed
  `TopModuleCat` cocone.
* Finally, the discrete-apex reflection (mirroring
  `isColimit_finiteLayerCocone_of_forget`, `ColimitReflect.lean`) upgrades that
  `ModuleCat` colimit back to a `TopModuleCat` colimit: the apex
  `Hⁿ_cont(Gₚ, res A)` is discrete (`discreteTopology_continuousCohomology_discreteModel`)
  and each mixed target layer `Hⁿ_cont(GₚV/V, A^V)` is discrete, so the coinduced
  colimit topology agrees with the actual one.

Mathematical content (`blueprint.tex foundations:res-sylow`, ~lines 1278–1320):
the per-layer coefficient inclusion `A^V ↪ A^{Gₚ∩V}` is not an iso, but becomes
one in the colimit because `colim_V A^V = A = colim_V A^{Gₚ∩V}` (`A` discrete) and
`⋂_V GₚV = Gₚ` (`Gₚ` closed) — exactly what `layerTransport_colimMap_isIso`
already proves.
-/

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

section Reflect

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- **Discrete-apex reflection through the forgetful functor** (generic form of
`isColimit_finiteLayerCocone_of_forget`, `ColimitReflect.lean`).

Given a cocone `c` in `TopModuleCat k` all of whose diagram objects and whose
apex carry the discrete topology, a `ModuleCat` colimit of
`(forgetTopModuleCat k).mapCocone c` reflects to a colimit of `c` itself.  The
coinduced colimit topology on the apex is discrete
(`TopModuleCat.discreteTopology_coinduced`), so the identity linear map between
the coinduced apex and the actual (discrete) apex is a homeomorphism. -/
-- blueprint.tex profinite-cohom:colim (forget₂ reflects a discrete colimit)
noncomputable def isColimit_topModuleCat_of_forget_discrete
    {J : Type*} [Category J] {F : J ⥤ TopModuleCat.{u} k} (c : Cocone F)
    (hobj : ∀ j, DiscreteTopology (F.obj j)) (hpt : DiscreteTopology c.pt)
    (hc : IsColimit ((forgetTopModuleCat k).mapCocone c)) :
    IsColimit c := by
  haveI := hpt
  haveI : DiscreteTopology
      (TopModuleCat.ofCocone ((forgetTopModuleCat k).mapCocone c)).pt :=
    TopModuleCat.discreteTopology_coinduced _ hobj
  refine (TopModuleCat.isColimit hc).ofIsoColimit (Cocone.ext ?_ ?_)
  · exact TopModuleCat.ofIso
      { toLinearEquiv := LinearEquiv.refl k
          (TopModuleCat.ofCocone ((forgetTopModuleCat k).mapCocone c)).pt
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
  · intro j; ext x; rfl

end Reflect

section MixedTargetReflect

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

/-- **Iso-on-colimits crux, final step** (`blueprint.tex foundations:res-sylow`).

The mixed target comparison, precomposed onto the H-side reindexed whisker
cocone, is a colimit cocone in `TopModuleCat k` (over `mixedLayerTargetSystem A
Gₚ n`, with apex `Hⁿ_cont(Gₚ, res A)`).  This is the witness the final glue
`mixedTargetCocone_eq_precompose` needs to conclude `isColimit_mixedTargetCocone`.

See the module docstring for the route. -/
-- blueprint.tex foundations:res-sylow (precompose(comparison, H-side cocone) is a colimit)
theorem isColimit_precompose_mixedTargetComparison (hA : IsDiscrete A) :
    Nonempty (IsColimit
      ((Cocone.precompose (mixedTargetComparison A Gₚ n)).obj
        ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
          (restrictionIndexFunctor Gₚ.toSubgroup)))) := by
  have hHcompact : CompactSpace ↥Gₚ.toSubgroup :=
    isCompact_iff_compactSpace.mp Gₚ.isClosed'.isCompact
  -- The `ModuleCat` colimit of the forgotten H-side whisker cocone.
  obtain ⟨hchG⟩ :=
    isColimit_forget_whisker_hSideLayerSystem A Gₚ.toSubgroup Gₚ.isClosed' hA n
  -- The layer-transport crux: iso on colimits (`LayerTransportColimitIso.lean`).
  have hLiso : IsIso (colimMap (layerTransportNatTrans A Gₚ.toSubgroup Gₚ.isClosed' n)) :=
    layerTransport_colimMap_isIso A Gₚ.toSubgroup hA Gₚ.isClosed' n
  -- `whiskerRight comparison forget` factors as an iso, the layer-transport
  -- morphism, and another iso.
  have hα : Functor.whiskerRight (mixedTargetComparison A Gₚ n) (forgetTopModuleCat k)
      = (mixedTargetForgetUSideIso A Gₚ n).hom ≫
        layerTransportNatTrans A Gₚ.toSubgroup Gₚ.isClosed' n ≫
        (hSideWhiskerForgetIso A Gₚ n).inv := by
    have key := mixedTargetComparison_forget_eq_layerTransport A Gₚ n
    rw [← key]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- Hence the colimit map of the whiskered comparison is an iso.
  have hαiso : IsIso (colimMap (Functor.whiskerRight (mixedTargetComparison A Gₚ n)
      (forgetTopModuleCat k))) := by
    rw [hα, colimMap_eq, Functor.map_comp, Functor.map_comp]
    have h1 : IsIso (colim.map (mixedTargetForgetUSideIso A Gₚ n).hom) := inferInstance
    have h2 : IsIso (colim.map (layerTransportNatTrans A Gₚ.toSubgroup Gₚ.isClosed' n)) := by
      rw [← colimMap_eq]; exact hLiso
    have h3 : IsIso (colim.map (hSideWhiskerForgetIso A Gₚ n).inv) := inferInstance
    exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 h3)
  -- Transport the codomain colimit back along the whiskered comparison, then
  -- commute `mapCocone` with `precompose` (`Functor.mapCoconePrecompose`).
  have hMod : IsColimit ((forgetTopModuleCat k).mapCocone
      ((Cocone.precompose (mixedTargetComparison A Gₚ n)).obj
        ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
          (restrictionIndexFunctor Gₚ.toSubgroup)))) :=
    (isColimitPrecomposeOfColimMapIso
      (Functor.whiskerRight (mixedTargetComparison A Gₚ n) (forgetTopModuleCat k))
      hchG).ofIsoColimit (Functor.mapCoconePrecompose (forgetTopModuleCat k)).symm
  -- Reflect the `ModuleCat` colimit to `TopModuleCat` (discrete apex + layers).
  refine ⟨isColimit_topModuleCat_of_forget_discrete _ ?_ ?_ hMod⟩
  · intro j
    exact discreteTopology_continuousCohomology_discreteModel
      (Rep.res (layerImage Gₚ.toSubgroup j.unop).subtype
        (Rep.quotientToInvariants A (j.unop : Subgroup G))) n
  · exact discreteTopology_continuousCohomology_discreteModel
      (Rep.res Gₚ.toSubgroup.subtype A) n

-- blueprint.tex foundations:res-sylow (~lines 1278-1320): the mixed target
-- inflation cocone is a colimit. Homed here (rather than at the cocone's
-- definition site in `MixedTargetCocone.lean`) because the iso-on-colimits
-- witness `isColimit_precompose_mixedTargetComparison` lives downstream of that
-- file. Final glue for child foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-3.
/-- **The mixed target inflation cocone is a colimit** (`foundations:res-sylow`).
For a discrete `G`-module `A` and a closed subgroup `Gₚ`, `mixedTargetCocone A Gₚ n`
exhibits the mixed target system `{Hⁿ_cont(GₚV/V, A^V)}_V` as a filtered colimit
with apex `Hⁿ_cont(Gₚ, res A)`. Concluded by rewriting along the cocone
factorisation `mixedTargetCocone_eq_precompose` and applying the iso-on-colimits
witness `isColimit_precompose_mixedTargetComparison`. -/
theorem isColimit_mixedTargetCocone (hA : IsDiscrete A) :
    Nonempty (IsColimit (mixedTargetCocone A Gₚ n)) := by
  rw [mixedTargetCocone_eq_precompose]
  exact isColimit_precompose_mixedTargetComparison A Gₚ n hA

end MixedTargetReflect

end CFT.ProfiniteCohomology
