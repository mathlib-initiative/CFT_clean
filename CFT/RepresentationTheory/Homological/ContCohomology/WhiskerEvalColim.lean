/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.UContCochainLayerColim


/-!
# P4a: the coefficient continuous-cochain colimit comparison is an iso

This module proves that the filtered colimit (over the open normal subgroups
`U ⊴ G`) of the coefficient continuous-cochain natural transformation
`coeffContCochainNatTrans A H` (`LayerTransportColimHomology.lean`) is an
isomorphism, degreewise and on homology.

The key degree-`n` input is the module-level iso of the *whiskered* natural
transformation, `colimMap_coeffContCochainNatTrans_whiskerEval_isIso`.  It is
proved **directly** from the **independent (non-circular)** U-side domain colimit
`isColimit_uSideContCochainDomainCocone` (`UContCochainLayerColim.lean`), whose
apex identification runs through `coeffColimMap` / `coeffColimMap_isIso`
(`CoeffColimitIso.lean`), mirroring the module-level cocone-comparison template
`colimMap_coeffComparison_isIso` (`LayerTransportTermKernel.lean`).

This cluster used to live in `LayerTransportColimHomology.lean`, but the
non-circular domain colimit it consumes lives downstream (in
`UContCochainLayerColim.lean`), so the whiskerEval iso and everything derived
from it (degreewise, cochain-level, homology-level) are collected here, below
that colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section CoeffContCochainNatTransColim

open Representation groupCohomology

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Degreewise module-level colimit iso (`prop:colim-finite`, proof deferred).**
The filtered colimit (over `U ⭍ G`) of the degree-`n` evaluation of the
coefficient continuous-cochain natural transformation
`coeffContCochainNatTrans A H` is an isomorphism in `ModuleCat k`.

The degree-`n` component `(colimMap (coeffContCochainNatTrans A H)).f n` is, since
`HomologicalComplex.eval` preserves the filtered colimit over `U`, the filtered
colimit of the degree-`n` continuous-cochain maps
`(contCochainComplexPost (transportCoeff A H U)).f n` induced by the coefficient
inclusion `A^U ↪ (res A)^{H∩U}`; after the filtered colimit over `U` this becomes an
iso, routing through `coeffColimMap` / `coeffColimMap_isIso` (`CoeffColimitIso.lean`),
mirroring the module-level cocone-comparison template
`colimMap_coeffComparison_isIso` (`LayerTransportTermKernel.lean`).

The eval/colimit-commutation step (`colimit.map_post` for the colimit-preserving
`HomologicalComplex.eval`, whose comparison `colimit.post` is then an iso) is
carried out below, reducing the degreewise obligation to the **module-level**
filtered-colimit iso of the whiskered natural transformation
`colimMap_coeffContCochainNatTrans_whiskerEval_isIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem colimMap_coeffContCochainNatTrans_whiskerEval_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso (colimMap (Functor.whiskerRight (coeffContCochainNatTrans A H)
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n))) := by
  -- Mirror the module-level template `colimMap_coeffComparison_isIso`
  -- (`LayerTransportTermKernel.lean`): exhibit the precomposed cocone as a
  -- colimit of the domain system, using the **independent** (non-circular)
  -- U-side colimit `isColimit_uSideContCochainDomainCocone`
  -- (`UContCochainLayerColim.lean`, triviality-...-3-1), whose apex
  -- identification runs through `coeffColimMap` / `coeffColimMap_isIso`.
  set G' := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n
  set α := Functor.whiskerRight (coeffContCochainNatTrans A H) G' with hα
  suffices h : IsIso (colimMap α) from h
  -- The codomain colimit cocone is isomorphic, as a cocone, to the `res A`-side
  -- finite-layer cocone `hSideContCochainCodomainCocone` (both are colimits).
  let eCod : colimit.cocone (hSideContCochainSystem A H ⋙ G')
      ≅ hSideContCochainCodomainCocone A H hHc n :=
    (colimit.isColimit _).uniqueUpToIso (isColimit_hSideContCochainCodomainCocone A H hA hHc n)
  -- Hence the precomposed cocone (with `colimit.cocone` on the codomain) is a
  -- colimit of the domain system, transported from the independent U-side
  -- colimit `isColimit_uSideContCochainDomainCocone`.
  let hPre : IsColimit ((Cocone.precompose α).obj
      (colimit.cocone (hSideContCochainSystem A H ⋙ G'))) :=
    (isColimit_uSideContCochainDomainCocone A H hA hHc n).ofIsoColimit
      ((Cocone.precompose α).mapIso eCod).symm
  -- `colimMap α` is definitionally the `desc` of that precomposed cocone, which
  -- is an iso since the cocone is a colimit (`hPre`).
  exact ((colimit.isColimit (uSideContCochainSystem A H ⋙
    G')).nonempty_isColimit_iff_isIso_desc).mp ⟨hPre⟩

/-- **Degreewise module-level colimit iso (`prop:colim-finite`).**
The filtered colimit (over `U ⭍ G`) of the degree-`n` evaluation of the
coefficient continuous-cochain natural transformation is an iso in `ModuleCat k`.

Proof: `HomologicalComplex.eval (ModuleCat k) _ n` preserves the filtered colimit
over `U` (`HomologicalComplexLimits`), so its comparison morphism
`colimit.post` is an iso; the naturality square `colimit.map_post` then expresses
`(colimMap f).f n = (eval n).map (colimMap f)` (via the `eval`/`colimit`
comparison isos) as the conjugate of the module-level colimit map
`colimMap (whiskerRight f (eval n))`, which is an iso by
`colimMap_coeffContCochainNatTrans_whiskerEval_isIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem colimMap_coeffContCochainNatTrans_degreewise_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso ((colimMap (coeffContCochainNatTrans A H)).f n) := by
  set G' := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n with hG'
  have hw : IsIso (colim.map (Functor.whiskerRight (coeffContCochainNatTrans A H) G')) := by
    rw [← colimMap_eq]
    exact colimMap_coeffContCochainNatTrans_whiskerEval_isIso A H hA hHc n
  -- The eval/colimit comparison `colimit.post` is an iso (eval preserves the colimit).
  have hpost := colimit.map_post (α := coeffContCochainNatTrans A H) G'
  -- `(eval n).map (colimMap f) = (colimMap f).f n` definitionally.
  -- `hpost : post_u ≫ (eval n).map (colimMap f) = colim.map (whiskerRight f (eval n)) ≫ post_h`.
  -- The RHS is a composite of isos, so the LHS composite is an iso; cancel the
  -- iso `post_u` on the left, and note `(eval n).map (colimMap f) = (colimMap f).f n`.
  have hpu : IsIso (colimit.post (uSideContCochainSystem A H) G') := inferInstance
  have hph : IsIso (colimit.post (hSideContCochainSystem A H) G') := inferInstance
  have hrhs : IsIso (colim.map (Functor.whiskerRight (coeffContCochainNatTrans A H) G')
      ≫ colimit.post (hSideContCochainSystem A H) G') :=
    IsIso.comp_isIso' hw hph
  -- `post_u ≫ (eval n).map (colimMap f) = RHS` (an iso), so `(eval n).map (colimMap f)` is iso.
  have h1 : IsIso (colimit.post (uSideContCochainSystem A H) G'
      ≫ G'.map (colim.map (coeffContCochainNatTrans A H))) := by
    rw [← colimMap_eq, hpost]; exact hrhs
  exact IsIso.of_isIso_comp_left (colimit.post (uSideContCochainSystem A H) G')
    (G'.map (colim.map (coeffContCochainNatTrans A H)))

/-- **Colimit-commutation for the coefficient cochain natTrans (`prop:colim-finite`).**
The filtered colimit (over `U ⭍ G`) of the coefficient cochain natural
transformation `coeffContCochainNatTrans A H` is an isomorphism. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem colimMap_coeffContCochainNatTrans_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) :
    IsIso (colimMap (coeffContCochainNatTrans A H)) := by
  -- Colimits in `CochainComplex (ModuleCat k) ℕ` are computed degreewise, so it
  -- suffices that each degree-`n` component of the colimit map is an iso
  -- (`HomologicalComplex.Hom.isIso_of_components`).
  -- Each degree-`n` component is an iso (deferred to the proof child), so the
  -- whole cochain map is an iso (`HomologicalComplex.Hom.isIso_of_components`).
  have hcomp : ∀ n : ℕ, IsIso ((colimMap (coeffContCochainNatTrans A H)).f n) :=
    fun n => colimMap_coeffContCochainNatTrans_degreewise_isIso A H hA hHc n
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **P4b — the degree-`n` homology of the coefficient colimit cochain map is an
iso (`prop:colim-finite`, `triviality:sylow` (2)).**

The degree-`n` homology `(homologyFunctorN n).map (…)` of the filtered colimit
(over `U ⭍ G`) of the coefficient continuous-cochain natural transformation
`coeffContCochainNatTrans A H` is an isomorphism.

Proof: the colimit cochain map `colimMap (coeffContCochainNatTrans A H)` is itself
an iso by P4a's `colimMap_coeffContCochainNatTrans_isIso` (routing through
`coeffColimMap` / `coeffColimMap_isIso`, `prop:colim-finite`), and the homology
functor `homologyFunctorN n` — being a functor — sends isos to isos
(`CategoryTheory.Functor.map_isIso`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem homology_colimMap_coeffContCochainNatTrans_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso ((homologyFunctorN (k := k) n).map (colimMap (coeffContCochainNatTrans A H))) := by
  -- The colimit cochain map is an iso (P4a); a functor preserves isos.
  have := colimMap_coeffContCochainNatTrans_isIso A H hA hHc
  infer_instance
end CoeffContCochainNatTransColim

end ContinuousCohomology
