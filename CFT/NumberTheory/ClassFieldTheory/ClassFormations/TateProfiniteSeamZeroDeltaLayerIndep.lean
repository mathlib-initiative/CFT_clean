/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteSeamZeroDelta


/-!
# Layer-independence of the integral degree-`0` profinite Tate seam boundary

This module proves the **well-definedness** (layer-independence) of the integral
degree-`0` seam connecting morphism `tateProfiniteSeamZeroDeltaHom`
(`CFT/ClassFormations/TateProfiniteSeamZeroDelta.lean`): although the definition
picks a trivialising open normal layer `U₀` (via `IsFixedBy S.Xᵢ U₀`), the
resulting morphism `Ĥ⁰(G, A'') ⟶ H¹(G, A')` does **not** depend on the choice of
`U₀`.  Concretely, at any deeper layer `L ≤ U₀` (which is a trivialising layer for
`S` as well, by `IsFixedBy.mono`) the boundary built at `L` agrees with the one
built at `U₀`:

    tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃
      = tateProfiniteSeamZeroDeltaHom S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL).

This is exactly the well-definedness flagged as "deferred to a proof child" at the
integral seam definition `tateProfiniteδSeam` (`TateLES.lean`).

## Proof

Both boundaries are of the form
`tateProfiniteπ S.X₃ 0 le_rfl U ≫ tateProfiniteδPSeamFixedLayer S hS U …`.

The proof is purely categorical (no elementwise / level-compactness argument):

* The profinite-limit projections satisfy `π_L ≫ transition_{L → U₀} = π_{U₀}`
  (`tateProfiniteπ_comp_transition`, the limit-cone compatibility), so it suffices
  to show the finite-layer identity
  `transition ≫ δfixed_{U₀} = δfixed_L`.
* That identity is the degree-`0/1` finite-layer deflate–boundary–inflate square
  `layerδ_eq_deflation_comp` (`TateLayerDeltaSquare.lean`), which rewrites the
  layer-`L` Tate boundary as `transition ≫ (δ_{U₀} ≫ tateInflationMapH1)`, together
  with the colimit-cocone compatibility
  `inflationMap ≫ colimit.ι_L = colimit.ι_{U₀}` (`colimit.w` on
  `finiteLayerSystem`), which cancels the degree-`1` inflation against the
  inflation-colimit inclusion legs.

-- blueprint.tex profinite-cohom:tate-les (integral seam δ, i = 0, layer-independence)
-- blueprint.tex cf:tate-les-lc (choice-independence of infl(seam class))
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

section SeamZeroDeltaLayerIndep

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **The degree-`1` inflation cancels against the inflation-colimit inclusion
legs.**  For `L ≤ U₀`, the finite-layer Tate `Ĥ¹` inflation `tateInflationMapH1`
`(U₀ → L)`, followed by the layer-`L` inflation-colimit inclusion into
`tateProfinite S.X₁ 1`, equals the layer-`U₀` inflation-colimit inclusion.  This is
the colimit-cocone compatibility (`colimit.w`) of `finiteLayerSystem`, whose
transition maps are exactly the inflation maps, after cancelling the comparison
isomorphisms `Ĥ¹ ≅ H¹`. -/
-- blueprint.tex profinite-cohom:tate-les (inflation ≫ inflation-colimit inclusion = inclusion)
theorem tateInflationMapH1_comp_layerInfl_tail (A' : Rep ℤ G)
    {L U₀ : OpenNormalSubgroup G} (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G)) :
    tateInflationMapH1 (A := A') hL
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' (L : Subgroup G)) 1).hom
        ≫ colimit.ι (finiteLayerSystem A' 1) (Opposite.op L)
        ≫ eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' (U₀ : Subgroup G)) 1).hom
        ≫ colimit.ι (finiteLayerSystem A' 1) (Opposite.op U₀)
        ≫ eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm := by
  -- The colimit-cocone compatibility of the inflation system.
  have hcol : inflationMap (A := A') hL 1
        ≫ colimit.ι (finiteLayerSystem A' 1) (Opposite.op L)
      = colimit.ι (finiteLayerSystem A' 1) (Opposite.op U₀) :=
    colimit.w (finiteLayerSystem A' 1) (homOfLE (show L ≤ U₀ from hL)).op
  rw [tateInflationMapH1]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, reassoc_of% hcol]

-- The `instances`-transparency relaxation is required because the shared middle
-- object of the deflation–boundary composition is spelled two defeq-but-distinct
-- ways (`(tateCohomologyFunctor 0).obj (Rep.quotientToInvariants S.X₃ U₀)` from the deflation
-- transition vs. `tateCohomology (S.map (QTI U₀)).X₃ 0` from the layer boundary);
-- reassociating the composition re-checks this junction at `instances`
-- transparency, which does not see through Mathlib's `Rep.quotientToInvariantsFunctor`
-- (annotated `upstream` in `dashboard/annotations.json`).
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal
-- retired.
/-- **The deflation transition intertwines the fixed-layer seam boundaries.**  For
`L ≤ U₀`, the degree-`0` deflation transition `Ĥ⁰(G/L, A''^L) ⟶ Ĥ⁰(G/U₀, A''^{U₀})`
followed by the fixed-`U₀`-layer seam boundary equals the fixed-`L`-layer seam
boundary. -/
-- blueprint.tex profinite-cohom:tate-les (transition ≫ δfixed_{U₀} = δfixed_L)
theorem tateProfiniteTransition_comp_δPSeamFixedLayer
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (L : OpenNormalSubgroup G)
    (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G)) :
    tateProfiniteTransition S.X₃ hL 0 (le_refl (0 : ℤ))
        ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃
      = tateProfiniteδPSeamFixedLayer S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) := by
  -- The finite-layer deflate–boundary–inflate square at `L ≤ U₀`.
  have hδ := layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ (Opposite.op ⟨L, hL⟩) hL
  simp only [layerDeflationTateZero] at hδ
  -- The layer-`L` Tate boundary is the same map whether the SES is trivialised at
  -- `L` or restricted from `U₀` (`ShortExact` is a `Prop`, hence proof-irrelevant).
  have hSES : TateCohomology.δ
        (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl) 0
      = TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ L hL) 0 := rfl
  simp only [tateProfiniteδPSeamFixedLayer]
  rw [hSES, hδ]
  simp only [Category.assoc]
  -- Strip the shared `transition` and `δ_{U₀}` legs; finish with the inflation
  -- cancellation lemma.
  refine congrArg _ ?_
  refine congrArg _ ?_
  exact (tateInflationMapH1_comp_layerInfl_tail S.X₁ hL).symm

/-- **Layer-independence of the integral degree-`0` seam boundary**
(`profinite-cohom:tate-les`, seam `i = 0`, well-definedness).  The integral seam
connecting morphism `tateProfiniteSeamZeroDeltaHom : Ĥ⁰(G, A'') ⟶ H¹(G, A')` does
not depend on the choice of trivialising open normal layer: at a deeper layer
`L ≤ U₀` it agrees with the one built at `U₀`.

This is exactly the well-definedness of the integral packaging deferred at
`tateProfiniteδSeam` (`TateLES.lean`). -/
-- blueprint.tex profinite-cohom:tate-les (integral seam δ, i = 0, layer-independence)
-- blueprint.tex cf:tate-les-lc (choice-independence of infl(seam class))
theorem tateProfiniteSeamZeroDeltaHom_layer_indep
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (L : OpenNormalSubgroup G)
    (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G)) :
    tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃
      = tateProfiniteSeamZeroDeltaHom S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) := by
  simp only [tateProfiniteSeamZeroDeltaHom]
  rw [← tateProfiniteπ_comp_transition S.X₃ 0 (le_refl (0 : ℤ)) hL, Category.assoc,
    tateProfiniteTransition_comp_δPSeamFixedLayer S hS U₀ h₁ h₂ h₃ L hL]

end SeamZeroDeltaLayerIndep

end ContinuousCohomology
