/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerIso


/-!
# Part 7: conjugation form of the continuous per-layer restriction

This module reconciles the H-side continuous finite-layer restriction
`continuousLayerRes` (`CFT/ProfiniteCohomology/ContinuousRestriction.lean`), built
directly at the cochain level, with the `fgc`-conjugated form used to *define* the
continuous layer transport map `continuousLayerTransportMap`
(`CFT/ProfiniteCohomology/LayerTransportCont.lean`):

    (forgetTopModuleCat k).map (continuousLayerRes A H n W₀)
      = forget(H(e₀.hom)) ≫ (finiteGroupCohomologyIso (Rep.quotientToInvariants A W₀) n).hom
        ≫ layerRes A H W₀ n
        ≫ (finiteGroupCohomologyIso (Rep.quotientToInvariants (res A) (H∩W₀)) n).inv
        ≫ forget(H(e₁.inv))

where `e₀`, `e₁` are the relabelling isos `relInvariantsDiscreteModelIso` between the layer
`(relInvariantsFunctor k W₀).obj (discreteModel A)` and `discreteModel (A^{W₀})` (at
`port-source` these were definitional equalities).

## Reuse

The whole content is the group-hom naturality of the finite continuous↔ordinary
comparison `finiteGroupCohomologyIso_groupHom_naturality`
(`FiniteGroupCohomology.lean`), instantiated at the layer restriction group hom
`restrictionQuotientMap H W₀` and coefficient inclusion `fixedInclRes`
(`RestrictionLimit.lean`), whose homogeneous-side avatar is
`continuousCoeffLayerRes` (`ContinuousRestriction.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b) (conjugation form of continuous restriction)
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology ContinuousCohomology

namespace ContinuousCohomology

universe u

section ContinuousRestrictionConjugation

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) (n : ℕ) (W₀ : OpenNormalSubgroup G)

/-- The finite quotient `G ⧸ W₀` is discrete (`W₀` open). -/
instance : DiscreteTopology (G ⧸ (W₀ : Subgroup G)) :=
  QuotientGroup.discreteTopology_iff.mpr W₀.isOpen'

/-- The layer group `↥H ⧸ (H ∩ W₀)` is discrete (`H ∩ W₀` open in `H`). -/
instance : DiscreteTopology (↥H ⧸ (W₀ : Subgroup G).subgroupOf H) :=
  QuotientGroup.discreteTopology_iff.mpr (restrictionONS H W₀).isOpen'

omit [TotallyDisconnectedSpace G] in
/-- **Conjugation form of the continuous per-layer restriction.** The forgotten
continuous restriction `continuousLayerRes A H n W₀` equals the ordinary
finite-layer restriction `layerRes A H W₀ n` conjugated by the finite
continuous↔ordinary comparison `finiteGroupCohomologyIso` on source and target.
This matches how `continuousLayerTransportMap` is defined, so it lets the H-side
continuous restriction be reconciled with the transport-map packaging.

It is a direct instance of the group-hom naturality of `finiteGroupCohomologyIso`
(`finiteGroupCohomologyIso_groupHom_naturality`) at the layer group hom
`restrictionQuotientMap H W₀`, its homogeneous coefficient map
`continuousCoeffLayerRes A H W₀`, and the inhomogeneous coefficient inclusion
`fixedInclRes`; the two coefficient maps are the same submodule inclusion
`A^{W₀} ↪ A^{H∩W₀}`, so their pointwise-agreement hypothesis is `rfl`.

Reshape (`tasks/sources/CONTCOHOM_TOPREP.md` §2): at `port-source` the finite layer
`fixedRepTop A W₀` was definitionally `discreteModel (fixedRep A W₀)`, so the comparison
isos composed with `continuousLayerRes` directly. On Mathlib's `TopRep` API the layer is
`(relInvariantsFunctor k W₀).obj (discreteModel A)`, a genuinely different carrier, related to
`discreteModel (Rep.quotientToInvariants A W₀)` by the relabelling iso
`relInvariantsDiscreteModelIso` (identity on vectors, `ColimitBridge.lean`); the statement
therefore conjugates by its image under `ContinuousCohomology.functor` on both ends. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (conjugation form of continuous restriction)
theorem forget_continuousLayerRes_eq_conj :
    (forgetTopModuleCat k).map (continuousLayerRes A H n W₀)
      = (forgetTopModuleCat k).map ((ContinuousCohomology.functor k (G ⧸ (W₀ : Subgroup G)) n).map
            (relInvariantsDiscreteModelIso A (W₀ : Subgroup G)).hom)
        ≫ (finiteGroupCohomologyIso (Rep.quotientToInvariants A (W₀ : Subgroup G)) n).hom
        ≫ layerRes A H (W₀ : Subgroup G) n
        ≫ (finiteGroupCohomologyIso
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((W₀ : Subgroup G).subgroupOf H)) n).inv
        ≫ (forgetTopModuleCat k).map
            ((ContinuousCohomology.functor k (↥H ⧸ (W₀ : Subgroup G).subgroupOf H) n).map
              (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
                ((W₀ : Subgroup G).subgroupOf H)).inv) := by
  -- Length (~45 lines): necessary in substance — at `port-source` this was a 15-line instance
  -- of `finiteGroupCohomologyIso_groupHom_naturality`; the reshape adds the two relabelling isos
  -- `relInvariantsDiscreteModelIso`, which must be threaded through the coefficient map
  -- (`cfHom`, whose type is spelled out) and cancelled on cohomology (`hL`, `h2`). No general
  -- lemma worth extracting: `map_comp_map_congr` (ContinuousRestriction) already is the reusable
  -- step, and the rest is one-off bookkeeping. The construction question is the reshape itself
  -- (the layer is no longer definitionally a discrete model); strategy not circular.
  have : (W₀ : Subgroup G).Normal := W₀.isNormal'
  have : ((W₀ : Subgroup G).subgroupOf H).Normal := W₀.isNormal'.subgroupOf H
  set e₀ := relInvariantsDiscreteModelIso A (W₀ : Subgroup G)
  set e₁ := relInvariantsDiscreteModelIso (Rep.res H.subtype A) ((W₀ : Subgroup G).subgroupOf H)
  -- The homogeneous coefficient map between the two discrete models: the coefficient
  -- inclusion `continuousCoeffLayerRes` conjugated by the two relabelling isos. On vectors all
  -- three are the identity of `A`, so it agrees with the inhomogeneous `fixedInclRes`.
  let cfHom : TopRep.res (restrictionQuotientMap H (W₀ : Subgroup G))
        (discreteModel (Rep.quotientToInvariants A (W₀ : Subgroup G))) ⟶
      discreteModel (Rep.quotientToInvariants (Rep.res H.subtype A)
        ((W₀ : Subgroup G).subgroupOf H)) :=
    (TopRep.resFunctor (restrictionQuotientMap H (W₀ : Subgroup G))).map e₀.inv ≫
      continuousCoeffLayerRes A H W₀ ≫ e₁.hom
  have hcf : ∀ a : Rep.quotientToInvariants A (W₀ : Subgroup G),
      (fixedInclRes (A := A) (H := H) (U := (W₀ : Subgroup G))).hom a = cfHom.hom a :=
    fun _ => rfl
  have hnat := finiteGroupCohomologyIso_groupHom_naturality
    (Rep.quotientToInvariants A (W₀ : Subgroup G))
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((W₀ : Subgroup G).subgroupOf H))
    (restrictionQuotientMap H (W₀ : Subgroup G)) continuous_of_discreteTopology
    cfHom fixedInclRes hcf n
  -- On continuous cohomology, the conjugated coefficient map is `continuousLayerRes`
  -- conjugated by the two relabelling isos.
  have hL : ContinuousCohomology.map ⟨restrictionQuotientMap H (W₀ : Subgroup G),
        continuous_of_discreteTopology⟩ cfHom n ≫
        (ContinuousCohomology.functor k _ n).map e₁.inv =
      (ContinuousCohomology.functor k _ n).map e₀.inv ≫ continuousLayerRes A H n W₀ := by
    -- The group homs are given explicitly: unifying `↑?φ₁ =?= restrictionQuotientMap H W₀`
    -- (a coercion of a metavariable) times out.
    refine map_comp_map_congr
      (φ₁ := ⟨restrictionQuotientMap H (W₀ : Subgroup G), continuous_of_discreteTopology⟩)
      (ψ₁ := ContinuousMonoidHom.id _) (φ₂ := ContinuousMonoidHom.id _)
      (ψ₂ := contRestrictionQuotientMap H W₀) (f₁ := cfHom) (f₂ := e₀.inv)
      (g₂ := continuousCoeffLayerRes A H W₀) (ContinuousMonoidHom.ext fun _ => rfl) ?_ n
    exact ContinuousLinearMap.ext fun _ => rfl
  have h2 : continuousLayerRes A H n W₀ =
      (ContinuousCohomology.functor k _ n).map e₀.hom ≫
        ContinuousCohomology.map ⟨restrictionQuotientMap H (W₀ : Subgroup G),
          continuous_of_discreteTopology⟩ cfHom n ≫
        (ContinuousCohomology.functor k _ n).map e₁.inv := by
    rw [hL, ← Functor.map_comp_assoc, e₀.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [layerRes]
  rw [h2, Functor.map_comp, Functor.map_comp, (Iso.eq_comp_inv _).mpr hnat]
  simp only [Category.assoc]

end ContinuousRestrictionConjugation

end ContinuousCohomology
