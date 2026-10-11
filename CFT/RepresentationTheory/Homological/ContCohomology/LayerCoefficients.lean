/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerIso

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit


/-!
# Part 7: coefficient comparison map `A^U ↪ (res A)^{H∩U}` along the layer iso

This module supplies the **coefficient comparison map** attached to the
second-isomorphism layer group iso `layerGroupEquiv H U : H/(H∩U) ≃* HU/U` of
`CFT/ProfiniteCohomology/LayerIso.lean`, for the profinite triviality node
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

## Faithfulness — this is *not* a term-wise iso

`A^U` (the `U`-fixed points) and `(res A)^{H∩U}` (the `(H∩U)`-fixed points) are
**not** isomorphic in general.  Since `H∩U ⊆ U`, one has only the inclusion
`A^U ⊆ A^{H∩U}` (anything fixed by all of `U` is a fortiori fixed by the smaller
group `H∩U`), and this inclusion is strict in general — e.g. for `G = (ℤ/2)²`,
`H` the diagonal and `U` one factor, `H∩U = 1` so `A^{H∩U} = A ⊋ A^U`.

What *is* true, and what the blueprint uses, is that the canonical equivariant
**inclusion** `A^U ↪ (res A)^{H∩U}` is a monomorphism of the two direct systems
whose colimits over `U` compute `Hⁿ(HU/U, …)` resp. `Hⁿ(H, A)`; passing to the
colimit turns this map of systems into the layer iso.  So the deliverable here is
the faithful equivariant *inclusion* (a mono), **not** a term-wise iso.

## Main definitions

* `ContinuousCohomology.coeffComparison A H U` — the equivariant inclusion
  `A^U ↪ (res A)^{H∩U}`, packaged as a morphism in `Rep k (layerHom H U).range`
  from the `HU/U`-module `A^U` (restricted along `HU/U ↪ G ⧸ U`) to the
  `H/(H∩U)`-module `(res A)^{H∩U}` transported to `HU/U` via
  `(layerGroupEquiv H U).symm`.
* `ContinuousCohomology.coeffComparison_injective` — its underlying map is
  injective, i.e. it is a monomorphism (it is the map of a direct system, not an
  iso).

## Reuse

The submodule inclusion `A^U ⊆ (res A)^{H∩U}` is `invariants_le_res`
(`CFT/ProfiniteCohomology/RestrictionLimit.lean`); the layer group iso is
`layerGroupEquiv` (`CFT/ProfiniteCohomology/LayerIso.lean`); the fixed-layer
module is Mathlib's `Rep.quotientToInvariants`.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

section Coefficients

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  (A : Rep k G) (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- `layerGroupEquiv H U` sends the class `[h]` of `h : ↥H` to the range element
`⟨layerHom H U h, ⟨h, rfl⟩⟩ = [↑h] ∈ HU/U`.  This is a definitional unfolding of
the Noether first-isomorphism map `quotientKerEquivRange` composed with the
subgroup-equality transport `quotientMulEquivOfEq`. -/
-- blueprint.tex triviality:sylow (2) (the layer iso on classes)
theorem layerGroupEquiv_mk (h : ↥H) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (layerGroupEquiv H U) (QuotientGroup.mk h) = ⟨layerHom H U h, ⟨h, rfl⟩⟩ :=
  rfl

/-- Consequently `(layerGroupEquiv H U).symm` sends the range element `[↑h]` back
to the class `[h]`. -/
-- blueprint.tex triviality:sylow (2) (the inverse layer iso on classes)
theorem layerGroupEquiv_symm_mk (h : ↥H) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (layerGroupEquiv H U).symm ⟨layerHom H U h, ⟨h, rfl⟩⟩ = QuotientGroup.mk h :=
  (layerGroupEquiv H U).symm_apply_eq.mpr (layerGroupEquiv_mk H U h).symm

/-- **Coefficient comparison map** for the second-isomorphism layer iso
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

The canonical equivariant inclusion `A^U ↪ (res A)^{H∩U}`, packaged as a morphism
in `Rep k (layerHom H U).range`:

* source: the `HU/U`-module `A^U`, i.e. `Rep.quotientToInvariants A U` restricted along the
  inclusion `HU/U = (layerHom H U).range ↪ G ⧸ U`;
* target: the `H/(H∩U)`-module `(res A)^{H∩U}` transported to `HU/U` along the
  layer iso `(layerGroupEquiv H U).symm`.

Its underlying `k`-linear map is the fixed-submodule inclusion
`Submodule.inclusion invariants_le_res` (`A^U ⊆ A^{H∩U}`).  Equivariance holds
because, on the class `[↑h]` (`h ∈ H`), both actions are `A.ρ (↑h)` — the source
acts through `HU/U ↪ G ⧸ U` by lifting `[↑h]` to `↑h`, and the target acts through
`(layerGroupEquiv H U).symm [↑h] = [h]` by lifting `[h]` to `h`, giving the same
`A.ρ (↑h)`.

**This is a monomorphism, NOT an isomorphism** (see the module docstring):
`A^U ⊊ (res A)^{H∩U}` in general.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal. -/
-- blueprint.tex triviality:sylow (2) (coefficient map of the direct system A^U ↪ (res A)^{H∩U})
@[implicit_reducible]
noncomputable def coeffComparison :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G)) ⟶
      Rep.res (layerGroupEquiv H U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun q => by
    obtain ⟨q, h, rfl⟩ := q
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, layerGroupEquiv_symm_mk]
    rfl⟩

/-- The coefficient comparison map is a **monomorphism**: its underlying map is
injective (it is the fixed-submodule inclusion `A^U ⊆ (res A)^{H∩U}`).  It is
*not* an isomorphism — the inclusion is strict in general (module docstring). -/
-- blueprint.tex triviality:sylow (2) (the coefficient map is a mono, not an iso)
theorem coeffComparison_injective :
    Function.Injective (coeffComparison A H U).hom.toLinearMap :=
  Submodule.inclusion_injective invariants_le_res

end Coefficients

end ContinuousCohomology
