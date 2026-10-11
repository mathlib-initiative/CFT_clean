/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerCoefficients


/-!
# Part 7: group-cohomology layer transport map along the second-isomorphism iso

This module builds the **ordinary group-cohomology layer transport map**

`Hⁿ(HU/U, A^U) ⟶ Hⁿ(H/(H∩U), (res A)^{H∩U})`

for the profinite triviality node (`triviality:sylow` clause (2), citing
`prop:colim-finite`).  Both layer groups `HU/U = (layerHom H U).range` and
`H/(H∩U)` are finite, so the map is stated at the level of ordinary
`groupCohomology`; the continuous lift is the sibling task
`triviality-2-3-2-2-3-3-2`.

## Faithfulness — this is a MAP, not a term-wise iso

The two coefficient modules `A^U` and `(res A)^{H∩U}` are **not** isomorphic
term-wise; there is only the strict-in-general equivariant inclusion
`A^U ↪ (res A)^{H∩U}` supplied by `coeffComparison`
(`CFT/ProfiniteCohomology/LayerCoefficients.lean`).  Accordingly the transport
map defined here is the map on cohomology induced by that coefficient inclusion
together with the layer group iso; it is the coefficient map of the direct
system over `U` and becomes an isomorphism only after passing to the colimit
over `U` (handled by `triviality-2-3-2-2`).  **Do not** read `layerTransportMap`
as a term-wise iso.

## Main definitions

* `ContinuousCohomology.transportCoeff A H U` — the equivariant coefficient
  morphism `φ : Rep.res (layerGroupEquiv H U) (A^U) ⟶ (res A)^{H∩U}`, i.e. the
  same fixed-submodule inclusion `Submodule.inclusion invariants_le_res` but with
  the layer iso oriented forwards (`H/(H∩U) →* HU/U`) so that it can feed
  `groupCohomology.map`.
* `ContinuousCohomology.layerTransportMap A H U n` — the induced MAP
  `Hⁿ(HU/U, A^U) ⟶ Hⁿ(H/(H∩U), (res A)^{H∩U})`, via `groupCohomology.map` applied
  to `f := (layerGroupEquiv H U).toMonoidHom` and `φ := transportCoeff A H U`.

## Reuse

The layer group iso `layerGroupEquiv` and `layerHom` come from
`CFT/ProfiniteCohomology/LayerIso.lean`; the coefficient inclusion
`invariants_le_res` from `CFT/ProfiniteCohomology/RestrictionLimit.lean`; the
fixed-layer module is Mathlib's `Rep.quotientToInvariants`;
`groupCohomology.map` from
`Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`.
The coefficient inclusion itself (as a mono, not an iso) is `coeffComparison`
from `CFT/ProfiniteCohomology/LayerCoefficients.lean`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section Transport

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  (A : Rep k G) (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- **Coefficient morphism of the layer transport map**, with the second-iso
layer group iso oriented forwards (`f := layerGroupEquiv H U : H/(H∩U) →* HU/U`),
so it can be fed to `groupCohomology.map`.

It is the same fixed-submodule inclusion `A^U ↪ (res A)^{H∩U}` as
`coeffComparison`, but presented as

`φ : Rep.res f (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A U)) ⟶
     Rep.quotientToInvariants (Rep.res H.subtype A) ((U:Subgroup G).subgroupOf H)`.

Equivariance holds because on the class `[h]` (`h ∈ H`) both sides act by
`A.ρ ↑h`: the source acts through `f [h] = [↑h] ∈ HU/U ↪ G ⧸ U`, and the target
through the `(H∩U)`-quotient action `(res A).ρ h = A.ρ ↑h`.

**This is a monomorphism of the direct system, NOT a term-wise iso** (module
docstring): `A^U ⊊ (res A)^{H∩U}` in general.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal (the same shape as `fixedInclRes`); consumers read
`(transportCoeff A H U).hom x` as `x` without a transparency seam. -/
-- blueprint.tex triviality:sylow (2) (coefficient map of the direct system, forward-oriented)
@[implicit_reducible]
noncomputable def transportCoeff :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    Rep.res (layerGroupEquiv H U).toMonoidHom
        (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G))) ⟶
      Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- **Group-cohomology layer transport map** (`triviality:sylow` clause (2),
citing `prop:colim-finite`):
`Hⁿ(HU/U, A^U) ⟶ Hⁿ(H/(H∩U), (res A)^{H∩U})`.

Both layer groups are finite, so this is stated on ordinary `groupCohomology`.
It is built from the layer group iso `f := layerGroupEquiv H U : H/(H∩U) →* HU/U`
and the equivariant coefficient inclusion `transportCoeff A H U` via
`groupCohomology.map`.

**This is the coefficient MAP of the direct system, NOT a term-wise iso.**  The
underlying coefficient morphism (`transportCoeff`, equivalently `coeffComparison`)
is a strict monomorphism in general; the transport map becomes an isomorphism
only after passing to the colimit over `U` (see `triviality-2-3-2-2`).  The
continuous lift is the sibling `triviality-2-3-2-2-3-3-2`. -/
-- blueprint.tex triviality:sylow (2) (the layer transport MAP on cohomology, not a term-wise iso)
@[implicit_reducible]
noncomputable def layerTransportMap (n : ℕ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    groupCohomology
        (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G))) n ⟶
      groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) n :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportCoeff A H U) n

end Transport

end ContinuousCohomology
