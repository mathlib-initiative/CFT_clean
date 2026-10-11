/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerCoefficients

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Part 7: the layer bridge Tate **morphism** (doubly-layered → single-layer)

This module builds the bridge *morphism* connecting the doubly-layered and
single-layer Tate-cohomology objects that the transport lemmas
`profinite-cohom-18-2-4-1-2-1` / `-2` need.  As established in `LayerBridge.lean`
(and the notes of `profinite-cohom-18-2-4-1-2-4`), the two objects are **not**
isomorphic: their coefficient modules `A^V ∩ A^{H ∩ U}` (doubly-layered) and
`A^{H ∩ U}` (single-layer) satisfy a *strict* inclusion in general, so no
`tateCohomologyIsoOfCompatiblePair` exists.  The transports only ever *compose*
this bridge on the tail of both sides, so what they need is a well-typed
**morphism**, not an iso.

The morphism is the composite of two genuine pieces:

1. the group-relabel iso `tateCohomologyIsoOfCompatiblePair (layerBridgeEquiv …).symm
   (Iso.refl …)` — same coefficient module `A^V ∩ A^{H ∩ U}`, identity on
   underlying `A`-vectors, only the acting group is relabelled from
   `↥(corLayerSubgroup H V) ⧸ …` to `↥H ⧸ (U.subgroupOf H)`; then
2. `(tateCohomologyFunctor i).map` of the coefficient-submodule **inclusion**
   `A^V ∩ A^{H ∩ U} ↪ A^{H ∩ U}` (a monomorphism, mirror of `coeffComparison` /
   `fixedInclRes`), a `Rep` morphism over the single-layer group.

## Main definitions

* `ContinuousCohomology.layerBridgeCoeffIncl` — the coefficient-submodule
  inclusion `Rep` morphism `A^V ∩ A^{H ∩ U} ↪ A^{H ∩ U}` over the single-layer
  group `↥H ⧸ (U.subgroupOf H)`, obtained from the doubly-layered coefficient by
  the group relabel `layerBridgeEquiv`.  Identity on underlying `A`-vectors.
* `ContinuousCohomology.layerBridgeTateHom` — the bridge Tate morphism, the
  composite of the group-relabel iso and `(tateCohomologyFunctor i).map` of
  `layerBridgeCoeffIncl`.

## Faithfulness

The group-relabel step is identity on underlying `A`-vectors (it is
`tateCohomologyIsoOfCompatiblePair` along a group iso with the *refl* coefficient
iso); the coefficient step is the genuine submodule inclusion `x ↦ ↑↑x` (the
double `Subtype` coercion `A^V ∩ A^{H ∩ U} ↪ A^V ↪ A`, corestricted to
`A^{H ∩ U}`), **not** a placeholder.  The membership of the image in `A^{H ∩ U}`
and the equivariance are the mathematical content of the second/third-isomorphism
identification; they are deferred to the proof task
`profinite-cohom-18-2-4-1-2-4-1-1`.
-/

@[expose] public section

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/Deflation.lean`).
noncomputable local instance instFintypeOfFiniteLayerBridgeTate (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

section LayerBridgeTate

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)
  {V U : Subgroup G} [V.Normal] [U.Normal] (hVU : V ≤ U)

/-- `U ∩ H` is normal in `H`. -/
instance layerBridge_subgroupOf_normal : ((U : Subgroup G).subgroupOf H).Normal :=
  (inferInstance : U.Normal).subgroupOf H

/-- `U/V` is normal in `G/V`. -/
instance layerBridge_quotOfQuot_normal : (quotOfQuot V U).Normal :=
  (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)

/-- `(U/V) ∩ (H/V)` is normal in `↥(corLayerSubgroup H V)`. -/
instance layerBridge_W_normal :
    ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).Normal :=
  (inferInstance : (quotOfQuot V U).Normal).subgroupOf (corLayerSubgroup H V)

/-- The doubly-layered coefficient representation, over the group
`↥(corLayerSubgroup H V) ⧸ ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))`.
Its underlying module is `A^V ∩ A^{H ∩ U}` (invariants of `A^V` under the image
of `U ⊓ H`). -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — doubly-layered coefficient
noncomputable abbrev doublyLayeredCoeff : Rep k
    (↥(corLayerSubgroup H V) ⧸
      ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))) :=
  Rep.quotientToInvariants (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V))
    ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))

/-- The single-layer coefficient representation `A^{H ∩ U}` over the group
`↥H ⧸ (U.subgroupOf H)`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — single-layer coefficient
noncomputable abbrev singleLayerCoeff : Rep k (↥H ⧸ ((U : Subgroup G).subgroupOf H)) :=
  Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)

/-- The doubly-layered coefficient, relabelled along `(layerBridgeEquiv …).symm`
to a representation of the single-layer group `↥H ⧸ (U.subgroupOf H)`.  Same
underlying module `A^V ∩ A^{H ∩ U}`, only the acting group is relabelled. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — group-relabelled coefficient
noncomputable abbrev doublyLayeredCoeffRelabel : Rep k (↥H ⧸ ((U : Subgroup G).subgroupOf H)) :=
  Rep.res (layerBridgeEquiv H V U hVU).symm.toMonoidHom (doublyLayeredCoeff A H)

/-- The inverse layer-bridge relabel on a class of `h : ↥H`: it lifts to the
corestriction-layer class of `corLayerEquiv H V (mk h)`.  This computes
`(layerBridgeEquiv …).symm` on generators, unfolding Noether's third-iso inverse
and `QuotientGroup.congr`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — inverse layer-bridge on classes
theorem layerBridgeEquiv_symm_mk (h : H) :
    (layerBridgeEquiv H V U hVU).symm (QuotientGroup.mk h)
      = QuotientGroup.mk (corLayerEquiv H V (QuotientGroup.mk h)) :=
  rfl

/-- The underlying linear map of the coefficient inclusion: the honest double
`Subtype` coercion `x ↦ ↑↑x` sending `A^V ∩ A^{H ∩ U}` into `A^{H ∩ U}`
(membership in `A^{H ∩ U}` deferred to the proof task). -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — coefficient inclusion (linear map)
noncomputable def layerBridgeCoeffLin :
    (doublyLayeredCoeffRelabel A H hVU).V →ₗ[k]
      (singleLayerCoeff (U := U) A H).V where
  toFun x :=
    ⟨(x.1.1 : A.V), by
      -- MEMBERSHIP: `x.1.1` is fixed by every `u ∈ U.subgroupOf H`.
      intro u
      -- Transport `u` into `W = (quotOfQuot V U).subgroupOf (corLayerSubgroup H V)`
      -- via `corLayerEquiv` and `corLayerEquiv_map_layer`.
      have hmem : (QuotientGroup.mk u.1 : ↥H ⧸ V.subgroupOf H)
          ∈ (U.subgroupOf H).map (QuotientGroup.mk' (V.subgroupOf H)) :=
        ⟨u.1, u.2, rfl⟩
      have hW : corLayerEquiv H V (QuotientGroup.mk u.1)
          ∈ (quotOfQuot V U).subgroupOf (corLayerSubgroup H V) := by
        rw [← corLayerEquiv_map_layer H V U hVU]
        exact Subgroup.mem_map_of_mem _ hmem
      -- Apply `x`'s invariance at that `W`-element; the action evaluates to
      -- `A.ρ (H.subtype u.1)` on `x.1.1` (via `subtype_comp_corLayerEquiv` /
      -- `restrictionQuotientMap`, all definitionally).
      have key := x.2 ⟨corLayerEquiv H V (QuotientGroup.mk u.1), hW⟩
      exact congrArg Subtype.val key
      ⟩
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl

/-- **The coefficient-submodule inclusion** `A^V ∩ A^{H ∩ U} ↪ A^{H ∩ U}` as a
`Rep` morphism over the single-layer group `↥H ⧸ (U.subgroupOf H)`, from the
group-relabelled doubly-layered coefficient into the single-layer coefficient.

Its underlying linear map is the honest double `Subtype` coercion `x ↦ ↑↑x`:
identity on underlying `A`-vectors, a **monomorphism, NOT an iso** (the inclusion
is strict in general — see the module docstring of `LayerCoefficients.lean`).
Equivariance is deferred to the proof task `profinite-cohom-18-2-4-1-2-4-1-1`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — coefficient inclusion of the bridge
noncomputable def layerBridgeCoeffIncl :
    doublyLayeredCoeffRelabel A H hVU ⟶ singleLayerCoeff A H :=
  Rep.ofHom
    ⟨layerBridgeCoeffLin A H hVU, fun g => by
      -- EQUIVARIANCE: reduce to the class of `h : ↥H`; both sides act on `x.1.1`
      -- by `A.ρ (H.subtype h)`.
      refine QuotientGroup.induction_on g fun h => ?_
      ext x
      -- Left side: the relabel along `(layerBridgeEquiv …).symm` sends the class
      -- of `h` to the corestriction-layer class of `corLayerEquiv H V (mk h)`
      -- (whose `G ⧸ V`-lift is `mk (H.subtype h)`), then the doubly-layered
      -- `quotientToInvariants` action evaluates to `A.ρ (H.subtype h) x.1.1`.
      -- Right side: the single-layer `quotientToInvariants` action lifting
      -- `mk h` to `h` gives the same.
      simp only [LinearMap.coe_comp, Function.comp_apply, Rep.res_obj_ρ,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, layerBridgeEquiv_symm_mk,
        Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
        LinearMap.coe_restrict_apply]
      rfl⟩

/-- Carrier lemma for `layerBridgeCoeffIncl`: on underlying `A`-vectors it is the double
`Subtype` coercion `x ↦ ↑↑x`.  Consumers should rewrite with this instead of unfolding
`layerBridgeCoeffIncl` / `layerBridgeCoeffLin`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — coefficient inclusion on carriers
@[simp]
theorem layerBridgeCoeffIncl_hom_apply_coe (x : (doublyLayeredCoeffRelabel A H hVU).V) :
    (((layerBridgeCoeffIncl A H hVU).hom.toLinearMap x : (singleLayerCoeff A H).V) : A.V)
      = ((x.1 : (Rep.quotientToInvariants A V).V) : A.V) :=
  rfl

/-- **The layer bridge Tate morphism** `Tate(doubly-layered) ⟶ Tate(single-layer)`
for `V ≤ U`.

It is the composite of:
1. the group-relabel iso `tateCohomologyIsoOfCompatiblePair (layerBridgeEquiv …).symm
   (Iso.refl …)` (identity on underlying `A`-vectors, relabelling the acting
   group), then
2. `(tateCohomologyFunctor i).map` of the coefficient inclusion
   `layerBridgeCoeffIncl` (the submodule inclusion `A^V ∩ A^{H ∩ U} ↪ A^{H ∩ U}`).

This is **not** an isomorphism (the coefficient step is a strict inclusion in
general); it is exactly the well-typed morphism the transports
`profinite-cohom-18-2-4-1-2-1` / `-2` compose on the tail of both sides. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — layer bridge Tate morphism
-- `@[implicit_reducible]`: a transparent two-factor composite (relabel iso `.hom` ≫ functor map).
@[implicit_reducible]
noncomputable def layerBridgeTateHom (i : ℤ)
    [Finite (↥(corLayerSubgroup H V) ⧸
      ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)))]
    [Finite (↥H ⧸ ((U : Subgroup G).subgroupOf H))] :
    (_root_.tateCohomologyFunctor i).obj (doublyLayeredCoeff (V := V) (U := U) A H) ⟶
      (_root_.tateCohomologyFunctor i).obj (singleLayerCoeff (U := U) A H) :=
  (tateCohomologyIsoOfCompatiblePair (layerBridgeEquiv H V U hVU).symm
      (Iso.refl (doublyLayeredCoeffRelabel A H hVU)) i).hom ≫
    (_root_.tateCohomologyFunctor i).map (layerBridgeCoeffIncl A H hVU)

end LayerBridgeTate

end ContinuousCohomology
