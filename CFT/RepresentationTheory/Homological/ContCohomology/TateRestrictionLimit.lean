/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup


/-!
# Part 7: per-layer Tate restriction (deflation-limit regime, `i ≤ 0`)

This module builds Deliverable 1 of `profinite-cohom-18-2`: the **finite-layer
Tate restriction**

  `Ĥⁱ(G/U, A^U) ⟶ Ĥⁱ(H/(H∩U), A^{H∩U})`   (`U ⊴ G` open normal, `i ≤ 0`)

the Tate-cohomology analogue of the ordinary finite-layer restriction `layerRes`
(`RestrictionLimit.lean`). It is the component data of the profinite Tate
restriction morphism `tateProfiniteRes A H i` (`i ≤ 0`).

## Construction

There is no general Tate change-of-group map along an arbitrary group
homomorphism, so — exactly as suggested by the parent task — we factor the
finite-layer map through the image of the *injective* layer map
`restrictionQuotientMap H U : H/(H∩U) →* G/U` (`RestrictionLimit.lean`):

* `restrictionQuotientMap H U` is injective (`restrictionQuotientMap_injective`,
  `CorestrictionLimit.lean`), so it corestricts to a group isomorphism
  `corLayerEquiv H U : H/(H∩U) ≃* K`, where `K = corLayerSubgroup H U ⊆ G/U` is
  its image, a subgroup of the *finite* group `G/U`.
* We take the **subgroup Tate restriction** `TateCohomology.tateRes` to `K ≤ G/U`
  (`Ĥⁱ(G/U, A^U) ⟶ Ĥⁱ(K, (A^U)|_K)`), transport across the group iso
  `corLayerEquiv H U` with the group-relabeling isomorphism
  `tateCohomologyIsoOfCompatiblePair` (identity coefficient, since the coefficient
  module is untouched by the relabeling), and finally apply the coefficient
  inclusion `A^U ↪ A^{H∩U}` (`fixedInclRes`) through the Tate cohomology functor.

This mirrors how `tateProfiniteTransition` (`Tate.lean`) composes `deflation`
with `tateCohomologyIsoOfCompatiblePair`.

## Main definitions

* `ContinuousCohomology.tateLayerRelabelIso` — the group-relabeling coefficient
  isomorphism `(A^U)|_K` (pulled back along `corLayerEquiv H U`) `≅ (A^U)` pulled
  back along `restrictionQuotientMap H U`; identity on underlying vectors.
* `ContinuousCohomology.tateLayerRes` — the per-layer Tate restriction
  `Ĥⁱ(G/U, A^U) ⟶ Ĥⁱ(H/(H∩U), A^{H∩U})` for `i ≤ 0`.

## Reuse

`restrictionQuotientMap` / `fixedInclRes` (`RestrictionLimit.lean`),
`corLayerSubgroup` / `corLayerEquiv` / `restrictionQuotientMap_injective`
(`CorestrictionLimit.lean`), `TateCohomology.tateRes` (`TateChangeOfGroup.lean`)
and `TateCohomology.tateCohomologyIsoOfCompatiblePair` (`TateGroupIso.lean`). No
restriction/coefficient piece is redefined here.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

section TateRestriction

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- The finite quotient `H/(H∩U)` is finite: `restrictionQuotientMap H U`
injects it into the finite group `G/U`. -/
noncomputable instance instFintypeQuotientSubgroupOf (U : OpenNormalSubgroup G) :
    Fintype (H ⧸ (U : Subgroup G).subgroupOf H) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  -- [Finite refactor] route through the canonical `Fintype.ofFinite` (rather than
  -- `Fintype.ofInjective`) so this named instance reduces to the SAME `Fintype` term
  -- the migrated `TateCohomology.tateCohomology`/`tateComplex` wrappers bake for this
  -- H-quotient; otherwise every downstream site that threads this instance next to a
  -- migrated Tate object hits a (subsingleton) `Fintype` data diamond.
  haveI : Finite (H ⧸ (U : Subgroup G).subgroupOf H) :=
    Finite.of_injective _
      (restrictionQuotientMap_injective (H := H) (U := (U : Subgroup G)))
  exact Fintype.ofFinite _

/-- **Group-relabeling coefficient isomorphism** for the per-layer Tate
restriction. The coefficient module `A^U` restricted to the image subgroup
`K = corLayerSubgroup H U` and then pulled back along the group iso
`corLayerEquiv H U : H/(H∩U) ≃* K` agrees, on the nose, with `A^U` pulled back
along the injective layer map `restrictionQuotientMap H U : H/(H∩U) →* G/U`.
Its underlying linear map is the identity, since
`(corLayerSubgroup H U).subtype ∘ corLayerEquiv H U = restrictionQuotientMap H U`
(`subtype_comp_corLayerEquiv`). This is the coefficient input to
`tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (relabeling `H/(H∩U) ≅ K`)
noncomputable def tateLayerRelabelIso {U : Subgroup G} [U.Normal] :
    Rep.res (corLayerEquiv H U).toMonoidHom
        (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)) ≅
      Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U) :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k (Rep.quotientToInvariants A U).V) <| by
    intro g
    ext x
    rfl

section RelabelApply

variable (K U : Subgroup G) [U.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `tateLayerRelabelIso` is the identity on underlying vectors: the intended unfolding point
of the relabelling iso, so that its consumers rewrite instead of unfolding it. -/
theorem tateLayerRelabelIso_hom_hom_apply (v : (Rep.quotientToInvariants A U).V) :
    (tateLayerRelabelIso A K (U := U)).hom.hom v = v :=
  rfl

end RelabelApply

/-- **Per-layer Tate restriction** `Ĥⁱ(G/U, A^U) ⟶ Ĥⁱ(H/(H∩U), A^{H∩U})` for open
normal `U ⊴ G` and `i ≤ 0` (Deliverable 1 of `profinite-cohom-18-2`), the
Tate-cohomology analogue of `layerRes`.

It is the composite of the subgroup Tate restriction `TateCohomology.tateRes` to
the image `K = corLayerSubgroup H U ⊆ G/U`, the group-relabeling transport
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U) (tateLayerRelabelIso …)`
identifying `Ĥⁱ(K, (A^U)|_K) ≅ Ĥⁱ(H/(H∩U), (A^U)|_{H/(H∩U)})`, and the coefficient
inclusion `A^U ↪ A^{H∩U}` (`fixedInclRes`) applied through the Tate cohomology
functor. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (finite-layer Tate restriction, i ≤ 0)
noncomputable def tateLayerRes (U : OpenNormalSubgroup G) (i : ℤ) (_hi : i ≤ 0) :
    (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G)) ⟶
      (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Fintype ↥(corLayerSubgroup H (U : Subgroup G)) := Fintype.ofFinite _
  -- The composite's `tateCohomologyIsoOfCompatiblePair` leg lands in the
  -- `TateCohomology.tateCohomology` wrapper, which bakes `Fintype.ofFinite` for the
  -- H-quotient `↥H ⧸ (U).subgroupOf H`, whereas the declared codomain synthesizes
  -- the file's named `instFintypeQuotientSubgroupOf`. `Fintype` is data, so these
  -- are a genuine (subsingleton) instance diamond and forcing the ambient
  -- `isDefEq` to cross it diverges (`whnf`/`isDefEq` timeout, ELABORATION P6).
  -- Carry the object identity as an explicit `eqToHom` seam (a `Subsingleton.elim`
  -- on the `Fintype`) so no heavy `isDefEq` on the raw Tate object is required and
  -- the declared codomain (hence every downstream composition) is unchanged.
  refine (tateRes (Rep.quotientToInvariants A (U : Subgroup G))
      (corLayerSubgroup H (U : Subgroup G)) i
    ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
        (tateLayerRelabelIso A H) i).hom
    ≫ (@_root_.tateCohomologyFunctor k (↥H ⧸ (U : Subgroup G).subgroupOf H) _ _
        (Fintype.ofFinite _) i).map fixedInclRes) ≫ eqToHom ?_
  refine congrArg
    (fun ft => (@_root_.tateCohomologyFunctor k (↥H ⧸ (U : Subgroup G).subgroupOf H) _ _ ft i).obj
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))) ?_
  exact Subsingleton.elim _ _

end TateRestriction

end ContinuousCohomology
