/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormFlexibleFamily

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Part 9: projection naturality of the flexibility isomorphism

Task `class-formations-6-1-2` (family 2, building block).  This module records the
core **projection-naturality** identity for the flexibility isomorphism
`flexibility` (`TateLES.lean`, blueprint `\label{cf:flexibility}`), the identity
that lets the `limit.hom_ext` projections of the composite-zero glue of
`class-formations-6-1` be rewritten layer by layer.

For a level-compact `A` with a `FlexibleFamily A` and `i ≤ -1`, the flexibility
isomorphism `Θⁱ(G, A) ≅ varprojlim_U Θⁱ(G/U, A(U))` is the inverse of the
comparison morphism `flexibilityComparison` induced by the layerwise inclusions
`A(U) ⊆ A^U`.  Postcomposing its `.hom` with the flexibility-limit projection
`flexibilityLimitπ U` and the layerwise inclusion `map (inclusion U)` recovers
exactly the profinite Tate-limit projection `tateProfiniteπ A i U`:

  `(flexibility hlc F hi).hom ≫ flexibilityLimitπ i hi U ≫ map (inclusion U)`
    `= tateProfiniteπ A i U`.

This is the incarnation-independent core of the "projection naturality of
`tateProfiniteMap`" required for family 2: composed with the coefficient
functoriality `tateProfiniteMap_comp_π`, it moves the flexibility projections
onto the profinite Tate projections, where the coefficient-map naturality is
available.

## Reuse

`flexibility` (`TateLES.lean`); `FlexibleFamily.flexibilityLimitπ`,
`FlexibleFamily.flexibilityComparison`,
`FlexibleFamily.flexibilityLimitπ_comp_inclusion` (`RestrictedDeflationTransition.lean`);
`ContinuousCohomology.tateProfiniteπ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A : Rep k G}

/-- **Projection-naturality core of the flexibility isomorphism**
(blueprint `\label{cf:flexibility}`).  Postcomposing the flexibility isomorphism
`(flexibility hlc F hi).hom : Θⁱ(G,A) ⟶ varprojlim_U Θⁱ(G/U, A(U))` with the
flexibility-limit projection `flexibilityLimitπ i hi U` and the layerwise
inclusion `A(U) ⊆ A^U` recovers the profinite Tate-limit projection
`tateProfiniteπ A i U`.

Proof: `(flexibility hlc F hi).hom` is by definition `inv (flexibilityComparison)`
(the `.hom` of `(asIso flexibilityComparison).symm`), so it satisfies
`(flexibility hlc F hi).hom ≫ flexibilityComparison = 𝟙` (it is `hom ≫ inv`).
The cone-leg identity `flexibilityLimitπ_comp_inclusion` rewrites
`flexibilityLimitπ U ≫ map (inclusion U)` as `flexibilityComparison ≫ tateProfiniteπ U`,
and the `hom ≫ inv = 𝟙` cancellation finishes. -/
-- blueprint.tex cf:flexibility (projection naturality: `flexibility.hom` recovers `tateProfiniteπ`)
theorem flexibility_hom_comp_flexibilityLimitπ_comp_inclusion
    (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1)
    (U : OpenNormalSubgroup G) :
    (flexibility hlc F hcl hi).hom ≫ F.flexibilityLimitπ i hi U
        ≫ (tateCohomologyFunctor i).map (F.inclusion U)
      = tateProfiniteπ A i (by omega) U := by
  -- `(flexibility hlc F hcl hi).hom ≫ flexibilityComparison = 𝟙`: the
  -- flexibility iso's `.inv` is `flexibilityComparison` (`flexibility_inv`).
  rw [F.flexibilityLimitπ_comp_inclusion i hi U, ← flexibility_inv hlc F hcl hi,
    Iso.hom_inv_id_assoc]

/-- **Coefficient-threaded projection-naturality of `tateProfiniteMap`**
(blueprint `\label{cf:flexibility}`, threaded with
`\label{profinite-cohom:tate-profinite}`).  Threading a coefficient map
`f : A ⟶ B` through the target's flexibility projection recovers the profinite
Tate projection of the source followed by the induced finite-layer map at `U`.

This is the exact per-`U` shape the `class-formations-6-1` composite-zero glue
reduces to: composing the incarnation-independent core
`flexibility_hom_comp_flexibilityLimitπ_comp_inclusion` (which rewrites the
target's flexibility projection into `tateProfiniteπ B i U`) with the coefficient
functoriality `tateProfiniteMap_comp_π` (`TateFunctor.lean`) moves the induced
layer map `(tateCohomologyFunctor i).map (fixedRepMap A B f U)` onto the source
projection `tateProfiniteπ A i U`. -/
-- blueprint.tex cf:flexibility (coefficient-threaded projection naturality)
-- blueprint.tex profinite-cohom:tate-profinite (tateProfiniteMap compatible with π)
theorem tateProfiniteMap_comp_flexibility_hom_comp_flexibilityLimitπ_comp_inclusion
    (A B : Rep k G) (f : A ⟶ B) (hlc : IsLevelCompact B) (F : FlexibleFamily B)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (U : OpenNormalSubgroup G) :
    tateProfiniteMap A B f i ≫ (flexibility hlc F hcl hi).hom
        ≫ F.flexibilityLimitπ i hi U
        ≫ (tateCohomologyFunctor i).map (F.inclusion U)
      = tateProfiniteπ A i (by omega) U
        ≫ (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G)) := by
  rw [flexibility_hom_comp_flexibilityLimitπ_comp_inclusion hlc F hcl hi U,
    tateProfiniteMap_comp_π]

/-- Deliverable 1 (`class-formations-6-1-2-1`): the univNorm/source-side
instance, threading `j : A ⟶ A''` through the `univNormFamily A''` flexibility
projection at each layer `U`.  This is the shape the `tateLESMapj ≫ tateδLES = 0`
glue of `class-formations-6-1` consumes on the `n ≤ -1` branch (and, at `i = -1`,
the source side of the `tateδZero` branch, whose source flexibility is the
ordinary `flexibility hA'' (univNormFamily A'') (-1)`). -/
-- blueprint.tex cf:tate-les-lc(i) (source-side projection naturality of j)
theorem tateProfiniteMap_j_comp_univNormFlexibility_projection
    (A A'' : Rep k G) (j : A ⟶ A'') (hA'' : IsLevelCompact A'')
    {n : ℤ} (hn : n ≤ -1) (U : OpenNormalSubgroup G) :
    tateProfiniteMap A A'' j n
        ≫ (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (univNormFamily A'').flexibilityLimitπ n hn U
        ≫ (tateCohomologyFunctor n).map ((univNormFamily A'').inclusion U)
      = tateProfiniteπ A n (by omega) U
        ≫ (_root_.tateCohomologyFunctor n).map (fixedRepMap A A'' j (U : Subgroup G)) :=
  tateProfiniteMap_comp_flexibility_hom_comp_flexibilityLimitπ_comp_inclusion
    A A'' j hA'' (univNormFamily A'') (fun V => layerUniversalNorms_isClosed hA'' V) hn U

/-- Deliverable 2 (`class-formations-6-1-2-1`): the residual/`A' → A`-side
instance, threading `i : A' ⟶ A` through the target's flexibility projection at
each layer `U`.  This is the shape the `tateδLES ≫ tateLESMapι = 0` glue of
`class-formations-6-1` consumes when the target `tateProfinite A (n+1)` limit is
tested layerwise (`F` is the chosen `FlexibleFamily A`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual-side projection naturality of i)
theorem tateProfiniteMap_i_comp_flexibility_projection
    (A' A : Rep k G) (i : A' ⟶ A) (hA : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {m : ℤ} (hm : m ≤ -1) (U : OpenNormalSubgroup G) :
    tateProfiniteMap A' A i m ≫ (flexibility hA F hcl hm).hom
        ≫ F.flexibilityLimitπ m hm U
        ≫ (tateCohomologyFunctor m).map (F.inclusion U)
      = tateProfiniteπ A' m (by omega) U
        ≫ (_root_.tateCohomologyFunctor m).map (fixedRepMap A' A i (U : Subgroup G)) :=
  tateProfiniteMap_comp_flexibility_hom_comp_flexibilityLimitπ_comp_inclusion
    A' A i hA F hcl hm U

end ClassFieldTheory
