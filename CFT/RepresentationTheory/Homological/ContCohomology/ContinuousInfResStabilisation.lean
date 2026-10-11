/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupCofinal

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit


/-!
# Continuous inflation–restriction stabilisation: degree-1 finiteness from a
trivialising layer

For a profinite group `G` and a **discrete** `G`-module `A`, this module records
the degree-`1` *stabilisation* consequence of the continuous
inflation–restriction sequence (`foundations:inf-res`, continuous form,
`ContinuousInfResExact.lean`):

`0 → H¹_cont(G ⧸ U, A^U) --continuousInf--> H¹_cont(G, A) --res--> H¹_cont(↥U, res A)`.

is exact (in degree `1` the intermediate-vanishing hypothesis is vacuous), so if
the **right** term `H¹_cont(↥U, res A)` vanishes, the continuous inflation is an
epimorphism onto `H¹_cont(G, A)`.  Hence if in addition the single finite layer
`H¹_cont(G ⧸ U, A^U)` (the continuous cohomology of the *finite* quotient
`G ⧸ U`) has a **finite** carrier, then so does `H¹_cont(G, A)`.

This is the generic-in-`A` "topology-redundant" stabilisation of
`dual:topology-redundant`: for a discrete coefficient module, once the
restriction to the trivialising open normal subgroup `U` kills degree-1
cohomology, the whole continuous `H¹` is exhausted by the single finite layer at
`U`.

## Main statement

* `ContinuousCohomology.finite_continuousCohomology_one_of_layer_finite_of_res_isZero`
  — for `A` discrete, `U : OpenNormalSubgroup G`, if the continuous
  `H¹_cont(↥U, res A)` is a zero object and the finite-layer
  `H¹_cont(G ⧸ U, A^U)` has finite carrier, then `H¹_cont(G, A)` has finite
  carrier.

## Provenance / reuse

Pure assembly over the continuous inflation–restriction short complex
`continuousInfResShortComplex` and its exactness/mono API
(`ContinuousInfResExact.lean`): the exactness at the middle term
`continuousInfResShortComplex_exact` (`foundations:inf-res`), the right-term
apex identification `uSideLayerInfResColimIso`
(`ContinuousInfResUSideColimit.lean`), and the abelian short-complex
`ShortComplex.Exact.epi_f`.  The finiteness spelling uses the `ModuleCat`
carrier through `forgetTopModuleCat`; the group-frame transfer (arbitrary open
`U` via the ambient group `↥U`) and the finite-layer
`groupCohomology`↔continuous bridge are handled by the consuming assembly task.

-- blueprint.tex foundations:inf-res / dual:topology-redundant
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G)

/-- **The right term of the continuous inf–res short complex vanishes** when the
continuous cohomology of the trivialising layer `↥U` does.

`(continuousInfResShortComplex A 1 U hn hA).X₃` is the `G ⧸ U`-invariants
`uSideColimConjInvariants A U 1` of the layer-colimit apex `≅ H¹_cont(↥U, res A)`
(apex iso `uSideLayerInfResColimIso`).  If `H¹_cont(↥U, res A)` is a zero object,
the apex is zero, hence its `G ⧸ U`-invariants submodule is zero. -/
-- blueprint.tex foundations:inf-res (right term of the inf–res complex)
theorem isZero_continuousInfResShortComplex_X₃ (hn : 1 ≤ 1) (hA : IsDiscrete A)
    (hres : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero (continuousInfResShortComplex A 1 U hn hA).X₃ := by
  -- The apex `colimit (uSideColimDiagram A U 1)` is zero via the apex iso.
  have hforget : IsZero ((forgetTopModuleCat k).obj
      (continuousCohomology 1 (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :=
    (forgetTopModuleCat k).map_isZero hres
  have hcolim : IsZero (colimit (uSideColimDiagram A U 1)) :=
    hforget.of_iso (uSideLayerInfResColimIso A 1 U hA)
  -- Its `G ⧸ U`-invariants (a submodule of the apex) is subsingleton, hence zero.
  have hsub : Subsingleton ↥(colimit (uSideColimDiagram A U 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp hcolim
  have : Subsingleton ↥(uSideColimConjInvariants A U 1) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton (uSideColimConjInvariants A U 1)

/-- **Degree-1 continuous inflation–restriction stabilisation** (`foundations:inf-res`,
continuous form / `dual:topology-redundant`).

For a profinite group `G`, a **discrete** `G`-module `A`, and an open normal
subgroup `U ⊴ G` (finite quotient `G ⧸ U`): if the continuous cohomology of the
trivialising layer `↥U` vanishes,
`H¹_cont(↥U, res A) = 0`, and the single finite-layer group
`H¹_cont(G ⧸ U, A^U)` has a **finite** carrier, then the continuous cohomology
`H¹_cont(G, A)` has a finite carrier.

In degree `1` the intermediate-vanishing hypothesis of the exact sequence is
vacuous, so the middle-term exactness `continuousInfResShortComplex_exact`
holds unconditionally; with the right term `0` the continuous inflation is an
epimorphism onto `H¹_cont(G, A)`, and finiteness transports across a
surjection. -/
-- blueprint.tex foundations:inf-res / dual:topology-redundant (degree-1 stabilisation)
theorem finite_continuousCohomology_one_of_layer_finite_of_res_isZero
    (hA : IsDiscrete A)
    (hres : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A))))
    (hlayer : Finite ((forgetTopModuleCat k).obj
      (continuousCohomology 1 ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))))) :
    Finite ((forgetTopModuleCat k).obj (continuousCohomology 1 (discreteModel A))) := by
  have hn : (1 : ℕ) ≤ 1 := le_refl 1
  set S := continuousInfResShortComplex A 1 U hn hA with hS
  -- In degree 1 the intermediate-vanishing hypothesis is vacuous.
  have hvanish : ∀ i : ℕ, 1 ≤ i → i < 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A))) :=
    fun i hi hlt => absurd (lt_of_lt_of_le hlt hi) (lt_irrefl i)
  have hExact : S.Exact := continuousInfResShortComplex_exact A 1 U hn hA hvanish
  -- The right term vanishes, so `S.g = 0`.
  have hX₃ : IsZero S.X₃ := isZero_continuousInfResShortComplex_X₃ A U hn hA hres
  have hg0 : S.g = 0 := hX₃.eq_of_tgt _ _
  -- Exactness at the middle then forces the inflation `S.f` to be epi.
  have hepi : Epi S.f := hExact.epi_f hg0
  -- `S.f` is a surjection onto the middle term; finiteness transports.
  have hsurj : Function.Surjective S.f.hom := (ModuleCat.epi_iff_surjective S.f).mp hepi
  have : Finite S.X₁ := hlayer
  exact Finite.of_surjective _ hsurj

/-- **Open-subgroup framing of the degree-1 continuous inf–res stabilisation**
(`foundations:inf-res` / `dual:topology-redundant`).

This is the frame-transfer of
`finite_continuousCohomology_one_of_layer_finite_of_res_isZero` from the whole
profinite group to an arbitrary **open subgroup** `U`, with the trivialising
layer supplied as an open normal subgroup `W ⊴ G` of the ambient group with
`W ≤ U` (as `dual:topology-redundant` requires: the cofinal vanishing of
`H¹_cont(↥W, res M)` is only ever available at open normal subgroups of the
ambient group).

Concretely: for a discrete `G`-module `M`, an open subgroup `U`, and an open
normal `W ⊴ G` with `W ≤ U`, if `H¹_cont(↥W, res_W M) = 0` and the single
finite layer `H¹_cont(↥U ⧸ (W ∩ U), (res_U M)^{W ∩ U})` has a finite carrier,
then the continuous `H¹_cont(↥U, res_U M)` has a finite carrier.

The proof instantiates the ambient-group core at the profinite group `↥U`
(closed, hence compact, in the compact ambient `G`), coefficient `res_U M`, and
open normal subgroup `W ∩ U = W.subgroupOf U`
(`closedSubgroupReindexObj (U : Subgroup G) W`); the right-term vanishing
hypothesis is transported from `↥W` to `↥(W ∩ U)` by
`isZero_continuousCohomology_res_subgroupOf_iff`, using
`(W.subgroupOf U).map U.subtype = W` (`Subgroup.map_subgroupOf_eq_of_le`,
valid since `W ≤ U`). The finite-layer hypothesis is passed through in the
same continuous-cohomology-of-the-finite-quotient spelling as the core; the
bridge from a `groupCohomology`-spelled finite layer is the responsibility of
the consuming assembly. -/
-- blueprint.tex foundations:inf-res / dual:topology-redundant (open-subgroup framing)
theorem finite_continuousCohomology_one_res_openSubgroup_of_layer_finite_of_res_isZero
    (M : Rep.{u, u, u} k G) (hM : IsDiscrete M)
    (U : OpenSubgroup G) (W : OpenNormalSubgroup G)
    (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (hres : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (W : Subgroup G).subtype M))))
    (hlayer : Finite ((forgetTopModuleCat k).obj
      (continuousCohomology 1
        ((relInvariantsFunctor k
            ((closedSubgroupReindexObj (U : Subgroup G) W :
              OpenNormalSubgroup ↥(U : Subgroup G)) : Subgroup ↥(U : Subgroup G))).obj
          (discreteModel (Rep.res (U : Subgroup G).subtype M)))))) :
    Finite ((forgetTopModuleCat k).obj
      (continuousCohomology 1 (discreteModel (Rep.res (U : Subgroup G).subtype M)))) := by
  -- The open subgroup `U` is closed (open in a compact group), hence `↥U` is
  -- compact; together with the ambient totally-disconnected topological group
  -- structure this makes `↥U` a profinite group.
  have : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp U.isClosed.isCompact
  -- The trivialising layer `W ∩ U`, as an open normal subgroup of `↥U`.
  -- Its underlying subgroup is `W.subgroupOf U`.
  set W' : OpenNormalSubgroup ↥(U : Subgroup G) :=
    closedSubgroupReindexObj (U : Subgroup G) W with hW'
  have hW'sub : (W' : Subgroup ↥(U : Subgroup G)) =
      (W : Subgroup G).subgroupOf (U : Subgroup G) := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    exact mem_closedSubgroupReindexObj (U : Subgroup G) x
  -- Transport the right-term vanishing from `↥W` to `↥(W ∩ U)`.
  have hres' : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (W' : Subgroup ↥(U : Subgroup G)).subtype
        (Rep.res (U : Subgroup G).subtype M)))) := by
    have hmapEq : ((W : Subgroup G).subgroupOf (U : Subgroup G)).map
        (U : Subgroup G).subtype = (W : Subgroup G) :=
      Subgroup.map_subgroupOf_eq_of_le hWU
    rw [hW'sub]
    refine (isZero_continuousCohomology_res_subgroupOf_iff M (U : Subgroup G)
      ((W : Subgroup G).subgroupOf (U : Subgroup G)) 1).mpr ?_
    rw [hmapEq]
    exact hres
  -- Apply the ambient-group core at the profinite group `↥U`.
  exact finite_continuousCohomology_one_of_layer_finite_of_res_isZero
    (Rep.res (U : Subgroup G).subtype M) W'
    (isDiscrete_res M (U : Subgroup G) hM) hres' hlayer

end ContinuousCohomology
