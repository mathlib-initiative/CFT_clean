/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition


/-!
# Part 9: the fibre inverse system for `universalNorms_limit_surjective`

This module assembles, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`) and a universal norm `a : universalNorms A`, the
nonempty compact Hausdorff **fibre inverse system** feeding the topological
König lemma that discharges `universalNorms_limit_surjective` in
`CFT/ClassFormations/UniversalNormLimits.lean`
(`blueprint.tex` ~7268–7310, `\label{cf:universal-norms-lc}`).

It is the `C^U`-analogue of the `class-formations-5-3-2-3-1` fibre functor in
`CFT/ClassFormations/FlexibilityFibreSystem.lean`, but simpler: no
product-over-`G/U` (`flexProd`) is needed — the fibre lives directly in the
layer `C^U = Rep.quotientToInvariants A U`.

## Contents

* `unFibreSet a U := { y : C^U | N_{G/U}(y) has underlying value a }` — the set
  of `y ∈ C^U` whose finite-layer norm `N_{G/U}(y)` equals `a` on underlying
  values; the fibre object `↥(unFibreSet a U)` carries the subspace topology from
  `flexFactorTopology hlc U` (the per-layer `IsLevelCompact` topology).
* `unFibreFunctor hlc a : OpenNormalSubgroup G ⥤ TopCat.{u}` — the covariant
  functor sending `U ↦ ↥(unFibreSet a U)` and a morphism `V ⟶ U` (`V ≤ U`) to the
  norm transition `N_{U/V}` (`layerNormTransition`) restricted to the fibres.
  Well defined into `unFibreSet a U` by `layerNorm_comp_normTransition`
  (`N_{G/U}(N_{U/V}(y)) = N_{G/V}(y)`), continuous by
  `continuous_layerNormTransition`; functoriality from
  `layerNormTransition_self`/`layerNormTransition_comp`.
* Per-object König inputs: `unFibreFunctor_obj_nonempty`,
  `unFibreFunctor_obj_compactSpace`, `unFibreFunctor_obj_t2Space`.

The index category `J = OpenNormalSubgroup G` is a `SemilatticeInf` (meet `⊓`),
hence `IsCofilteredOrEmpty` — all the König lemma requires (a morphism `V ⟶ U`
is `V ≤ U`, so `F.map` runs in the covariant norm direction `N_{U/V}` and
sections are coherent norm families).

The functor is `TopCat`-valued rather than the bare `Type u` mentioned in the
task description: this is the exact shape consumed by the topological König lemma
`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`, and matches the
proven sibling `fibreFunctor` in `FlexibilityFibreSystem.lean`. The underlying
`Type u` data and per-object topology are recoverable from `.obj U`.

## Reuse

`flexFactorTopology`, `continuous_layerAction`, `continuous_layerNormTransition`,
`hlc.{compactSpace,t2Space}` from `FlexibilityProduct.lean`; `layerNorm`,
`normImage`, `mem_universalNorms`, `universalNorms`, `layerNorm_comp_normTransition`,
`layerNormTransition_comp` from `UniversalNorms`/`UniversalNormLimits.lean`;
`layerNormTransition_self` from `RestrictedDeflationTransition.lean`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The index category `J = OpenNormalSubgroup G` -/

-- The index category is `OpenNormalSubgroup G` with the order category structure
-- (`Preorder.smallCategory`): a morphism `V ⟶ U` is `V ≤ U`. As a `SemilatticeInf`
-- (meet `⊓`) it is `IsCofilteredOrEmpty` — all the topological König lemma needs.
-- blueprint.tex cf:universal-norms-lc (cofiltered fibre index for the König step)
example : IsCofilteredOrEmpty (OpenNormalSubgroup G) := inferInstance

/-! ## The fibre set `unFibreSet a U` and its König facts -/

/-- The fibre-defining set inside the layer `C^U = Rep.quotientToInvariants A U`: the set of `y`
whose finite-layer norm `N_{G/U}(y)` has underlying `A`-value equal to `a`. -/
-- blueprint.tex cf:universal-norms-lc (fibre `N_{G/U}⁻¹({a})` in the layer C^U)
def unFibreSet (a : universalNorms A) (U : OpenNormalSubgroup G) :
    Set (Rep.quotientToInvariants A U.toSubgroup) :=
  {y | ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A) = (a : A)}

/-- Membership in the fibre set: the finite-layer norm has underlying value `a`. The API
consumers use instead of unfolding `unFibreSet`. -/
theorem mem_unFibreSet {a : universalNorms A} {U : OpenNormalSubgroup G}
    {y : Rep.quotientToInvariants A U.toSubgroup} :
    y ∈ unFibreSet a U ↔
      ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A) = (a : A) :=
  Iff.rfl

/-- A witness `y ∈ C^U` for `a ∈ N_{G/U}C^U`: since `a ∈ N_G C ⊆ N_{G/U}C^U`
(`mem_universalNorms`), there is `y` with `N_{G/U}(y) = a` on underlying values. -/
-- blueprint.tex cf:universal-norms-lc (a ∈ N_{G/U}C^U from mem_universalNorms)
theorem exists_layerNorm_eq (a : universalNorms A) (U : OpenNormalSubgroup G) :
    ∃ y : Rep.quotientToInvariants A U.toSubgroup,
      ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A) = (a : A) := by
  have hm : (a : A) ∈ normImage A U := mem_universalNorms.mp a.property U
  rw [normImage, Submodule.mem_map] at hm
  obtain ⟨w, hw, hwa⟩ := hm
  rw [LinearMap.mem_range] at hw
  obtain ⟨y, rfl⟩ := hw
  exact ⟨y, by simpa using hwa⟩

/-- The fibre is **nonempty**: the witness `y` of `exists_layerNorm_eq` lies in it. -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty)
theorem unFibreSet_nonempty (a : universalNorms A) (U : OpenNormalSubgroup G) :
    (unFibreSet a U).Nonempty := by
  obtain ⟨y, hy⟩ := exists_layerNorm_eq a U
  exact ⟨y, mem_unFibreSet.mpr hy⟩

/-- The fibre is **closed** (hence compact) in the layer: it is the preimage
`N_{G/U}⁻¹({ā})` of the lift `ā = N_{G/U}(y)` (`y` from `exists_layerNorm_eq`),
a closed set since `N_{G/U}` is continuous (`continuous_layerNorm`) into the
Hausdorff layer (`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (fibre closed)
theorem unFibreSet_isClosed (hlc : IsLevelCompact A) (a : universalNorms A)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (flexFactorTopology hlc U) (unFibreSet a U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  obtain ⟨y, hy⟩ := exists_layerNorm_eq a U
  set ā : Rep.quotientToInvariants A U.toSubgroup := layerNorm A U y with hā
  have hSeq : unFibreSet a U
      = (fun z : Rep.quotientToInvariants A U.toSubgroup => layerNorm A U z) ⁻¹' {ā} := by
    ext z
    rw [mem_unFibreSet]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hā]
    constructor
    · intro h; exact Subtype.ext (by rw [h, hy])
    · intro h; rw [h, hy]
  rw [hSeq]
  -- reuse the single lifted continuity lemma from `UniversalNorms.lean`
  -- (`flexFactorTopology hlc U` is `@[reducible]`-defeq to `hlc.topology U.toOpenSubgroup`)
  exact (isClosed_singleton (x := ā)).preimage (layerNorm_continuous hlc U)

/-! ## The fibre functor `unFibreFunctor` -/

/-- The norm transition `N_{U/V}` takes the fibre over `V` into the fibre over `U`,
by `layerNorm_comp_normTransition` (`N_{G/U}(N_{U/V}(y)) = N_{G/V}(y)`), so the
underlying norm value `a` is preserved. -/
-- blueprint.tex cf:universal-norms-lc (transition well defined into the fibre)
theorem unFibreMap_mem {a : universalNorms A} {V U : OpenNormalSubgroup G} (h : V ≤ U)
    {y : Rep.quotientToInvariants A V.toSubgroup} (hy : y ∈ unFibreSet a V) :
    layerNormTransition (A := A) h y ∈ unFibreSet a U := by
  rw [mem_unFibreSet] at hy ⊢
  rw [layerNorm_comp_normTransition h y, hy]

/-- The fibre object as a bundled topological space: the subspace `↥(unFibreSet a U)`
of the layer `C^U`, with the level-compact layer topology. -/
-- blueprint.tex cf:universal-norms-lc (fibre object f_U⁻¹(a))
@[implicit_reducible]
noncomputable def unFibreObj (hlc : IsLevelCompact A) (a : universalNorms A)
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  TopCat.of ↥(unFibreSet a U)

/-- The **fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(unFibreSet a U)` (with the layer subspace topology) and a morphism `V ⟶ U`
(`V ≤ U`) to the norm transition `N_{U/V}` (`layerNormTransition`) restricted to
the fibres — well defined into `unFibreSet a U` by `unFibreMap_mem`, continuous by
`continuous_layerNormTransition`. Functoriality (`map_id`, `map_comp`) uses
`layerNormTransition_self` and `layerNormTransition_comp`; sections of `F` are
coherent norm families. -/
-- blueprint.tex cf:universal-norms-lc (fibre inverse system F_fib)
@[implicit_reducible]
noncomputable def unFibreFunctor (hlc : IsLevelCompact A) (a : universalNorms A) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := unFibreObj hlc a U
  map {V U} f :=
    letI tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
    letI tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨layerNormTransition (A := A) (leOfHom f) y.val, unFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun :=
          ((continuous_layerNormTransition hlc (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_self (A := A) y.val)
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_comp (leOfHom f) (leOfHom g) y.val).symm

/-! ## Per-object König inputs -/

/-- Each fibre object is **nonempty** (`unFibreSet_nonempty`). -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty)
theorem unFibreFunctor_obj_nonempty (hlc : IsLevelCompact A) (a : universalNorms A)
    (U : OpenNormalSubgroup G) :
    Nonempty ((unFibreFunctor hlc a).obj U) :=
  (unFibreSet_nonempty a U).to_subtype

/-- Each fibre object is a **compact space**: a closed subset
(`unFibreSet_isClosed`) of the compact layer `C^U` (`hlc.compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (fibre compact)
theorem unFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A) (a : universalNorms A)
    (U : OpenNormalSubgroup G) :
    CompactSpace ((unFibreFunctor hlc a).obj U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : CompactSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.compactSpace U.toOpenSubgroup
  have hcompact : IsCompact (unFibreSet a U) := (unFibreSet_isClosed hlc a U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff layer `C^U`
(`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (fibre Hausdorff)
theorem unFibreFunctor_obj_t2Space (hlc : IsLevelCompact A) (a : universalNorms A)
    (U : OpenNormalSubgroup G) :
    T2Space ((unFibreFunctor hlc a).obj U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(unFibreSet a U))

end ClassFieldTheory
