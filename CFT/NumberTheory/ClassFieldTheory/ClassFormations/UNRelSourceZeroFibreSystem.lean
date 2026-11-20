/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig

/-!
# Part 9 (dual): the degree-`0` SOURCE residual fibre inverse system inside `\UN_·(A')`

This module builds the compact-cofiltered **fibre-system infrastructure**, living
inside the *layer universal norms* `\UN_V(A') = layerUniversalNorms A' V`, that
feeds the source-side degree-`0` `lim¹ = 0` König descent
`i(a') ∈ N_G A ⟹ a' ∈ N_G A'` (blueprint.tex `\label{cf:tate-les-lc-surj}`,
bp ~7430–7470).

It is the greenfield, **divisibility-FREE** half — definitions + topology only:
no `hdiv`, no analytic content, and (crucially) **no nonemptiness**.  It mirrors
the relative `relFibreFunctor` (`UNMapSurjective.lean` / `UNRelFibreSystem.lean`)
but for the SOURCE side and, unlike those files, carries only `[CompactSpace G]` —
NO `[TotallyDisconnectedSpace G]` section variable.

## Canonical `\UN`-subtype shape (single source of truth)

This module is the **canonical** degree-`0` source fibre system.  It is stated in
the `\UN`-subtype shape `d : layerUniversalNorms A' V` with the fibre equation on
the whole-group norm `unLayerNorm A' V` into the level-independent target
`A'^G = invariants A'.ρ`, because that is exactly the shape the nonemptiness core
`sourceZeroFibre_nonempty_at_unSurj` (`TateLESSourceResidualThread.lean`)
requires:

    ∃ d : layerUniversalNorms A' W,
      ((unLayerNorm A' W d : invariants A'.ρ) : A') = (a' : A').

An earlier draft of this module used the ambient `fixedRep A' V.toSubgroup` shape
with a `d ∈ layerUniversalNorms ∧ layerNorm … = a'` conjunction; that shape does
not feed the `∃ d : layerUniversalNorms …` core directly, so the `\UN`-subtype
shape below supersedes it.  There is exactly one module owning these names.

Where the relative system fixes `y ∈ N_G A''` and takes the fibre of the composite
`N_V(j)` over `y` inside the compact layer `C^V`, here we fix a single source
invariant `a' : A'^G = invariants A'.ρ` and take, inside the compact layer
`\UN_V(A') = layerUniversalNorms A' V`, the fibre of the whole-group norm
`N_{G/V} = unLayerNorm A' V` over `a'`:

  `sourceZeroFibreSet A' a' V
     = { d : \UN_V(A') | ((unLayerNorm A' V d : A'^G) : A') = (a' : A') }`.

The read-off value at a section is exactly `((unLayerNorm A' V (s V) : A'^G) : A')
= a'`, matching the nonemptiness signature `sourceZeroFibre_nonempty_at_unSurj`
(`TateLESSourceResidualThread.lean`).  Because the constraint is the SINGLE fixed
`a'` (independent of `V`), the family is automatically a compatible inverse
system: no target-coherence hypothesis is needed (contrast the relative case).

## Contents

* `unLayerTopology hlcA' V` — the level-compact subspace topology on
  `\UN_V(A') = layerUniversalNorms A' V`, induced from the compact Hausdorff layer
  `A'^V` (`flexFactorTopology`).
* `sourceZeroFibreSet A' a' V` — the degree-`0` source fibre set inside the
  compact layer `\UN_V(A')`.
* `sourceZeroFibreMap_mem` — the `\UN`-layer norm transition `N_{U/V}`
  (`unLayerTransition`, `V ≤ U`) carries `sourceZeroFibreSet A' a' V` into
  `sourceZeroFibreSet A' a' U`, by norm transitivity into the level-independent
  target `A'^G` (`unLayerNorm_unLayerTransition`).
* `continuous_unLayerTransition` — the `\UN`-layer norm transition is continuous
  (restriction of `continuous_layerNormTransition`).
* `sourceZeroFibreSet_isClosed` — closed (hence compact) inside the compact
  `\UN_V(A')`: preimage of the (subsingleton, hence closed) norm-value set
  `{ e | (e : A') = a' }` under the continuous whole-group norm.
* `sourceZeroFibreObj` / `sourceZeroFibreFunctor` — the fibre inverse system as a
  functor `OpenNormalSubgroup G ⥤ TopCat`.
* Per-object König inputs: `sourceZeroFibreFunctor_obj_compactSpace`,
  `sourceZeroFibreFunctor_obj_t2Space`.

Nonemptiness (`sourceZeroFibre_nonempty_at_unSurj`) is the divisibility/`lim¹ = 0`
core and is deliberately NOT proved here — it is the sibling task (which will
`depends_on` this one).  No new axioms; sorry-free.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The level-compact topology on `\UN_V(A')` -/

/-- The **level-compact subspace topology** on the layer universal norms
`\UN_V(A') = layerUniversalNorms A' V`, induced from the compact Hausdorff layer
`A'^V` (`flexFactorTopology hlcA' V`).  It is `@[reducible]`-defeq to the subtype
topology, so `continuous_subtypeVal` and the subtype `T2Space`/`CompactSpace`
machinery apply directly. -/
-- blueprint.tex cf:tate-les-lc-surj (level-compact topology on `\UN_V(A')`)
@[reducible] noncomputable def unLayerTopology {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (V : OpenNormalSubgroup G) : TopologicalSpace ↥(layerUniversalNorms A' V) :=
  letI := flexFactorTopology hlcA' V
  inferInstance

/-! ## The SOURCE degree-`0` fibre set `sourceZeroFibreSet A' a' V` -/

/-- The **source degree-`0` fibre set** inside the compact layer
`\UN_V(A') = layerUniversalNorms A' V`: the set of `d ∈ \UN_V(A')` whose
whole-group norm `N_{G/V}(d) = unLayerNorm A' V d ∈ A'^G` has underlying
`A'`-value equal to the fixed source invariant `a' : A'^G = invariants A'.ρ`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre of `N_{G/V}` over `a'` in `\UN_V(A')`)
def sourceZeroFibreSet (A' : Rep k G) (a' : invariants A'.ρ)
    (V : OpenNormalSubgroup G) : Set ↥(layerUniversalNorms A' V) :=
  {d | ((unLayerNorm A' V d : invariants A'.ρ) : A') = (a' : A')}

/-- Membership in `sourceZeroFibreSet`: the defining fibre equation. -/
theorem mem_sourceZeroFibreSet {A' : Rep k G} {a' : invariants A'.ρ}
    {V : OpenNormalSubgroup G} {d : ↥(layerUniversalNorms A' V)} :
    d ∈ sourceZeroFibreSet A' a' V ↔
      ((unLayerNorm A' V d : invariants A'.ρ) : A') = (a' : A') :=
  Iff.rfl

/-- **Transition into the source degree-`0` fibre / monotonicity.**  For `V ≤ U`
the `\UN`-layer norm transition `N_{U/V}` (`unLayerTransition`) carries
`sourceZeroFibreSet A' a' V` into `sourceZeroFibreSet A' a' U`: by norm
transitivity into the level-independent target `A'^G`,
`N_{G/U}(N_{U/V} d) = N_{G/V}(d) = a'` (`unLayerNorm_unLayerTransition`), the fibre
equation is preserved.  No target-coherence hypothesis is needed because the
constraint is the single fixed `a'`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre transition)
theorem sourceZeroFibreMap_mem {A' : Rep k G} {a' : invariants A'.ρ}
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {d : ↥(layerUniversalNorms A' V)}
    (hd : d ∈ sourceZeroFibreSet A' a' V) :
    unLayerTransition A' h d ∈ sourceZeroFibreSet A' a' U := by
  rw [mem_sourceZeroFibreSet] at hd ⊢
  rw [unLayerNorm_unLayerTransition]
  exact hd

/-- **Continuity of the `\UN`-layer norm transition.**  For `V ≤ U`, the norm
transition `N_{U/V}` (`unLayerTransition`) is continuous for the level-compact
subspace topologies on `\UN_V(A')`, `\UN_U(A')`: on underlying `A'^V`-values it is
the norm transition `layerNormTransition`, continuous by
`continuous_layerNormTransition`, restricted to the closed layers. -/
-- blueprint.tex cf:tate-les-lc-surj (continuity of `N_{U/V}` on `\UN`)
theorem continuous_unLayerTransition {A' : Rep k G} (hlcA' : IsLevelCompact A')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (unLayerTopology hlcA' V) (unLayerTopology hlcA' U)
      (unLayerTransition A' h) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A' V.toSubgroup) := flexFactorTopology hlcA' V
  let tU : TopologicalSpace (Rep.quotientToInvariants A' U.toSubgroup) := flexFactorTopology hlcA' U
  let tLV : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
  let tLU : TopologicalSpace ↥(layerUniversalNorms A' U) := unLayerTopology hlcA' U
  exact ((continuous_layerNormTransition hlcA' h).comp continuous_subtypeVal).subtype_mk _

/-- **Closedness (hence compactness) of the source degree-`0` fibre** inside the
compact layer `\UN_V(A')`.  Via `unLayerNorm_coe` the fibre equation reads
`((layerNorm A' V d : A'^V) : A') = (a' : A')` on underlying `A'^V`-values, so the
fibre is the preimage, under the continuous whole-group norm
`d ↦ layerNorm A' V (d : A'^V)` (`layerNorm_continuous` composed with
`continuous_subtypeVal`), of the norm-value set `{ e | (e : A') = a' }`.  That
value set is a subsingleton (`Subtype.val` injective), hence closed in the
Hausdorff (`hlcA'.t2Space`) layer `A'^V`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre closed inside compact `\UN_V(A')`)
theorem sourceZeroFibreSet_isClosed {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (a' : invariants A'.ρ) (V : OpenNormalSubgroup G) :
    @IsClosed _ (unLayerTopology hlcA' V) (sourceZeroFibreSet A' a' V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A' V.toSubgroup) := flexFactorTopology hlcA' V
  let tLV : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
  have : @T2Space _ tV := hlcA'.t2Space V.toOpenSubgroup
  -- the norm-value set is subsingleton (coe injective), hence closed
  have hsub : @IsClosed _ tV
      {e : Rep.quotientToInvariants A' V.toSubgroup | (e : A') = (a' : A')} := by
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy
    exact Subtype.ext (by rw [hx, hy])
  -- the whole-group norm `d ↦ N_{G/V}(d)` is continuous into `A'^V`
  have hcont : @Continuous _ _ tLV tV
      (fun d : ↥(layerUniversalNorms A' V) =>
        layerNorm A' V (d : Rep.quotientToInvariants A' V.toSubgroup)) :=
    (layerNorm_continuous hlcA' V).comp continuous_subtypeVal
  have hpre := hsub.preimage hcont
  have hEq : sourceZeroFibreSet A' a' V
      = (fun d : ↥(layerUniversalNorms A' V) =>
          layerNorm A' V (d : Rep.quotientToInvariants A' V.toSubgroup))
        ⁻¹' {e : Rep.quotientToInvariants A' V.toSubgroup | (e : A') = (a' : A')} := by
    ext d
    rw [mem_sourceZeroFibreSet, Set.mem_preimage, Set.mem_ofPred_eq, unLayerNorm_coe]
  rw [hEq]
  exact hpre

/-! ## The source degree-`0` fibre functor `sourceZeroFibreFunctor` -/

/-- The source degree-`0` fibre object as a bundled topological space: the subspace
`↥(sourceZeroFibreSet A' a' V)` of the compact layer `\UN_V(A')`, with the
level-compact subspace topology (`unLayerTopology`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre object)
noncomputable def sourceZeroFibreObj {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (a' : invariants A'.ρ) (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
  TopCat.of ↥(sourceZeroFibreSet A' a' V)

/-- The **source degree-`0` fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`,
`V ↦ ↥(sourceZeroFibreSet A' a' V)`, with the `\UN`-layer norm transitions
`N_{U/V}` (`unLayerTransition`) restricted to the fibres — well defined by
`sourceZeroFibreMap_mem`, continuous by `continuous_unLayerTransition`.
Functoriality is `unLayerTransition_self`/`unLayerTransition_comp` (through
`unLayerTransition_coe` to `layerNormTransition_self`/`_comp`).  No
target-coherence hypothesis is needed (contrast the relative case), because the
constraint is the single fixed `a'`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre inverse system)
noncomputable def sourceZeroFibreFunctor {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (a' : invariants A'.ρ) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := sourceZeroFibreObj hlcA' a' V
  map {V U} f :=
    letI tLV : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
    letI tLU : TopologicalSpace ↥(layerUniversalNorms A' U) := unLayerTopology hlcA' U
    TopCat.ofHom
      { toFun := fun d =>
          ⟨unLayerTransition A' (leOfHom f) d.val,
            sourceZeroFibreMap_mem (leOfHom f) d.property⟩
        continuous_toFun :=
          ((continuous_unLayerTransition hlcA' (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro d
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_self (A := A') (d.val : Rep.quotientToInvariants A' U.toSubgroup)))
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro d
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_comp (leOfHom f) (leOfHom g)
        (d.val : Rep.quotientToInvariants A' V₁.toSubgroup)).symm)

/-! ## Per-object König inputs -/

/-- Each source degree-`0` fibre object is a **compact space** — a closed subset
(`sourceZeroFibreSet_isClosed`) of the compact layer `\UN_V(A')`, which is itself
a closed subset (`layerUniversalNorms_isClosed`) of the compact layer `A'^V`
(`hlcA'.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre compact)
theorem sourceZeroFibreFunctor_obj_compactSpace {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (a' : invariants A'.ρ) (V : OpenNormalSubgroup G) :
    CompactSpace ((sourceZeroFibreFunctor hlcA' a').obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A' V.toSubgroup) := flexFactorTopology hlcA' V
  let tLV : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
  have : @CompactSpace _ tV := hlcA'.compactSpace V.toOpenSubgroup
  -- the layer `\UN_V(A')` is compact: closed subset of the compact `A'^V`
  have hLclosed : @IsClosed _ tV (SetLike.coe (layerUniversalNorms A' V)) :=
    layerUniversalNorms_isClosed hlcA' V
  have hLcompact : @CompactSpace _ tLV :=
    isCompact_iff_compactSpace.mp hLclosed.isCompact
  -- the fibre is a closed subset of the compact layer `\UN_V(A')`
  have hfibcompact : @IsCompact _ tLV (sourceZeroFibreSet A' a' V) :=
    (sourceZeroFibreSet_isClosed hlcA' a' V).isCompact
  exact isCompact_iff_compactSpace.mp hfibcompact

/-- Each source degree-`0` fibre object is **Hausdorff** — a subspace of the
Hausdorff layer `\UN_V(A') ⊆ A'^V` (`hlcA'.t2Space`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 source fibre Hausdorff)
theorem sourceZeroFibreFunctor_obj_t2Space {A' : Rep k G} (hlcA' : IsLevelCompact A')
    (a' : invariants A'.ρ) (V : OpenNormalSubgroup G) :
    T2Space ((sourceZeroFibreFunctor hlcA' a').obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A' V.toSubgroup) := flexFactorTopology hlcA' V
  have : @T2Space _ tV := hlcA'.t2Space V.toOpenSubgroup
  let tLV : TopologicalSpace ↥(layerUniversalNorms A' V) := unLayerTopology hlcA' V
  have : @T2Space _ tLV := inferInstanceAs (@T2Space ↥(layerUniversalNorms A' V) tLV)
  exact inferInstanceAs (T2Space ↥(sourceZeroFibreSet A' a' V))

end ClassFieldTheory
