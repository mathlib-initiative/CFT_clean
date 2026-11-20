/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap


/-!
# Part 9: the *relative* fibre inverse system for `cf:tate-les-lc`(i)

This module builds the **relative** norm-coherent fibre inverse system over the
compact layers `C^V` for a map `j : A ⟶ A''` of level-compact `G`-modules and a
target `y ∈ universalNorms A''`, feeding the topological König lemma that
discharges the coherent-lift / surjectivity step of `\label{cf:tate-les-lc}`(i)
(blueprint.tex ~7294–7311, whose proof reuses the `cf:universal-norms` argument;
the Lean-facing note `\label{cf:universal-norms-lean}` names the Mathlib lemma
`nonempty_sections_of_finite_cofiltered_system` / the compact
`nonempty_sections_of_compact_t2_cofiltered_system` variant).

It is the map-relative analogue of the single-module `unFibreSystem` in
`CFT/ClassFormations/UNFibreSystem.lean`.  Where that system fixes an `a ∈ N_G A`
and takes the fibre `N_{G/V}⁻¹({a})` inside `C^V`, here we fix `y ∈ N_G A''` and
take the fibre of the *composite* `z ↦ j.hom(N_{G/V} z)` over `y`:

  `relFibreSet j y V := { z : C^V | j.hom(N_{G/V} z) = y }`.

## Contents

* `relFibreSet j y V` — the fibre of the composite `N_V(j) := j.hom ∘ N_{G/V}`
  over the ambient element `y ∈ A''`, a subset of the compact layer `C^V`.
* `relFibreMap_mem` — the norm transition `N_{U/V}` (`layerNormTransition`) takes
  `relFibreSet j y V` into `relFibreSet j y U` (`V ≤ U`), by norm transitivity
  `layerNorm_comp_normTransition`.  This is simultaneously the load-bearing
  **monotonicity/extension** lemma: a solution at `W` pushes forward to a solution
  at every `V ≥ W`.
* `relFibreSet_nonempty` — **nonempty for every `V`**.  This is where the
  level-compact surjectivity hypothesis `LevelCompactSurjHyp A A'' j` is consumed:
  it gives surjectivity of `N_W(j)` only on a *cofinal* system `S`; given `V` we
  pick `W ∈ S`, `W ≤ V`, solve at `W` (using `y ∈ normImage A'' W` from
  `mem_universalNorms`, `exists_cofinal_normImageSurj`), then push forward along
  `relFibreMap_mem` — the "hence for all of them" subtlety of `cf:tate-les-lc`(i).
* `relFibreSet_isClosed` — the fibre is a closed (hence compact) subset of the
  compact Hausdorff layer `C^V`: preimage of a point `yV ∈ (A'')^V` under the
  continuous composite `fixedRepMap j ∘ N_{G/V}` (`layerNorm_continuous`,
  `continuous_fixedRepMap`), the target being Hausdorff (`hlcA''.t2Space`).  The
  continuity of `fixedRepMap j` is the genuine "with continuous maps" datum
  `IsContinuousFixedMap` (blueprint's `cf:tate-les-lc` input), *not* derivable
  from level-compactness alone (see `CFT/ClassFormations/LevelCompactMap.lean`).
* `relFibreFunctor hlcA j y : OpenNormalSubgroup G ⥤ TopCat` and the per-object
  König facts `relFibreFunctor_obj_{nonempty,compactSpace,t2Space}`.

Faithfulness: only compact + Hausdorff + continuity from `IsLevelCompact` (plus
the explicit continuity datum `IsContinuousFixedMap`) are used; no total
disconnectedness, no strengthening of `IsLevelCompact`, no new axioms.

## Reuse

`flexFactorTopology`, `continuous_layerNormTransition`,
`hlc.{compactSpace,t2Space}` (`FlexibilityProduct`); `layerNorm`,
`layerNorm_continuous`, `normImage`, `mem_universalNorms`, `universalNorms`,
`layerNorm_comp_normTransition`, `layerNormTransition`, `layerNormTransition_self`,
`layerNormTransition_comp` (`UniversalNorms`/`UniversalNormLimits`);
`normImageMap`, `normImageMap_coe`, `exists_cofinal_normImageSurj`,
`NormImageSurjAt` (`SurjectivityColumn`); `fixedRepMap_val`,
`IsContinuousFixedMap`, `continuous_fixedRepMap` (`UniversalNormColumns`/
`LevelCompactMap`); the single-module template `unFibreFunctor` (`UNFibreSystem`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A A'' : Rep.{u} k G}

/-! ## The relative fibre set `relFibreSet j y V` -/

/-- The **relative fibre set** inside the layer `C^V = Rep.quotientToInvariants A V`: the set of
`z` whose composite `N_V(j)(z) = j.hom(N_{G/V} z)` equals the ambient element
`y ∈ A''`.  This is the fibre over the `y`-thread inside `C^V`. -/
-- blueprint.tex cf:tate-les-lc(i) (fibre of `N_V(j) = j.hom ∘ N_{G/V}` over `y`)
def relFibreSet (j : A ⟶ A'') (y : A'') (V : OpenNormalSubgroup G) :
    Set (Rep.quotientToInvariants A V.toSubgroup) :=
  {z | j.hom ((layerNorm A V z : Rep.quotientToInvariants A V.toSubgroup) : A) = y}

omit [TotallyDisconnectedSpace G] in
/-- Membership in `relFibreSet`: the API consumers use instead of unfolding the definition. -/
theorem mem_relFibreSet {j : A ⟶ A''} {y : A''} {V : OpenNormalSubgroup G}
    {z : Rep.quotientToInvariants A V.toSubgroup} :
    z ∈ relFibreSet j y V ↔
      j.hom ((layerNorm A V z : Rep.quotientToInvariants A V.toSubgroup) : A) = y :=
  Iff.rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transition into the relative fibre / monotonicity.** The norm transition
`N_{U/V}` (`layerNormTransition`, `V ≤ U`) takes `relFibreSet j y V` into
`relFibreSet j y U`, by norm transitivity `layerNorm_comp_normTransition`
(`N_{G/U}(N_{U/V} z) = N_{G/V} z` on underlying values), so `j.hom(N_{G/V} z) = y`
is preserved.  Reading `V := W` and `U := V`, this is exactly the load-bearing
extension lemma: a fibre element at `W` pushes forward to one at every `V ≥ W`. -/
-- blueprint.tex cf:tate-les-lc(i) (transition well defined; cofinal→all-`V` extension)
theorem relFibreMap_mem {j : A ⟶ A''} {y : A''} {V U : OpenNormalSubgroup G}
    (h : V ≤ U) {z : Rep.quotientToInvariants A V.toSubgroup} (hz : z ∈ relFibreSet j y V) :
    layerNormTransition (A := A) h z ∈ relFibreSet j y U := by
  rw [mem_relFibreSet] at hz ⊢
  rw [layerNorm_comp_normTransition h z]
  exact hz

omit [TotallyDisconnectedSpace G] in
/-- **Nonemptiness for every `V`.** This is where `LevelCompactSurjHyp A A'' j` is
consumed.  `exists_cofinal_normImageSurj` turns it into surjectivity of the
norm-image map `N_W(j)` on a *cofinal* system `S`; given `V`, pick `W ∈ S` with
`W ≤ V`.  Since `y ∈ N_G A'' ⊆ N_{G/W}(A'')^W` (`mem_universalNorms`), `W`-level
surjectivity solves it: there is `w ∈ C^W` with `j.hom(N_{G/W} w) = y`, i.e.
`w ∈ relFibreSet j y W`.  Push forward along `relFibreMap_mem` (`W ≤ V`) to obtain
a witness in `relFibreSet j y V` — the "hence for all of them" step of
`cf:tate-les-lc`(i). -/
-- blueprint.tex cf:tate-les-lc(i) (fibre nonempty from LevelCompactSurjHyp, all `V`)
theorem relFibreSet_nonempty (j : A ⟶ A'') (hsurj : LevelCompactSurjHyp A A'' j)
    {y : A''} (hy : y ∈ universalNorms A'') (V : OpenNormalSubgroup G) :
    (relFibreSet j y V).Nonempty := by
  obtain ⟨S, hcof, hSsurj⟩ := exists_cofinal_normImageSurj A A'' j hsurj
  obtain ⟨W, hWS, hWV⟩ := hcof V
  -- solve at the cofinal `W`: surjectivity of `N_W(j)` hits `y ∈ N_{G/W}(A'')^W`
  have hyW : y ∈ normImage A'' W := mem_universalNorms.mp hy W
  obtain ⟨x, hx⟩ := hSsurj W hWS ⟨y, hyW⟩
  -- `j.hom (x : A) = y`
  have hxj : j.hom ((x : normImage A W) : A) = y := by
    have h1 := congrArg (Subtype.val) hx
    rw [normImageMap_coe] at h1
    exact h1
  -- `(x : A)` is a layer norm from `W`: `(x : A) = N_{G/W} w` for some `w ∈ C^W`
  set xa : A := ((x : normImage A W) : A) with hxadef
  have hxmem : xa ∈ normImage A W := x.property
  rw [normImage, Submodule.mem_map] at hxmem
  obtain ⟨v, hv, hveq⟩ := hxmem
  rw [LinearMap.mem_range] at hv
  obtain ⟨w, rfl⟩ := hv
  have hcoe : ((layerNorm A W w : Rep.quotientToInvariants A W.toSubgroup) : A) = xa :=
    hveq
  -- hence `w ∈ relFibreSet j y W`
  have hwW : w ∈ relFibreSet j y W := by
    rw [mem_relFibreSet, hcoe]
    exact hxj
  -- push forward along the norm transition `W ≤ V`
  exact ⟨layerNormTransition (A := A) hWV w, relFibreMap_mem hWV hwW⟩

omit [TotallyDisconnectedSpace G] in
/-- **Closedness (hence compactness) of the relative fibre.** The fibre is the
preimage of the point `yV ∈ (A'')^V` (`(yV : A'') = y`, extracted from
`y ∈ N_{G/V}(A'')^V`) under the continuous composite `fixedRepMap j ∘ N_{G/V}`:
`N_{G/V}` is continuous (`layerNorm_continuous`) and `fixedRepMap j` is continuous
by the genuine "with continuous maps" datum `IsContinuousFixedMap`
(`continuous_fixedRepMap`).  The target layer `(A'')^V` is Hausdorff
(`hlcA''.t2Space`), so `{yV}` is closed and its preimage is closed. -/
-- blueprint.tex cf:tate-les-lc(i) (fibre closed: preimage of a point under `N_V(j)`)
theorem relFibreSet_isClosed (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlcA hlcA'' j) (y : A'')
    (hy : y ∈ universalNorms A'') (V : OpenNormalSubgroup G) :
    @IsClosed _ (flexFactorTopology hlcA V) (relFibreSet j y V) := by
  let tAV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  let tA''V : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) :=
      flexFactorTopology hlcA'' V
  have : @T2Space _ tA''V := hlcA''.t2Space V.toOpenSubgroup
  -- a witness `yV : (A'')^V` with `(yV : A'') = y`, from `y ∈ N_{G/V}(A'')^V`
  obtain ⟨yV, hyV⟩ : ∃ yV : Rep.quotientToInvariants A'' V.toSubgroup, (yV : A'') = y := by
    have hm : y ∈ normImage A'' V := mem_universalNorms.mp hy V
    rw [normImage, Submodule.mem_map] at hm
    obtain ⟨w, _, hwv⟩ := hm
    exact ⟨w, hwv⟩
  -- express the fibre as a preimage of `{yV}` under the continuous composite
  have hSeq : relFibreSet j y V
      = (fun z => (fixedRepMap A A'' j V.toSubgroup).hom.toLinearMap (layerNorm A V z))
          ⁻¹' {yV} := by
    ext z
    rw [mem_relFibreSet, Set.mem_preimage, Set.mem_singleton_iff, ← hyV, Subtype.ext_iff]
    rw [Representation.IntertwiningMap.toLinearMap_apply, fixedRepMap_val]
  rw [hSeq]
  exact (@isClosed_singleton _ tA''V _ _).preimage
    ((continuous_fixedRepMap hf V).comp (layerNorm_continuous hlcA V))

/-! ## The relative fibre functor `relFibreFunctor` -/

/-- The relative fibre object as a bundled topological space: the subspace
`↥(relFibreSet j y V)` of the layer `C^V`, with the level-compact layer
topology. -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre object)
@[implicit_reducible]
noncomputable def relFibreObj (hlcA : IsLevelCompact A) (j : A ⟶ A'') (y : A'')
    (V : OpenNormalSubgroup G) : TopCat.{u} :=
  let : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  TopCat.of ↥(relFibreSet j y V)

/-- The **relative fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`V ↦ ↥(relFibreSet j y V)` (with the layer subspace topology) and a morphism
`V ⟶ U` (`V ≤ U`) to the norm transition `N_{U/V}` (`layerNormTransition`)
restricted to the fibres — well defined into `relFibreSet j y U` by
`relFibreMap_mem`, continuous by `continuous_layerNormTransition`.  Functoriality
(`map_id`, `map_comp`) uses `layerNormTransition_self`/`layerNormTransition_comp`;
sections of `F` are coherent norm families over the `y`-thread.  (Note: the
functor uses only the `A`-side topology and transitions; the target-side
continuity datum `IsContinuousFixedMap` is needed only for the compactness of the
objects, `relFibreFunctor_obj_compactSpace`.) -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre inverse system)
@[implicit_reducible]
noncomputable def relFibreFunctor (hlcA : IsLevelCompact A) (j : A ⟶ A'') (y : A'') :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := relFibreObj hlcA j y V
  map {V U} f :=
    let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
    let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlcA U
    TopCat.ofHom
      { toFun := fun z =>
          ⟨layerNormTransition (A := A) (leOfHom f) z.val, relFibreMap_mem (leOfHom f) z.property⟩
        continuous_toFun :=
          ((continuous_layerNormTransition hlcA (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (layerNormTransition_self (A := A) z.val)
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (layerNormTransition_comp (leOfHom f) (leOfHom g) z.val).symm

/-! ## Per-object König inputs -/

omit [TotallyDisconnectedSpace G] in
/-- Each relative fibre object is **nonempty** (`relFibreSet_nonempty`), consuming
the level-compact surjectivity hypothesis `LevelCompactSurjHyp A A'' j`. -/
-- blueprint.tex cf:tate-les-lc(i) (fibre nonempty for all `V`)
theorem relFibreFunctor_obj_nonempty (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (hsurj : LevelCompactSurjHyp A A'' j) {y : A''} (hy : y ∈ universalNorms A'')
    (V : OpenNormalSubgroup G) :
    Nonempty ((relFibreFunctor hlcA j y).obj V) :=
  (relFibreSet_nonempty j hsurj hy V).to_subtype

omit [TotallyDisconnectedSpace G] in
/-- Each relative fibre object is a **compact space**: a closed subset
(`relFibreSet_isClosed`, using the continuity datum `IsContinuousFixedMap`) of the
compact layer `C^V` (`hlcA.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (fibre compact)
theorem relFibreFunctor_obj_compactSpace (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j) {y : A''} (hy : y ∈ universalNorms A'')
    (V : OpenNormalSubgroup G) :
    CompactSpace ((relFibreFunctor hlcA j y).obj V) := by
  let tAV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  have : CompactSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      hlcA.compactSpace V.toOpenSubgroup
  have hcompact : IsCompact (relFibreSet j y V) :=
    (relFibreSet_isClosed hlcA hlcA'' j hf y hy V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each relative fibre object is **Hausdorff** — a subspace of the Hausdorff layer
`C^V` (`hlcA.t2Space`). -/
-- blueprint.tex cf:tate-les-lc(i) (fibre Hausdorff)
theorem relFibreFunctor_obj_t2Space (hlcA : IsLevelCompact A) (j : A ⟶ A'') (y : A'')
    (V : OpenNormalSubgroup G) :
    T2Space ((relFibreFunctor hlcA j y).obj V) := by
  let tAV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  have : T2Space (Rep.quotientToInvariants A V.toSubgroup) := hlcA.t2Space V.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(relFibreSet j y V))

end ClassFieldTheory
