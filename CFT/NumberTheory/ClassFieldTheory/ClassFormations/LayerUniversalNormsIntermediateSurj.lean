/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResWLayerFixedRepBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Intermediate-layer surjectivity of the universal-norm norm transition map

This module proves the **compact-cofiltered König / Mittag–Leffler surjectivity**
of the universal-norm norm-transition map between two layers.  For a level-compact
`A : Rep k G` (`G` profinite, `[CompactSpace G]`) and open normal subgroups
`V' ≤ U'`, every layer-universal norm `x ∈ \UN_{U'}(A) = layerUniversalNorms A U'`
is the `N_{U'/V'}`-image (`layerNormTransition`) of some *`V'`-layer universal norm*
`w ∈ \UN_{V'}(A) = layerUniversalNorms A V'`:

    ∀ x ∈ \UN_{U'}(A), ∃ w ∈ \UN_{V'}(A), N_{U'/V'}(w) = x.

Equivalently `Submodule.map (layerNormTransition h) (\UN_{V'}(A)) = \UN_{U'}(A)`
(the `≤` half is `layerUniversalNorms_transition_le`; this module supplies the
reverse `≥`/surjectivity half).

## Why this is genuine compactness content

For an INFINITE profinite `G` the layer tower below `U'` has no minimal open
normal subgroup, so `\UN_{U'}(A) = ⨅_{V ≤ U'} range(N_{U'/V})` is an infinite
intersection and `image(⨅) ≠ ⨅ image` in general; the surjectivity is FALSE
without a compactness input.  Level-compactness of `A` supplies the compact fibres
that make the cofiltered inverse system of preimages have a nonempty limit
(`nonempty_sections_of_compact_t2_cofiltered_system`).

## The relative fibre system

We build, indexed over the cofiltered category `{V : OpenNormalSubgroup G // V ≤ V'}`,
the fibre `interLayerFibreSet hVU x V = { y ∈ C^V | N_{U'/V}(y) = x }` (the norm all the way
up to `U'` hits `x`), with transitions the finite norms `N_{V₂/V₁}`.  This is the
`\UN_{U'}`-analogue of `unFibreFunctor` (`UNFibreSystem.lean`, whose top layer is the
whole group `G` and target `universalNorms A`); here the "top" is the intermediate
layer `U'` and the index is restricted to `V ≤ V'`.  A section is a coherent norm
thread `(y_V)_{V ≤ V'}` with `N_{V₂/V₁}(y_{V₁}) = y_{V₂}` and `N_{U'/V}(y_V) = x`;
its `V'`-component `w = y_{V'}` satisfies `N_{U'/V'}(w) = x` and, by coherence,
`w ∈ range(N_{V'/W})` for every `W ≤ V'`, i.e. `w ∈ \UN_{V'}(A)`.

## Reuse

The König engine `nonempty_sections_of_compact_t2_cofiltered_system`
(`CompactTateLimitExact.lean`); the layer norm API `layerNormTransition`,
`layerNormTransition_comp`, `layerNormTransition_self`, `continuous_layerNormTransition`,
`flexFactorTopology`, `IsLevelCompact.{compactSpace,t2Space}`; `layerUniversalNorms`,
`mem_layerUniversalNorms` (`LayerUniversalNorms.lean`).  No new mathematics.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-! ## The cofiltered index `{V : OpenNormalSubgroup G // V ≤ V'}` -/

/-- The lower set `{V : OpenNormalSubgroup G // V ≤ V'}` is a cofiltered order
category: any two elements have a common lower bound `V₁ ⊓ V₂ ≤ V'`, and homs in a
preorder are unique. -/
-- blueprint.tex cf:universal-norms-lc (cofiltered fibre index below the layer V')
instance relIicCofiltered (V' : OpenNormalSubgroup G) :
    IsCofiltered {V : OpenNormalSubgroup G // V ≤ V'} where
  cone_objs X Y := ⟨⟨X.val ⊓ Y.val, le_trans inf_le_left X.property⟩,
    homOfLE (show (⟨X.val ⊓ Y.val, _⟩ : {V // V ≤ V'}).val ≤ X.val from inf_le_left),
    homOfLE (show (⟨X.val ⊓ Y.val, _⟩ : {V // V ≤ V'}).val ≤ Y.val from inf_le_right), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨V', le_refl V'⟩⟩

/-! ## The relative fibre set and its König facts -/

/-- The relative fibre-defining set inside the layer `C^V = Rep.quotientToInvariants A V`, for
`V ≤ V' ≤ U'`: the set of `y` whose finite-layer norm all the way up to `U'`,
`N_{U'/V}(y)`, equals `x`. -/
-- blueprint.tex cf:universal-norms-lc (relative fibre `N_{U'/V}⁻¹({x})` in the layer C^V)
def interLayerFibreSet {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U')
    (x : Rep.quotientToInvariants A U'.toSubgroup) (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    Set (Rep.quotientToInvariants A V.val.toSubgroup) :=
  {y | layerNormTransition (A := A) (V.property.trans hVU) y = x}

/-- Membership in the relative fibre set (its defining condition). -/
theorem mem_interLayerFibreSet {V' U' : OpenNormalSubgroup G} {hVU : V' ≤ U'}
    {x : Rep.quotientToInvariants A U'.toSubgroup} {V : {V : OpenNormalSubgroup G // V ≤ V'}}
    {y : Rep.quotientToInvariants A V.val.toSubgroup} :
    y ∈ interLayerFibreSet hVU x V ↔ layerNormTransition (A := A) (V.property.trans hVU) y = x :=
  Iff.rfl

/-- The relative fibre is **nonempty** when `x ∈ \UN_{U'}(A)`: since
`x ∈ range(N_{U'/V})` for every `V ≤ U'` (in particular `V ≤ V' ≤ U'`), there is
`y ∈ C^V` with `N_{U'/V}(y) = x`. -/
-- blueprint.tex cf:universal-norms-lc (relative fibre nonempty from x ∈ \UN_{U'})
theorem interLayerFibreSet_nonempty {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U')
    {x : Rep.quotientToInvariants A U'.toSubgroup} (hx : x ∈ layerUniversalNorms A U')
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    (interLayerFibreSet hVU x V).Nonempty := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ((mem_layerUniversalNorms.mp hx) ⟨V.val, V.property.trans
      hVU⟩)
  exact ⟨y, mem_interLayerFibreSet.mpr hy⟩

/-- The relative fibre is **closed** (hence compact) in the layer: it is the
preimage `N_{U'/V}⁻¹({x})` of the point `x`, a closed set since `N_{U'/V}` is
continuous (`continuous_layerNormTransition`) into the Hausdorff layer `C^{U'}`
(`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (relative fibre closed)
theorem interLayerFibreSet_isClosed (hlc : IsLevelCompact A) {V' U' : OpenNormalSubgroup G}
    (hVU : V' ≤ U') (x : Rep.quotientToInvariants A U'.toSubgroup)
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    @IsClosed _ (flexFactorTopology hlc V.val) (interLayerFibreSet hVU x V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.val.toSubgroup) :=
    flexFactorTopology hlc V.val
  let tU : TopologicalSpace (Rep.quotientToInvariants A U'.toSubgroup) := flexFactorTopology hlc U'
  have : T2Space (Rep.quotientToInvariants A U'.toSubgroup) := hlc.t2Space U'.toOpenSubgroup
  have hSeq : interLayerFibreSet hVU x V
      = (fun z : Rep.quotientToInvariants A V.val.toSubgroup =>
          layerNormTransition (A := A) (V.property.trans hVU) z) ⁻¹' {x} := by
    ext z
    rw [mem_interLayerFibreSet, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hSeq]
  exact (isClosed_singleton (x := x)).preimage (continuous_layerNormTransition hlc _)

/-! ## The relative fibre functor -/

/-- The norm transition `N_{V₂/V₁}` takes the relative fibre over `V₁` into the
relative fibre over `V₂` (for `V₁ ≤ V₂ ≤ V'`), by norm transitivity
(`layerNormTransition_comp`, `N_{U'/V₂}(N_{V₂/V₁}(y)) = N_{U'/V₁}(y)`). -/
-- blueprint.tex cf:universal-norms-lc (transition well defined into the relative fibre)
theorem interLayerFibreMap_mem {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U')
    (x : Rep.quotientToInvariants A U'.toSubgroup) {V₁ V₂ : {V : OpenNormalSubgroup G // V ≤ V'}}
    (h : V₁.val ≤ V₂.val) {y : Rep.quotientToInvariants A V₁.val.toSubgroup}
    (hy : y ∈ interLayerFibreSet hVU x V₁) :
    layerNormTransition (A := A) h y ∈ interLayerFibreSet hVU x V₂ := by
  rw [mem_interLayerFibreSet] at hy ⊢
  rw [layerNormTransition_comp h (V₂.property.trans hVU) y]
  exact hy

/-- The relative fibre object as a bundled topological space: the subspace
`↥(interLayerFibreSet hVU x V)` of the layer `C^V`, with the level-compact layer
topology.

`@[implicit_reducible]`: a transparent wrapper (`TopCat.of` of the fibre subtype), so the
elements of the fibre object read as elements of the subtype. -/
-- blueprint.tex cf:universal-norms-lc (relative fibre object)
@[implicit_reducible]
noncomputable def interLayerFibreObj (hlc : IsLevelCompact A) {V' U' : OpenNormalSubgroup G}
    (hVU : V' ≤ U') (x : Rep.quotientToInvariants A U'.toSubgroup)
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) : TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A V.val.toSubgroup) := flexFactorTopology hlc
      V.val
  TopCat.of ↥(interLayerFibreSet hVU x V)

/-- The **relative fibre functor** `F : {V // V ≤ V'} ⥤ TopCat`, sending
`V ↦ ↥(interLayerFibreSet hVU x V)` and a morphism `V₁ ⟶ V₂` (`V₁ ≤ V₂`) to the norm
transition `N_{V₂/V₁}` restricted to the fibres — well defined by `interLayerFibreMap_mem`,
continuous by `continuous_layerNormTransition`.  Sections are coherent norm
threads below `V'` mapping to `x` at the top layer `U'`.

`@[implicit_reducible]`: a transparent functor literal (object = `interLayerFibreObj`, map =
`TopCat.ofHom` of the restricted norm transition), so sections read through `.obj`/`.map`. -/
-- blueprint.tex cf:universal-norms-lc (relative fibre inverse system)
@[implicit_reducible]
noncomputable def interLayerFibreFunctor (hlc : IsLevelCompact A) {V' U' : OpenNormalSubgroup G}
    (hVU : V' ≤ U') (x : Rep.quotientToInvariants A U'.toSubgroup) :
    {V : OpenNormalSubgroup G // V ≤ V'} ⥤ TopCat.{u} where
  obj V := interLayerFibreObj hlc hVU x V
  map {V₁ V₂} f :=
    letI tV : TopologicalSpace (Rep.quotientToInvariants A V₁.val.toSubgroup) :=
      flexFactorTopology hlc V₁.val
    letI tU : TopologicalSpace (Rep.quotientToInvariants A V₂.val.toSubgroup) :=
      flexFactorTopology hlc V₂.val
    TopCat.ofHom
      { toFun := fun y =>
          ⟨layerNormTransition (A := A) (leOfHom f) y.val,
            interLayerFibreMap_mem hVU x (leOfHom f) y.property⟩
        continuous_toFun :=
          ((continuous_layerNormTransition hlc (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id V := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_self (A := A) y.val)
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_comp (leOfHom f) (leOfHom g) y.val).symm

/-! ## Per-object König inputs -/

/-- Each relative fibre object is **nonempty** (`interLayerFibreSet_nonempty`). -/
-- blueprint.tex cf:universal-norms-lc (relative fibre nonempty)
theorem interLayerFibreFunctor_obj_nonempty (hlc : IsLevelCompact A)
    {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U')
    {x : Rep.quotientToInvariants A U'.toSubgroup} (hx : x ∈ layerUniversalNorms A U')
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    Nonempty ((interLayerFibreFunctor hlc hVU x).obj V) :=
  (interLayerFibreSet_nonempty hVU hx V).to_subtype

/-- Each relative fibre object is a **compact space**: a closed subset
(`interLayerFibreSet_isClosed`) of the compact layer `C^V` (`hlc.compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (relative fibre compact)
theorem interLayerFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A)
    {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U') (x : Rep.quotientToInvariants A U'.toSubgroup)
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    CompactSpace ((interLayerFibreFunctor hlc hVU x).obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.val.toSubgroup) :=
    flexFactorTopology hlc V.val
  have : CompactSpace (Rep.quotientToInvariants A V.val.toSubgroup) :=
    hlc.compactSpace V.val.toOpenSubgroup
  have hcompact : IsCompact (interLayerFibreSet hVU x V) :=
    (interLayerFibreSet_isClosed hlc hVU x V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each relative fibre object is **Hausdorff** — a subspace of the Hausdorff layer
`C^V` (`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (relative fibre Hausdorff)
theorem interLayerFibreFunctor_obj_t2Space (hlc : IsLevelCompact A)
    {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U') (x : Rep.quotientToInvariants A U'.toSubgroup)
    (V : {V : OpenNormalSubgroup G // V ≤ V'}) :
    T2Space ((interLayerFibreFunctor hlc hVU x).obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.val.toSubgroup) :=
    flexFactorTopology hlc V.val
  have : T2Space (Rep.quotientToInvariants A V.val.toSubgroup) := hlc.t2Space V.val.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(interLayerFibreSet hVU x V))

/-! ## The surjectivity theorem -/

/-- **Intermediate-layer König surjectivity of the universal-norm norm map.**  For
a level-compact `A : Rep k G` and open normal subgroups `V' ≤ U'`, every layer
universal norm `x ∈ \UN_{U'}(A)` is the `N_{U'/V'}`-image
(`layerNormTransition hVU`) of some `V'`-layer universal norm `w ∈ \UN_{V'}(A)`.

Proof: apply the compact cofiltered-limit lemma
`nonempty_sections_of_compact_t2_cofiltered_system` to the relative fibre system
`interLayerFibreFunctor hlc hVU x` (nonempty by `x ∈ \UN_{U'}`, compact/Hausdorff by
level-compactness).  A section `(y_V)_{V ≤ V'}` is a coherent norm thread with
`N_{U'/V}(y_V) = x`; take `w = y_{V'}`.  Its top-layer fibre condition gives
`N_{U'/V'}(w) = x`, and coherence `N_{V'/W}(y_W) = w` for every `W ≤ V'` gives
`w ∈ range(N_{V'/W})`, i.e. `w ∈ \UN_{V'}(A)`. -/
-- blueprint.tex cf:tate-les-lc-surj (level-compact intermediate-layer norm surjectivity)
theorem exists_layerUniversalNorms_layerNormTransition_eq (hlc : IsLevelCompact A)
    {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U')
    {x : Rep.quotientToInvariants A U'.toSubgroup} (hx : x ∈ layerUniversalNorms A U') :
    ∃ w : Rep.quotientToInvariants A V'.toSubgroup, w ∈ layerUniversalNorms A V' ∧
      layerNormTransition (A := A) hVU w = x := by
  set F := interLayerFibreFunctor hlc hVU x ⋙ forget TopCat with hF
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (interLayerFibreFunctor hlc hVU x).obj V |>.str)
      (fun V => interLayerFibreFunctor_obj_compactSpace hlc hVU x V)
      (fun V => interLayerFibreFunctor_obj_t2Space hlc hVU x V)
      (fun V => interLayerFibreFunctor_obj_nonempty hlc hVU hx V)
      (fun {V W} f => ((interLayerFibreFunctor hlc hVU x).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  set top : {V : OpenNormalSubgroup G // V ≤ V'} := ⟨V', le_refl V'⟩ with htop
  set w : Rep.quotientToInvariants A V'.toSubgroup := (s top).val with hw
  refine ⟨w, ?_, ?_⟩
  · -- `w ∈ \UN_{V'}(A)`: an `N_{V'/W}`-norm for every `W ≤ V'`, by thread coherence.
    rw [mem_layerUniversalNorms]
    rintro ⟨W, hWV'⟩
    have hle : (⟨W, hWV'⟩ : {V : OpenNormalSubgroup G // V ≤ V'}) ≤ top := hWV'
    have hcoh := F.sections_property ⟨s, hs⟩ (homOfLE hle)
    exact LinearMap.mem_range.mpr ⟨(s ⟨W, hWV'⟩).val, congrArg Subtype.val hcoh⟩
  · -- top-layer fibre condition: `N_{U'/V'}(w) = x`.
    exact (mem_interLayerFibreSet (hVU := hVU) (x := x) (V := top)).mp (s top).property

/-- **Intermediate-layer surjectivity as a `Submodule.map` equality.**  For a
level-compact `A` and `V' ≤ U'`, the norm-transition map carries `\UN_{V'}(A)`
exactly onto `\UN_{U'}(A)`:
`Submodule.map (N_{U'/V'}) (\UN_{V'}(A)) = \UN_{U'}(A)`.  The `≤` half is
`layerUniversalNorms_transition_le` (norms of norms are norms); the `≥` half is the
König surjectivity `exists_layerUniversalNorms_layerNormTransition_eq`. -/
-- blueprint.tex cf:tate-les-lc-surj (`N_{U'/V'} : \UN_{V'} ↠ \UN_{U'}` as a map-equality)
theorem layerUniversalNorms_map_transition_eq (hlc : IsLevelCompact A)
    {V' U' : OpenNormalSubgroup G} (hVU : V' ≤ U') :
    Submodule.map (layerNormTransition (A := A) hVU) (layerUniversalNorms A V')
      = layerUniversalNorms A U' := by
  refine le_antisymm (layerUniversalNorms_transition_le hVU) (fun x hx => ?_)
  obtain ⟨w, hw, hwx⟩ := exists_layerUniversalNorms_layerNormTransition_eq hlc hVU hx
  exact ⟨w, hw, hwx⟩

end ClassFieldTheory

/-! ## The `↥W` closed-subgroup instantiation -/

namespace ClassFieldTheory

section ResW

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (C : Rep.{0} ℤ G) (W : OpenNormalSubgroup G)

omit [TotallyDisconnectedSpace G] in
/-- **König surjectivity of the `↥W` universal-norm norm map.**  Over the closed
(profinite) subgroup `↥(W : Subgroup G)`, with `res C := Rep.res W.subtype C`
level-compact, the norm-transition map `N_{U'/V'}` carries `\UN_{V'}(res C)` onto
`\UN_{U'}(res C)`: every `x ∈ \UN_{U'}(res C)` is the `layerNormTransition` image of
some `w ∈ \UN_{V'}(res C)`.

This is the closed-subgroup instantiation of
`exists_layerUniversalNorms_layerNormTransition_eq` at the profinite group
`↥(W : Subgroup G)` (all its group/topology instances infer; `CompactSpace` from
`OpenSubgroup.instCompactSpaceCoeSubgroup`) and the restricted representation
`Rep.res W.subtype C`, feeding the divisibility-transport parent
`dual-5-3-1-1-6-1-1-2-3-2-4-2-2-3-1-2`. -/
-- blueprint.tex cf:tate-les-lc-surj (level-compact norm surjectivity, restricted to ↥W)
theorem exists_res_layerUniversalNorms_layerNormTransition_eq
    (hlc : IsLevelCompact (Rep.res (W : Subgroup G).subtype C))
    {V' U' : OpenNormalSubgroup ↥(W : Subgroup G)} (hVU : V' ≤ U')
    {x : Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C) U'.toSubgroup}
    (hx : x ∈ layerUniversalNorms (Rep.res (W : Subgroup G).subtype C) U') :
    ∃ w : Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C) V'.toSubgroup,
      w ∈ layerUniversalNorms (Rep.res (W : Subgroup G).subtype C) V' ∧
      layerNormTransition (A := Rep.res (W : Subgroup G).subtype C) hVU w = x :=
  exists_layerUniversalNorms_layerNormTransition_eq hlc hVU hx

-- NOTE.  The `Submodule.map`-equality packaging over `↥W`,
-- `Submodule.map (layerNormTransition hVU) (\UN_{V'}(res C)) = \UN_{U'}(res C)`,
-- is available in general (`layerUniversalNorms_map_transition_eq`), but its `k = ℤ`
-- instantiation over `Rep.res W.subtype C` hits the `AddCommGroup.toIntModule` vs
-- `invariants.module` `ℤ`-module diamond at the `Submodule.map` LHS.  The genuine
-- surjectivity content is delivered above as the `∃`-form
-- `exists_res_layerUniversalNorms_layerNormTransition_eq`; a consumer that needs the
-- map-equality can obtain it inside its own module-instance environment (e.g. with
-- `attribute [local instance] Rep.hV2`) via `le_antisymm` of
-- `layerUniversalNorms_transition_le` and the `∃`-form.

end ResW

end ClassFieldTheory
