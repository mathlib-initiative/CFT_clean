/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFixedClosed

public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Part 9: the whole-group kernel short exact sequence over `G`

Blueprint `\label{cf:tate-les-lc}`(i) takes as input a left-exact sequence
`0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules **with continuous maps**.  The
downstream terminal-snake Θ⁰ machinery (`tateLES_exact_at_A'_zero`,
`universalNorms_map_surjective_unSurjHyp`) therefore requires a genuine
whole-group short exact sequence with an explicit kernel object, its inclusion,
level-compactness and continuity data.

Given only `j : A ⟶ A''` with `IsLevelCompact A`, `IsLevelCompact A''` and the
continuity datum `hj : IsContinuousFixedMap hlcA hlcA'' j`, this module supplies
that data by taking `A' := kernel j` (the categorical kernel in the abelian
category `Rep k G`) with inclusion `i := kernel.ι j`.

## Main definitions / results

* `ClassFieldTheory.invSubMap f U` — the restriction of a `Rep` morphism
  `f : A ⟶ B` to the fixed layers `A^U → B^U` (for an arbitrary open subgroup
  `U`, not necessarily normal).
* `ClassFieldTheory.subLevelCompact` — from a left-exact `i, j` of
  level-compact modules with continuous `j`, the induced level-compact structure
  on `A'` (topology on each `A'^U` induced from `A^U` along `invSubMap i`).
* `ClassFieldTheory.subIsContinuousFixedMap` — the inclusion `i` is a
  continuous fixed map for that structure.
* `ClassFieldTheory.kerHij` / `kerHexact` / `kerHmono` — the categorical SES
  data for `A' = kernel j`, `i = kernel.ι j`.
* `ClassFieldTheory.kerLevelCompact` / `kerIsContinuousFixedMap` — the
  level-compactness and inclusion-continuity data for the kernel object, ready to
  feed `tateLES_exact_at_A'_zero`.

## Key mathematical steps

The only non-formal step is compactness of the induced layer `A'^U`: for a
*general* open subgroup `U` (the `IsLevelCompact` structure demands all open
subgroups, while the continuity datum `hj` only covers *normal* subgroups) we
descend to an open normal `N ≤ U` (which exists in a compact group,
`IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one`) and observe
that `range (invSubMap i U) = ker (fixedRepMap j at N) ∘ (inclusion A^U ↪ A^N)⁻¹`,
a preimage under the continuous inclusion `sigmaMap A 1` of the closed `N`-layer
kernel (`isClosed_ker_fixedRepMap`).  The induced topology then makes the
inclusion a closed embedding of a compact space, hence compact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The layer restriction of a `Rep` morphism -/

/-- **The restriction of `f : A ⟶ B` to the fixed layers `A^U → B^U`** for an
arbitrary open subgroup `U` (not necessarily normal).  On underlying vectors it
is `f.hom`; well-definedness is `hom_comm_apply`.  For normal `U` this agrees on
the nose with `fixedRepMap A B f U` (`invSubMap_eq_fixedRepMap`), but we need the
map for all open subgroups (the `IsLevelCompact` topology field ranges over all
open subgroups). -/
-- blueprint.tex cf:tate-les-lc(i) (induced layer map `A'^U → A^U`)
def invSubMap {A B : Rep k G} (f : A ⟶ B) (U : OpenSubgroup G) :
    invSub A U →ₗ[k] invSub B U where
  toFun a := ⟨f.hom (a : A), by
    rw [mem_invSub]
    intro u
    rw [← Rep.hom_comm_apply, (mem_invSub.mp a.property) u]⟩
  map_add' a b := by
    apply Subtype.ext
    change f.hom ((a : A) + (b : A)) = f.hom (a : A) + f.hom (b : A)
    rw [map_add]
  map_smul' m a := by
    apply Subtype.ext
    change f.hom (m • (a : A)) = m • f.hom (a : A)
    rw [map_smul]

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem invSubMap_val {A B : Rep k G} (f : A ⟶ B) (U : OpenSubgroup G)
    (a : invSub A U) : (invSubMap f U a : B) = f.hom (a : A) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem invSubMap_injective {A B : Rep k G} {f : A ⟶ B}
    (hmono : Function.Injective f.hom.toLinearMap) (U : OpenSubgroup G) :
    Function.Injective (invSubMap f U) := by
  intro a b hab
  have h := congrArg Subtype.val hab
  rw [invSubMap_val, invSubMap_val] at h
  exact Subtype.ext (hmono h)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- On a *normal* subgroup `U`, `invSubMap i U` is (as a function) the layer
coefficient map `fixedRepMap A B f U`. -/
theorem invSubMap_apply_eq_fixedRepMap {A B : Rep k G} (f : A ⟶ B)
    (U : OpenNormalSubgroup G) (a : invSub A U.toOpenSubgroup) :
    (invSubMap f U.toOpenSubgroup a : B)
      = ((fixedRepMap A B f U.toSubgroup).hom a : B) := by
  rw [invSubMap_val, fixedRepMap_val]

/-! ## Range of the inclusion layer map = kernel of the quotient layer map -/

variable {A A'' : Rep k G} {j : A ⟶ A''}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- For a left-exact `A' →ⁱ A →ʲ A''`, a `U`-fixed vector `y` is in the image of
`invSubMap i U` iff it is killed by `j` (i.e. lies in the kernel of the induced
`j`-layer map).  Forward is `hexact.apply_apply_eq_zero`; backward produces a
`U`-fixed preimage from `hexact` and injectivity of `i`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^U = ker(N_U j) ∩ A^U`)
theorem mem_range_invSubMap_iff {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenSubgroup G) (y : invSub A U) :
    y ∈ Set.range (invSubMap i U) ↔ j.hom (y : A) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [invSubMap_val]
    exact hexact.apply_apply_eq_zero (a : A')
  · intro h
    obtain ⟨b, hb⟩ := (hexact (y : A)).mp h
    have hbU : b ∈ invSub A' U := by
      rw [mem_invSub]
      intro u
      apply hmono
      change i.hom (A'.ρ (u : G) b) = i.hom b
      rw [Rep.hom_comm_apply, show i.hom b = (y : A) from hb]
      exact (mem_invSub.mp y.property) u
    exact ⟨⟨b, hbU⟩, by apply Subtype.ext; rw [invSubMap_val]; exact hb⟩

/-! ## The induced level topology on `A'` -/

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- For an open normal `N` inside the open subgroup `U`, the image of
`invSubMap i U` is the preimage, under the inclusion `sigmaMap A 1 : A^U → A^N`,
of the kernel of the `N`-layer map `fixedRepMap j`.  Shared step of
`isClosed_range_invSubMap_weakImage` and `isClosed_range_invSubMap`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^U = ker(N_U j) ∩ A^U`, read through `A^N`)
theorem range_invSubMap_eq_preimage_ker {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenSubgroup G) (N : OpenNormalSubgroup G)
    (hσ : ∀ v : G, v ∈ N.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ U) :
    Set.range (invSubMap i U)
      = (sigmaMap A (1 : G) hσ) ⁻¹'
        (SetLike.coe
          (LinearMap.ker (fixedRepMap A A'' j N.toSubgroup).hom.toLinearMap)) := by
  ext y
  rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
    mem_range_invSubMap_iff hexact hmono]
  -- `(fixedRepMap j) (sigmaMap A 1 y) = 0 ↔ j.hom (y : A) = 0`
  have key : ((fixedRepMap A A'' j N.toSubgroup).hom.toLinearMap
      (sigmaMap A (1 : G) hσ y) : A'') = j.hom (y : A) := by
    change ((fixedRepMap A A'' j N.toSubgroup).hom
      (sigmaMap A (1 : G) hσ y) : A'') = j.hom (y : A)
    rw [fixedRepMap_val, sigmaMap_apply]
    simp
  rw [← key]
  exact ZeroMemClass.coe_eq_zero

/-- The topology on the fixed layer `A'^U` induced from the compact Hausdorff
layer `A^U` along `invSubMap i U`. -/
-- blueprint.tex cf:tate-les-lc(i) (the residual layer topology on `A'^U`)
@[reducible] noncomputable def subTopology {A' : Rep k G} (hlcA : IsLevelCompact A)
    (i : A' ⟶ A) (U : OpenSubgroup G) : TopologicalSpace (invSub A' U) :=
  TopologicalSpace.induced (invSubMap i U) (hlcA.topology U)

/-- **The image of `invSubMap i U` is closed in `A^U`, from the weak image
datum.**  For a general open `U`, descend to an open normal `N ≤ U`: the image is
the preimage, under the continuous inclusion `sigmaMap A 1 : A^U → A^N`, of the
closed kernel `ker (fixedRepMap j)` at `N`
(`isClosed_ker_fixedRepMap_weakImage`).  This is the `WeakLevelT2ContMap`-consuming
variant: the only place `hlcA''`/`hj` entered the original argument was that
`N`-layer kernel closedness, which needs exactly the weak datum's T2 + continuity
content — not image-term level-compactness. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^U ⊆ A^U` closed, weak image datum)
theorem isClosed_range_invSubMap_weakImage {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (wd : WeakLevelT2ContMap hlcA j) (U : OpenSubgroup G) :
    @IsClosed _ (hlcA.topology U) (Set.range (invSubMap i U)) := by
  let tU := hlcA.topology U
  -- Choose an open normal subgroup `N ≤ U`.
  obtain ⟨N, hN⟩ :=
    IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      (U.isClopen) (one_mem U)
  have hNU : ∀ v : G, v ∈ N.toOpenSubgroup → v ∈ U := fun v hv => hN hv
  have hσ : ∀ v : G, v ∈ N.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ U := by
    intro v hv; simpa using hNU v hv
  -- The inclusion `A^U ↪ A^N`, `a ↦ a`, is continuous.
  have hιAcont : @Continuous _ _ (hlcA.topology U)
      (hlcA.topology N.toOpenSubgroup) (sigmaMap A (1 : G) hσ) :=
    hlcA.continuous_sigmaMap U N.toOpenSubgroup (1 : G) hσ
  let := hlcA.topology N.toOpenSubgroup
  -- The `N`-layer kernel of `fixedRepMap j` is closed.
  have hkerN := isClosed_ker_fixedRepMap_weakImage wd N
  -- range (invSubMap i U) = (sigmaMap A 1) ⁻¹' (ker (fixedRepMap j at N)).
  rw [range_invSubMap_eq_preimage_ker hexact hmono U N hσ]
  exact hkerN.preimage hιAcont

/-- **The image of `invSubMap i U` is closed in `A^U`.**  Historical
`hlcA''`-based interface, kept so every existing consumer stays green.
Mathematically it is the special case of `isClosed_range_invSubMap_weakImage`
with the weak datum `WeakLevelT2ContMap.of_isLevelCompact hj`; delegating through
that forgetful constructor makes the elaborator `whnf`-reduce the packed
structure and blows the budget, so we retain the direct proof (identical to
`isClosed_range_invSubMap_weakImage` with the `hlcA''` kernel-closedness). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^U ⊆ A^U` closed)
theorem isClosed_range_invSubMap {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j) (U : OpenSubgroup G) :
    @IsClosed _ (hlcA.topology U) (Set.range (invSubMap i U)) := by
  let tU := hlcA.topology U
  obtain ⟨N, hN⟩ :=
    IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      (U.isClopen) (one_mem U)
  have hNU : ∀ v : G, v ∈ N.toOpenSubgroup → v ∈ U := fun v hv => hN hv
  have hσ : ∀ v : G, v ∈ N.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ U := by
    intro v hv; simpa using hNU v hv
  have hιAcont : @Continuous _ _ (hlcA.topology U)
      (hlcA.topology N.toOpenSubgroup) (sigmaMap A (1 : G) hσ) :=
    hlcA.continuous_sigmaMap U N.toOpenSubgroup (1 : G) hσ
  let := hlcA.topology N.toOpenSubgroup
  have hkerN := isClosed_ker_fixedRepMap hj N
  rw [range_invSubMap_eq_preimage_ker hexact hmono U N hσ]
  exact hkerN.preimage hιAcont

/-- **The induced level-compact structure on `A'`** for a left-exact sequence
`A' →ⁱ A →ʲ A''` of level-compact modules with continuous `j`.  Each layer `A'^U`
carries the topology induced from `A^U` along `invSubMap i U`; compactness comes
from `isClosed_range_invSubMap`, the remaining fields transport along the
injective inclusion. -/
-- blueprint.tex cf:tate-les-lc(i) (level-compactness of the kernel object `A'`)
noncomputable def subLevelCompact {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    IsLevelCompact A' where
  discrete := by
    intro a
    have hset : {g : G | A'.ρ g a = a} = {g : G | A.ρ g (i.hom a) = i.hom a} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h; rw [← Rep.hom_comm_apply, h]
      · intro h
        apply hmono
        change i.hom (A'.ρ g a) = i.hom a
        rw [Rep.hom_comm_apply]; exact h
    rw [hset]; exact hlcA.discrete (i.hom a)
  topology U := subTopology hlcA i U
  compactSpace U := by
    let := hlcA.topology U
    let := subTopology hlcA i U
    have := hlcA.compactSpace U
    have hemb : Topology.IsClosedEmbedding (invSubMap i U) :=
      { toIsInducing := ⟨rfl⟩
        injective := invSubMap_injective hmono U
        isClosed_range := isClosed_range_invSubMap hexact hmono hlcA hlcA'' hj U }
    exact hemb.compactSpace
  t2Space U := by
    let := hlcA.topology U
    let := subTopology hlcA i U
    have := hlcA.t2Space U
    exact (show Topology.IsEmbedding (invSubMap i U) from
      ⟨⟨rfl⟩, invSubMap_injective hmono U⟩).t2Space
  topologicalAddGroup U := by
    let := hlcA.topology U
    have := hlcA.topologicalAddGroup U
    exact isTopologicalAddGroup_induced (invSubMap i U)
  continuous_sigmaMap U V σ hσ := by
    let := hlcA.topology U
    let := hlcA.topology V
    let := subTopology hlcA i U
    let := subTopology hlcA i V
    refine continuous_induced_rng.2 ?_
    have key : (⇑(invSubMap i V)) ∘ (⇑(sigmaMap A' σ hσ))
        = (⇑(sigmaMap A σ hσ)) ∘ (⇑(invSubMap i U)) := by
      funext a
      apply Subtype.ext
      change i.hom (A'.ρ σ (a : A')) = A.ρ σ (i.hom (a : A'))
      exact Rep.hom_comm_apply i σ (a : A')
    rw [key]
    exact (hlcA.continuous_sigmaMap U V σ hσ).comp continuous_induced_dom

/-- **The inclusion `i : A' ⟶ A` is a continuous fixed map** for the induced
level-compact structure `subLevelCompact`: on each normal layer the coefficient
map `fixedRepMap i` agrees with `invSubMap i`, which is continuous by definition
of the induced topology. -/
-- blueprint.tex cf:tate-les-lc(i) (the inclusion is a continuous map)
theorem subIsContinuousFixedMap {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    IsContinuousFixedMap (subLevelCompact hexact hmono hlcA hlcA'' hj) hlcA i := by
  intro U
  let := hlcA.topology U.toOpenSubgroup
  let := subTopology hlcA i U.toOpenSubgroup
  -- The induced-topology inclusion `invSubMap i` is continuous.
  have hcd : @Continuous _ _ (subTopology hlcA i U.toOpenSubgroup)
      (hlcA.topology U.toOpenSubgroup) (invSubMap i U.toOpenSubgroup) :=
    continuous_induced_dom
  -- `fixedRepMap i` agrees with `invSubMap i` on underlying vectors.
  refine hcd.congr (fun a => ?_)
  exact Subtype.ext (invSubMap_apply_eq_fixedRepMap i U a)

/-! ## The categorical kernel SES data for `A' = kernel j` -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `kernel.ι j ≫ j = 0` (blueprint left-exactness `i ≫ j = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (`i ≫ j = 0` for `A' = ker j`)
theorem kerHij (j : A ⟶ A'') : kernel.ι j ≫ j = 0 := kernel.condition j

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `kernel.ι j` is injective on underlying linear maps (it is a monomorphism). -/
-- blueprint.tex cf:tate-les-lc(i) (`hmono` for `A' = ker j`)
theorem kerHmono (j : A ⟶ A'') :
    Function.Injective (kernel.ι j).hom.toLinearMap :=
  (Rep.mono_iff_injective (kernel.ι j)).1 inferInstance

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `A' = kernel j` is left-exact: `0 → ker j →ⁱ A →ʲ A''`. -/
-- blueprint.tex cf:tate-les-lc(i) (`hexact` for `A' = ker j`)
theorem kerHexact (j : A ⟶ A'') :
    Function.Exact (kernel.ι j).hom.toLinearMap j.hom.toLinearMap := by
  have hS := (ShortComplex.kernelSequence_exact j).map
    (forget₂ (Rep k G) (ModuleCat k))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hS
  rw [LinearMap.exact_iff]
  exact hS.symm

/-- **Level-compactness of the whole-group kernel `A' = kernel j`**, derived from
`hlcA`, `hlcA''` and the continuity datum `hj`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-compactness of `ker j`)
noncomputable def kerLevelCompact (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    IsLevelCompact (kernel j) :=
  subLevelCompact (kerHexact j) (kerHmono j) hlcA hlcA'' hj

/-- **The kernel inclusion `kernel.ι j` is a continuous fixed map** for
`kerLevelCompact`. -/
-- blueprint.tex cf:tate-les-lc(i) (kernel inclusion continuous)
theorem kerIsContinuousFixedMap (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    IsContinuousFixedMap (kerLevelCompact hlcA hlcA'' hj) hlcA (kernel.ι j) :=
  subIsContinuousFixedMap (kerHexact j) (kerHmono j) hlcA hlcA'' hj

/-! ## Weak-image-datum variants of the kernel level-compactness chain

The whole chain above consumes `hlcA''`/`hj` **only** to prove closedness of the
`N`-layer kernel `ker (fixedRepMap j)` (`isClosed_ker_fixedRepMap`), which needs
exactly the T2 + continuity content of the weak image datum
(`WeakLevelT2ContMap`) — *not* image-term level-compactness of `A''` (refuted for
abstract level-compact formation modules).  We therefore re-run the chain against
a `wd : WeakLevelT2ContMap hlcA j` in place of `hlcA''`+`hj`.  The bodies are
identical to the strong versions with `isClosed_range_invSubMap_weakImage wd`
replacing `isClosed_range_invSubMap hlcA'' hj`; the strong declarations above are
retained verbatim so every existing consumer stays green (delegating them through
`WeakLevelT2ContMap.of_isLevelCompact` triggers a `whnf` elaboration blow-up on
the packed structure, so they keep their direct proofs). -/

/-- **The weak-image-datum induced level-compact structure on `A'`.**  Identical
to `subLevelCompact` but consuming `wd : WeakLevelT2ContMap hlcA j` in place of
`hlcA''`+`hj`; compactness of each layer comes from
`isClosed_range_invSubMap_weakImage`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-compactness of `A'`, weak image datum)
noncomputable def subLevelCompact_weakImage {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (wd : WeakLevelT2ContMap hlcA j) :
    IsLevelCompact A' where
  discrete := by
    intro a
    have hset : {g : G | A'.ρ g a = a} = {g : G | A.ρ g (i.hom a) = i.hom a} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h; rw [← Rep.hom_comm_apply, h]
      · intro h
        apply hmono
        change i.hom (A'.ρ g a) = i.hom a
        rw [Rep.hom_comm_apply]; exact h
    rw [hset]; exact hlcA.discrete (i.hom a)
  topology U := subTopology hlcA i U
  compactSpace U := by
    let := hlcA.topology U
    let := subTopology hlcA i U
    have := hlcA.compactSpace U
    have hemb : Topology.IsClosedEmbedding (invSubMap i U) :=
      { toIsInducing := ⟨rfl⟩
        injective := invSubMap_injective hmono U
        isClosed_range := isClosed_range_invSubMap_weakImage hexact hmono hlcA wd U }
    exact hemb.compactSpace
  t2Space U := by
    let := hlcA.topology U
    let := subTopology hlcA i U
    have := hlcA.t2Space U
    exact (show Topology.IsEmbedding (invSubMap i U) from
      ⟨⟨rfl⟩, invSubMap_injective hmono U⟩).t2Space
  topologicalAddGroup U := by
    let := hlcA.topology U
    have := hlcA.topologicalAddGroup U
    exact isTopologicalAddGroup_induced (invSubMap i U)
  continuous_sigmaMap U V σ hσ := by
    let := hlcA.topology U
    let := hlcA.topology V
    let := subTopology hlcA i U
    let := subTopology hlcA i V
    refine continuous_induced_rng.2 ?_
    have key : (⇑(invSubMap i V)) ∘ (⇑(sigmaMap A' σ hσ))
        = (⇑(sigmaMap A σ hσ)) ∘ (⇑(invSubMap i U)) := by
      funext a
      apply Subtype.ext
      change i.hom (A'.ρ σ (a : A')) = A.ρ σ (i.hom (a : A'))
      exact Rep.hom_comm_apply i σ (a : A')
    rw [key]
    exact (hlcA.continuous_sigmaMap U V σ hσ).comp continuous_induced_dom

/-- **The inclusion `i : A' ⟶ A` is a continuous fixed map** for
`subLevelCompact_weakImage` (weak-image-datum variant of
`subIsContinuousFixedMap`). -/
-- blueprint.tex cf:tate-les-lc(i) (inclusion continuous, weak image datum)
theorem subIsContinuousFixedMap_weakImage {A' : Rep k G} {i : A' ⟶ A}
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA : IsLevelCompact A) (wd : WeakLevelT2ContMap hlcA j) :
    IsContinuousFixedMap (subLevelCompact_weakImage hexact hmono hlcA wd) hlcA i := by
  intro U
  let := hlcA.topology U.toOpenSubgroup
  let := subTopology hlcA i U.toOpenSubgroup
  have hcd : @Continuous _ _ (subTopology hlcA i U.toOpenSubgroup)
      (hlcA.topology U.toOpenSubgroup) (invSubMap i U.toOpenSubgroup) :=
    continuous_induced_dom
  refine hcd.congr (fun a => ?_)
  exact Subtype.ext (invSubMap_apply_eq_fixedRepMap i U a)

/-- **Level-compactness of the whole-group kernel `A' = kernel j` from the weak
image datum** (weak-image-datum variant of `kerLevelCompact`). -/
-- blueprint.tex cf:tate-les-lc(i) (level-compactness of `ker j`, weak image datum)
noncomputable def kerLevelCompact_weakImage (hlcA : IsLevelCompact A)
    (wd : WeakLevelT2ContMap hlcA j) :
    IsLevelCompact (kernel j) :=
  subLevelCompact_weakImage (kerHexact j) (kerHmono j) hlcA wd

/-- **The kernel inclusion `kernel.ι j` is a continuous fixed map** for
`kerLevelCompact_weakImage` (weak-image-datum variant of
`kerIsContinuousFixedMap`). -/
-- blueprint.tex cf:tate-les-lc(i) (kernel inclusion continuous, weak image datum)
theorem kerIsContinuousFixedMap_weakImage (hlcA : IsLevelCompact A)
    (wd : WeakLevelT2ContMap hlcA j) :
    IsContinuousFixedMap (kerLevelCompact_weakImage hlcA wd) hlcA (kernel.ι j) :=
  subIsContinuousFixedMap_weakImage (kerHexact j) (kerHmono j) hlcA wd

end ClassFieldTheory
