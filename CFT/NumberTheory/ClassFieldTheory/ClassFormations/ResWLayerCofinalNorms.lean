/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResWLayerFixedRepBridge

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Connected

/-!
# Cofinality of the whole-`G` normal family below a `↥W` layer

`\label{cf:universal-norms}` — child `dual-5-3-1-1-6-1-1-2-3-2-4-2-2-3-1-2-3` of the
`res`-restriction of `\UN`-column divisibility to a closed subgroup
`↥(W : Subgroup G)`.

For `U' : OpenNormalSubgroup ↥W` whose "preimage" open subgroup `U₀ ≤ W` (an open
subgroup of `G`, normal in `↥W`) satisfies `U₀.subgroupOf W = U'.toSubgroup`, we
show that the whole-`G` normal family

    { V.subgroupOf W  :  V : OpenNormalSubgroup G,  V ≤ U₀ }

(packaged via `resOpenNormalSubgroup`) is **cofinal from below** in the family of
all open normal `V' ⊴ ↥W` with `V' ≤ U'`.  Because `G` is profinite, every open
subgroup of `↥W` contains an open normal `V ⊴ G` with `V ≤ U₀`
(`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`), and such a `V`
gives `V.subgroupOf W ⊴ ↥W`, `V.subgroupOf W ≤ U'`.

Since the finite-norm-image family
`V' ↦ LinearMap.range (layerNormTransition (Rep.res W.subtype C) (V' ≤ U'))` is
order-decreasing (norm transitivity, `layerNormTransition_comp`), the infimum over
**all** `V' ≤ U'` (i.e. `layerUniversalNorms (Rep.res W.subtype C) U'`) equals the
infimum over just the cofinal whole-`G` normal subfamily.  This is the bridge that
expresses the `↥W`-layer universal norms purely in terms of whole-`G` normal-layer
norm images.

## Main results

* `ClassFieldTheory.layerNormTransition_range_mono` — antitonicity of the
  finite-norm-image ranges in the lower index.
* `ClassFieldTheory.cofinalNormInf` — the infimum of the finite-norm-image
  ranges along a family `ι → {V' // V' ≤ U'}`, and `layerUniversalNorms_le_range`
  / `cofinalNormInf_le` / `le_cofinalNormInf`, the `iInf` API used to compare it to
  `layerUniversalNorms`.  Stated with abstract coefficient ring `k` so no
  `ℤ`-module instance friction arises at the point of use.
* `ClassFieldTheory.exists_wholeG_resOpenNormalSubgroup_le` — cofinality: every
  open normal `V' ⊴ ↥W` contains `V.subgroupOf W` for some `V ⊴ G`, `V ≤ U₀`.
* `ClassFieldTheory.layerUniversalNorms_res_eq_cofinalNormInf` — the resulting
  inf-equality expressing `layerUniversalNorms (Rep.res W.subtype C) U'` as the
  infimum over the whole-`G` normal cofinal subfamily.

## Reuse

`layerUniversalNorms` / `layerNormTransition` / `layerNormTransition_comp`
(`ClassFieldTheory.LayerUniversalNorms` / `UniversalNormLimits`),
`resOpenNormalSubgroup` (`ClassFieldTheory.ResWLayerFixedRepBridge`),
`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`
(`Mathlib.Topology.Algebra.ClopenNhdofOne`).  No new mathematics, no weakening.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

section AbstractInf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Antitonicity of the finite-norm-image ranges.**  For `V₁ ≤ V₂ ≤ U` the norm
image `N_{U/V₁}C^{V₁}` is contained in `N_{U/V₂}C^{V₂}`: by norm transitivity
(`layerNormTransition_comp`) the transition `V₁ → U` factors through `V₂ → U`, so
its range is smaller. -/
-- blueprint.tex cf:universal-norms (`N_{U/V₁}C^{V₁} ⊆ N_{U/V₂}C^{V₂}` for `V₁ ≤ V₂`)
theorem layerNormTransition_range_mono {A : Rep k G} {V₁ V₂ U : OpenNormalSubgroup G}
    (h₁₂ : V₁ ≤ V₂) (h₂ : V₂ ≤ U) :
    LinearMap.range (layerNormTransition (A := A) (h₁₂.trans h₂)) ≤
      LinearMap.range (layerNormTransition (A := A) h₂) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨layerNormTransition (A := A) h₁₂ a, by rw [layerNormTransition_comp h₁₂ h₂]⟩

/-- `layerUniversalNorms A U` is contained in each finite-norm-image range
`N_{U/V'}C^{V'}` for `V' ≤ U` (it is an `iInf` term). -/
-- blueprint.tex cf:universal-norms (`N_U C ⊆ N_{U/V'}C^{V'}`)
theorem layerUniversalNorms_le_range {A : Rep k G} {V' U : OpenNormalSubgroup G}
    (h : V' ≤ U) :
    layerUniversalNorms A U ≤ LinearMap.range (layerNormTransition (A := A) h) := by
  intro a ha
  rw [mem_layerUniversalNorms] at ha
  exact ha ⟨V', h⟩

/-- The infimum of the finite-norm-image ranges `N_{U'/V'}C^{V'}` along a family
`φ : ι → {V' // V' ≤ U'}`.  Kept as an abstract-`k` definition so that when it is
instantiated at `k = ℤ` no competing `AddCommGroup.toIntModule`/`invariants.module`
`ℤ`-module instance is re-synthesised (the module structure is fixed once here, at
abstract `k`). -/
-- blueprint.tex cf:universal-norms (`varprojlim` along a cofinal subfamily)
noncomputable def cofinalNormInf (A : Rep k G) (U' : OpenNormalSubgroup G) {ι : Type*}
    (φ : ι → {V' : OpenNormalSubgroup G // V' ≤ U'}) :
    Submodule k (Rep.quotientToInvariants A U'.toSubgroup) :=
  ⨅ i : ι, LinearMap.range (layerNormTransition (A := A) (φ i).property)

theorem cofinalNormInf_le (A : Rep k G) (U' : OpenNormalSubgroup G) {ι : Type*}
    (φ : ι → {V' : OpenNormalSubgroup G // V' ≤ U'}) (i : ι) :
    cofinalNormInf A U' φ ≤ LinearMap.range (layerNormTransition (A := A) (φ i).property) :=
  iInf_le _ i

theorem le_cofinalNormInf (A : Rep k G) (U' : OpenNormalSubgroup G) {ι : Type*}
    (φ : ι → {V' : OpenNormalSubgroup G // V' ≤ U'})
    {p : Submodule k (Rep.quotientToInvariants A U'.toSubgroup)}
    (h : ∀ i, p ≤ LinearMap.range (layerNormTransition (A := A) (φ i).property)) :
    p ≤ cofinalNormInf A U' φ :=
  le_iInf h

/-- Membership in the cofinal norm infimum, proved once here at abstract `k` (like
`mem_layerUniversalNorms`) so that consumers at `k = ℤ` obtain the `∀`-form with the
definition's module instance baked in — never re-synthesising the competing
`AddCommGroup.toIntModule`/`invariants.module` `ℤ`-module instance. -/
theorem mem_cofinalNormInf {A : Rep k G} {U' : OpenNormalSubgroup G} {ι : Type*}
    {φ : ι → {V' : OpenNormalSubgroup G // V' ≤ U'}}
    {a : Rep.quotientToInvariants A U'.toSubgroup} :
    a ∈ cofinalNormInf A U' φ ↔
      ∀ i, a ∈ LinearMap.range (layerNormTransition (A := A) (φ i).property) := by
  rw [cofinalNormInf, Submodule.mem_iInf]

end AbstractInf

section ResWLayerCofinal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (C : Rep ℤ G) (W : OpenNormalSubgroup G)
  (U' : OpenNormalSubgroup ↥(W : Subgroup G))
variable {U₀ : Subgroup G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The `↥W`-layer `resOpenNormalSubgroup W V` of a whole-`G` open normal `V ≤ U₀`
is `≤ U'`, using the "preimage" identity `U₀.subgroupOf W = U'.toSubgroup`. -/
-- blueprint.tex cf:universal-norms (`V.subgroupOf W ≤ U'` for `V ≤ U₀`)
theorem resOpenNormalSubgroup_le_U' (hU₀W : U₀ ≤ (W : Subgroup G))
    (hU₀ : U₀.subgroupOf (W : Subgroup G) = U'.toSubgroup)
    {V : OpenNormalSubgroup G} (hVU₀ : (V : Subgroup G) ≤ U₀) :
    resOpenNormalSubgroup W V (hVU₀.trans hU₀W) ≤ U' := by
  intro x hx
  -- `x ∈ V.subgroupOf W`  ⟹  `(x : G) ∈ V ≤ U₀`  ⟹  `x ∈ U₀.subgroupOf W = U'`
  have hx' : x ∈ (V : Subgroup G).subgroupOf (W : Subgroup G) := hx
  have hxV : (x : G) ∈ (V : Subgroup G) := (Subgroup.mem_subgroupOf).mp hx'
  have hxU₀ : (x : G) ∈ U₀ := hVU₀ hxV
  have hmem : x ∈ U₀.subgroupOf (W : Subgroup G) := (Subgroup.mem_subgroupOf).mpr hxU₀
  rw [hU₀] at hmem
  exact hmem

/-- **Cofinality of the whole-`G` normal family below a `↥W` layer.**  Every open
normal `V' ⊴ ↥W` contains `V.subgroupOf W` for some open normal `V ⊴ G` with
`V ≤ U₀`.  Reason: `S := V'.map W.subtype` is an open subgroup of `G` (image of the
open `V'` under the open embedding `↥W ↪ G`), so `U₀ ⊓ S` is an open neighbourhood
of `1`, and profiniteness of `G` supplies an open normal `V ⊴ G` inside it; then
`V ≤ U₀` and `V ≤ S` give `V.subgroupOf W ≤ V'`. -/
-- blueprint.tex cf:universal-norms (whole-`G` normal family cofinal below a `↥W` layer)
theorem exists_wholeG_resOpenNormalSubgroup_le (hU₀W : U₀ ≤ (W : Subgroup G))
    (hU₀open : IsOpen (U₀ : Set G)) (V' : OpenNormalSubgroup ↥(W : Subgroup G)) :
    ∃ (V : OpenNormalSubgroup G) (hVU₀ : (V : Subgroup G) ≤ U₀),
      resOpenNormalSubgroup W V (hVU₀.trans hU₀W) ≤ V' := by
  -- `S`: the image of `V'` in `G` (an open subgroup contained in `W`).
  set S : Subgroup G := (V'.toSubgroup).map (W : Subgroup G).subtype with hS
  have hWopen : IsOpen ((W : Subgroup G) : Set G) := W.toOpenSubgroup.isOpen
  have hSopen : IsOpen (S : Set G) := by
    rw [hS, Subgroup.coe_map, Subgroup.coe_subtype]
    exact hWopen.isOpenMap_subtypeVal _ V'.toOpenSubgroup.isOpen
  -- `U₀ ⊓ S` is an open neighbourhood of `1`.
  have hUopen : IsOpen (((U₀ ⊓ S : Subgroup G)) : Set G) := by
    rw [Subgroup.coe_inf]; exact hU₀open.inter hSopen
  have h1 : (1 : G) ∈ (((U₀ ⊓ S : Subgroup G)) : Set G) := (U₀ ⊓ S).one_mem
  obtain ⟨H, hH⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1
  -- `H ≤ U₀ ⊓ S`.
  have hHle : (H : Subgroup G) ≤ U₀ ⊓ S := fun x hx => hH hx
  refine ⟨H, le_trans hHle inf_le_left, ?_⟩
  -- `H.subgroupOf W ≤ V'`.
  intro x hx
  have hx' : x ∈ (H : Subgroup G).subgroupOf (W : Subgroup G) := hx
  have hxH : (x : G) ∈ (H : Subgroup G) := (Subgroup.mem_subgroupOf).mp hx'
  have hxS : (x : G) ∈ S := (le_trans hHle inf_le_right) hxH
  rw [hS, Subgroup.mem_map] at hxS
  obtain ⟨y, hyV', hyx⟩ := hxS
  rw [Subgroup.coe_subtype] at hyx
  have hyx' : y = x := Subtype.ext hyx
  rw [← hyx']
  exact hyV'

/-- The **cofinal whole-`G` normal subfamily** below `U'`, as a map into the index
`{V' : OpenNormalSubgroup ↥W // V' ≤ U'}`, sending `V ≤ U₀` to `resOpenNormalSubgroup
W V`. -/
-- blueprint.tex cf:universal-norms (indexing map of the whole-`G` cofinal subfamily)
@[implicit_reducible]
def resCofinalFamily (hU₀W : U₀ ≤ (W : Subgroup G))
    (hU₀ : U₀.subgroupOf (W : Subgroup G) = U'.toSubgroup) :
    {V : OpenNormalSubgroup G // (V : Subgroup G) ≤ U₀} →
      {V' : OpenNormalSubgroup ↥(W : Subgroup G) // V' ≤ U'} :=
  fun V => ⟨resOpenNormalSubgroup W V.val (V.property.trans hU₀W),
    resOpenNormalSubgroup_le_U' W U' hU₀W hU₀ V.property⟩

/-- **Inf-equality bridging the `↥W`-layer universal norms to whole-`G` norm
images.**  The per-layer universal norms `layerUniversalNorms (Rep.res W.subtype C)
U'` — the infimum of the finite-norm-image ranges over **all** open normal
`V' ⊴ ↥W` with `V' ≤ U'` — equal the infimum over just the cofinal whole-`G`
normal subfamily `{ V : OpenNormalSubgroup G // V ≤ U₀ }` (via `resCofinalFamily`).

Two inequalities: the whole-`G` subfamily is contained in the full `↥W` family
(giving `≤`, via `layerUniversalNorms_le_range`), and it is cofinal from below by
`exists_wholeG_resOpenNormalSubgroup_le` together with the antitonicity
`layerNormTransition_range_mono` (giving `≥`). -/
-- blueprint.tex cf:universal-norms (`\UN`-column over `↥W` as a whole-`G` cofinal inf)
theorem layerUniversalNorms_res_eq_cofinalNormInf (hU₀W : U₀ ≤ (W : Subgroup G))
    (hU₀open : IsOpen (U₀ : Set G))
    (hU₀ : U₀.subgroupOf (W : Subgroup G) = U'.toSubgroup) :
    layerUniversalNorms (Rep.res (W : Subgroup G).subtype C) U'
      = cofinalNormInf (Rep.res (W : Subgroup G).subtype C) U'
          (resCofinalFamily W U' hU₀W hU₀) := by
  set A := Rep.res (W : Subgroup G).subtype C with hA
  set φ := resCofinalFamily W U' hU₀W hU₀ with hφ
  apply le_antisymm
  · -- `N_{U'}(A) ≤` each cofinal term, hence `≤` the cofinal infimum
    exact le_cofinalNormInf A U' φ (fun V => layerUniversalNorms_le_range (φ V).property)
  · -- cofinality + antitonicity: `cofinalNormInf ≤` each full-`↥W` term
    rw [layerUniversalNorms]
    apply le_iInf
    rintro ⟨V', hV'U'⟩
    obtain ⟨V, hVU₀, hresV⟩ :=
      exists_wholeG_resOpenNormalSubgroup_le W hU₀W hU₀open V'
    exact le_trans (cofinalNormInf_le A U' φ ⟨V, hVU₀⟩)
      (layerNormTransition_range_mono hresV hV'U')

end ResWLayerCofinal

end ClassFieldTheory
