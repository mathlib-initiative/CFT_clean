/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Relative base-`V` coherent-thread section for a per-layer universal norm

This module supplies, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`), a fixed open normal `V : OpenNormalSubgroup G`, and a
**per-layer universal norm** `a₀ ∈ layerUniversalNorms A V`, a **coherent thread**
below `V` through `a₀`:

    ∃ s : ∀ W ≤ V, A^W,  (∀ W, N_{V/W}(s_W) = a₀)  ∧  (∀ W₁ ≤ W₂, N_{W₂/W₁}(s_{W₁}) = s_{W₂}).

It is the **relative** (level-`V`, non-invariant target) analogue of the
single-target König infrastructure `preimFibre*` in
`CFT/ClassFormations/NegOneNormPreimageASubFibre.lean`.  There the target is a
`G`-invariant `c₀ ∈ C^G` compared through `N_{G/W}`; here the target is the
`V`-level element `a₀` compared through the **relative** norm transition
`N_{V/W} : A^W → A^V` (`layerNormTransition (h : W ≤ V)`), over the cofiltered
index `{W ≤ V}`.

Crucially the per-level fibre `F_W(a₀) = { x ∈ A^W | N_{V/W}(x) = a₀ }` is
**nonempty for every `W ≤ V` unconditionally**, because
`a₀ ∈ layerUniversalNorms A V = ⋂_{W ≤ V} range(N_{V/W})`
(`mem_layerUniversalNorms`) says exactly that `a₀` is an `N_{V/W}`-norm at every
level `W ≤ V`.  So — unlike the level-`U` target `z` of the crux
`exists_fixedRep_A'_normTransition_eq`, whose top-level fibre IS the crux (hence
circular) — the base-`V` thread is a genuine, non-circular König assembly.

## What this feeds

This is recipe step (1) of the "route B" discharge of the universal-norm
middle-exactness crux (`exists_fixedRep_A'_normTransition_eq`,
`CFT/ClassFormations/UNSurjectivityColumnElementBridge.lean`): it turns the
level-pair datum `a₀ ∈ \UN_V(A)` into a coherent norm thread below `V`, the input
a whole-group `layerNormLimit A` family is built from.  It is `hznorm`-free and
firewall-clean.

## Reuse

`flexFactorTopology`, `continuous_layerNormTransition` from `FlexibilityProduct`;
`layerNormTransition`, `layerNormTransition_comp`, `layerNormTransition_self`,
`continuous_layerNormTransition` from `UniversalNormLimits`/
`RestrictedDeflationTransition`; `layerUniversalNorms`, `mem_layerUniversalNorms`
from `LayerUniversalNorms`; `nonempty_sections_of_compact_t2_cofiltered_system`
from `CompactTateLimitExact`.  No chapter notions are reintroduced locally.

## Import discipline

Imports none of the seven forbidden negative-descent modules; no `hdiv`, no
coherent `A''` thread, no new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

-- Dedicated sub-namespace for the base-`V` coherent-thread König scaffolding, to
-- avoid fully-qualified name collisions with the level-pair fibre system in
-- `UNRelFibreSystem.lean` (both live in `ClassFieldTheory`).
namespace RelBaseV

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-! ## The relative fibre set, objects, and inverse-system functor over `{W ≤ V}` -/

/-- **The relative base-`V` fibre set** `F_W(a₀) = { x ∈ A^W | N_{V/W}(x) = a₀ }`,
the preimage of the level-`V` target `a₀` under the relative norm transition
`N_{V/W} = layerNormTransition (h : W ≤ V)`. -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre set)
noncomputable def relFibreSet (A : Rep k G) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    Set (Rep.quotientToInvariants A Wj.val.toSubgroup) :=
  (fun x => layerNormTransition (A := A) Wj.property x) ⁻¹' {a₀}

theorem mem_relFibreSet {V : OpenNormalSubgroup G} {a₀ : Rep.quotientToInvariants A V.toSubgroup}
    {Wj : {W : OpenNormalSubgroup G // W ≤ V}} {x : Rep.quotientToInvariants A Wj.val.toSubgroup} :
    x ∈ relFibreSet A a₀ Wj ↔ layerNormTransition (A := A) Wj.property x = a₀ := by
  rw [relFibreSet, Set.mem_preimage, Set.mem_singleton_iff]

/-- **The relative fibre object** at a finer level `Wj = ⟨W, W ≤ V⟩`: the subspace
`F_W(a₀)` of the compact layer `A^W`, with the `flexFactorTopology` subspace
topology, bundled as a `TopCat`. -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre object)
@[implicit_reducible]
noncomputable def relFibreObj (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  TopCat.of ↥(relFibreSet A a₀ Wj)

/-- **The fibre is closed** in the compact layer `A^W`: it is the preimage of the
point `a₀` under the continuous relative norm transition
`N_{V/W} = layerNormTransition Wj.2` (`continuous_layerNormTransition`), and `{·}`
is closed in the Hausdorff level-`V` layer (`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre closed)
theorem relFibreSet_isClosed (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    @IsClosed _ (flexFactorTopology hlc Wj.val) (relFibreSet A a₀ Wj) := by
  rw [relFibreSet]
  let tW : TopologicalSpace (Rep.quotientToInvariants A Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  have : @T2Space _ tV := hlc.t2Space V.toOpenSubgroup
  have hcont : @Continuous _ _ tW tV (fun x => layerNormTransition (A := A) Wj.property x) :=
    continuous_layerNormTransition hlc Wj.property
  exact isClosed_singleton.preimage hcont

/-- **Fibre-preservation of the transition** `N_{W₂/W₁} = layerNormTransition h`:
it carries `F_{W₁}(a₀)` into `F_{W₂}(a₀)`.  This is the norm transitivity
`N_{V/W₂} ∘ N_{W₂/W₁} = N_{V/W₁}` (`layerNormTransition_comp`): if
`N_{V/W₁}(x) = a₀` then `N_{V/W₂}(N_{W₂/W₁} x) = N_{V/W₁}(x) = a₀`. -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre transition well defined)
theorem relFibreMap_mem {V : OpenNormalSubgroup G} (a₀ : Rep.quotientToInvariants A V.toSubgroup)
    {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}} (h : W₁ ≤ W₂)
    {x : Rep.quotientToInvariants A W₁.val.toSubgroup} (hx : x ∈ relFibreSet A a₀ W₁) :
    layerNormTransition (A := A) (Subtype.coe_le_coe.mpr h) x ∈ relFibreSet A a₀ W₂ := by
  rw [mem_relFibreSet] at hx ⊢
  rw [layerNormTransition_comp (Subtype.coe_le_coe.mpr h) W₂.property x, hx]

-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre transition)
@[implicit_reducible]
noncomputable def relFibreHom (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup)
    {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}} (h : W₁ ≤ W₂) :
    relFibreObj hlc a₀ W₁ ⟶ relFibreObj hlc a₀ W₂ :=
  letI _tW₁ : TopologicalSpace (Rep.quotientToInvariants A W₁.val.toSubgroup) :=
      flexFactorTopology hlc W₁.val
  letI _tW₂ : TopologicalSpace (Rep.quotientToInvariants A W₂.val.toSubgroup) :=
      flexFactorTopology hlc W₂.val
  TopCat.ofHom
    { toFun := fun x =>
        ⟨layerNormTransition (A := A) (Subtype.coe_le_coe.mpr h) x.val,
          relFibreMap_mem a₀ h x.property⟩
      continuous_toFun :=
        ((continuous_layerNormTransition hlc (Subtype.coe_le_coe.mpr h)).comp
          continuous_induced_dom).subtype_mk _ }

/-- **The relative base-`V` fibre inverse-system functor** over the cofiltered
index `{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre inverse system)
@[implicit_reducible]
noncomputable def relFibreFunctor (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) :
    {W : OpenNormalSubgroup G // W ≤ V} ⥤ TopCat.{u} where
  obj Wj := relFibreObj hlc a₀ Wj
  map {W₁ W₂} f := relFibreHom hlc a₀ (leOfHom f)
  map_id Wj := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    exact layerNormTransition_self x.val
  map_comp {W₁ W₂ W₃} f g := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    exact (layerNormTransition_comp (Subtype.coe_le_coe.mpr (leOfHom f))
      (Subtype.coe_le_coe.mpr (leOfHom g)) x.val).symm

/-- **The fibre object is a compact space**: a closed subset
(`relFibreSet_isClosed`) of the compact layer `A^W` (`hlc.compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre compact)
theorem relFibreObj_compactSpace (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    CompactSpace ((relFibreFunctor hlc a₀).obj Wj) := by
  let tW : TopologicalSpace (Rep.quotientToInvariants A Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  have : @CompactSpace _ tW := hlc.compactSpace Wj.val.toOpenSubgroup
  have hcompact : @IsCompact _ tW (relFibreSet A a₀ Wj) :=
    (relFibreSet_isClosed hlc a₀ Wj).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- **The fibre object is Hausdorff**: a subspace of the Hausdorff layer `A^W`
(`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre Hausdorff)
theorem relFibreObj_t2Space (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    T2Space ((relFibreFunctor hlc a₀).obj Wj) := by
  let tW : TopologicalSpace (Rep.quotientToInvariants A Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  have : @T2Space _ tW := hlc.t2Space Wj.val.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(relFibreSet A a₀ Wj))

/-! ## Per-level nonemptiness and the Kőnig coherent thread -/

/-- **Per-level fibre nonemptiness (unconditional, non-circular).**  For
`a₀ ∈ layerUniversalNorms A V`, every fibre `F_W(a₀)` (`W ≤ V`) is nonempty: by
`mem_layerUniversalNorms`, `a₀` is an `N_{V/W}`-norm at every `W ≤ V`, i.e. there
is `x ∈ A^W` with `N_{V/W}(x) = a₀`.  This is the crucial difference from the
level-`U` target `z` of the crux, whose top-level fibre would be the crux itself. -/
-- blueprint.tex cf:universal-norms-lc (relative base-`V` fibre nonempty from `\UN_V`)
theorem relFibreSet_nonempty_of_mem_layerUniversalNorms {V : OpenNormalSubgroup G}
    {a₀ : Rep.quotientToInvariants A V.toSubgroup} (ha₀ : a₀ ∈ layerUniversalNorms A V)
    (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    (relFibreSet A a₀ Wj).Nonempty := by
  obtain ⟨x, hx⟩ := (mem_layerUniversalNorms.mp ha₀) Wj
  exact ⟨x, by rw [mem_relFibreSet]; exact hx⟩

/-- **The relative base-`V` coherent thread (Kőnig).**  For
`a₀ ∈ layerUniversalNorms A V`, the cofiltered system of nonempty compact
Hausdorff fibres over `{W ≤ V}` admits a coherent section: a norm-thread
`s : ∀ W ≤ V, A^W` with `N_{V/W}(s_W) = a₀` at every level and
`N_{W₂/W₁}(s_{W₁}) = s_{W₂}` for `W₁ ≤ W₂`.  Proved via
`nonempty_sections_of_compact_t2_cofiltered_system`.

This is the base-`V`, non-invariant-target analogue of
`preimFibre_coherent_section`; unlike that lemma it needs NO separate
nonemptiness hypothesis — `relFibreSet_nonempty_of_mem_layerUniversalNorms`
discharges it from `ha₀`. -/
-- blueprint.tex cf:universal-norms-lc (base-`V` coherent norm thread, unconditional)
theorem relFibre_coherent_thread (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    {a₀ : Rep.quotientToInvariants A V.toSubgroup} (ha₀ : a₀ ∈ layerUniversalNorms A V) :
    ∃ s : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V}, Rep.quotientToInvariants A Wj.val.toSubgroup,
      (∀ Wj, layerNormTransition (A := A) Wj.property (s Wj) = a₀) ∧
        ∀ {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}}
          (h : (W₁ : OpenNormalSubgroup G) ≤ W₂),
          layerNormTransition (A := A) h (s W₁) = s W₂ := by
  have : IsCofiltered {W : OpenNormalSubgroup G // W ≤ V} :=
    inferInstanceAs (IsCofiltered ↥(Set.Iic V))
  set FF := relFibreFunctor hlc a₀ ⋙ forget TopCat with hFF
  have hsec : FF.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system FF
      (fun Wj => (relFibreFunctor hlc a₀).obj Wj |>.str)
      (fun Wj => relFibreObj_compactSpace hlc a₀ Wj)
      (fun Wj => relFibreObj_t2Space hlc a₀ Wj)
      (fun Wj => (relFibreSet_nonempty_of_mem_layerUniversalNorms ha₀ Wj).to_subtype)
      (fun {_W₁ _W₂} f => ((relFibreFunctor hlc a₀).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun Wj => (s Wj).val, fun Wj => ?_, ?_⟩
  · have := (s Wj).property
    rw [mem_relFibreSet] at this
    exact this
  · intro W₁ W₂ h
    exact congrArg Subtype.val (hs (homOfLE (Subtype.coe_le_coe.mp h)))

/-- **Base-`V` value read-off:** the `V`-coordinate of the coherent thread is
`a₀` itself.  (`N_{V/V} = 𝟙` via `layerNormTransition_self`.)  Recorded so a
downstream whole-group assembly can pin the thread's `V`-slice to `a₀`. -/
-- blueprint.tex cf:universal-norms-lc (base-`V` thread pins `V`-slice to `a₀`)
theorem relFibre_coherent_thread_top (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    {a₀ : Rep.quotientToInvariants A V.toSubgroup} (ha₀ : a₀ ∈ layerUniversalNorms A V) :
    ∃ s : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V}, Rep.quotientToInvariants A Wj.val.toSubgroup,
      s ⟨V, le_refl V⟩ = a₀ ∧
      (∀ Wj, layerNormTransition (A := A) Wj.property (s Wj) = a₀) ∧
        ∀ {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}}
          (h : (W₁ : OpenNormalSubgroup G) ≤ W₂),
          layerNormTransition (A := A) h (s W₁) = s W₂ := by
  obtain ⟨s, hfib, hcoh⟩ := relFibre_coherent_thread hlc ha₀
  refine ⟨s, ?_, hfib, hcoh⟩
  have hf := hfib ⟨V, le_refl V⟩
  rwa [layerNormTransition_self] at hf

end RelBaseV

end ClassFieldTheory
