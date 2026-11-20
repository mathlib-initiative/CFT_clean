/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Connected

/-!
# Profinite non-degeneracy passes to open subgroups

Task `dual-5-3-1-1-6-1-1-2-3-2-4-3-3-1-1-p1-1-1`.

The engine's profinite non-degeneracy premise `NoMinimalOpenNormal`
(`LayerUniversalNorms.lean:86`) is a *true property* of an open subgroup of a
non-degenerate compact profinite group: it says the group has no minimal open
normal subgroup, equivalently (in the profinite world) that the group is
infinite.  Being of finite index, an open subgroup of an infinite profinite
group is again infinite, hence again non-degenerate.  This module supplies that
implication as a genuine `instance`, so consumers such as
`resTorsion_universalNorms_ker_le_range`
(`ResTorsionUNColumnLift.lean`) no longer have to carry
`[NoMinimalOpenNormal ↥W]` as a hypothesis — it is discharged automatically from
`[NoMinimalOpenNormal G]`.

Route:
* `infinite_of_noMinimalOpenNormal` : `NoMinimalOpenNormal G ⇒ Infinite G`
  (a finite profinite group has `⊥` open, contradicting `exists_lt ⊥`).
* `infinite_subtype_of_isOpen` : an open subgroup of an infinite compact group is
  infinite (it has finite index, so `Finite ↥V` would force `Finite G`).
* `noMinimalOpenNormal_subtype` : `Infinite ↥U` + profinite ⇒ `NoMinimalOpenNormal ↥U`
  — every open normal `V ⊆ ↥U` strictly contains `V ⊓ M` for an open normal `M`
  avoiding a nontrivial point of the (infinite, hence nontrivial) `V`, the point
  separated off by the profinite neighbourhood basis of `1`
  (`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`).

Pure infrastructure; no blueprint content beyond the standing profinite
non-degeneracy convention. -/

@[expose] public section

namespace ClassFieldTheory

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A non-degenerate compact profinite group is infinite: if it were finite then
`⊥` would be an open normal subgroup with nothing strictly below it, contradicting
`NoMinimalOpenNormal.exists_lt`. -/
theorem infinite_of_noMinimalOpenNormal [NoMinimalOpenNormal G] : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro hfin
  -- In a finite `T1` space `{1}` is open, so `⊥` is an open (normal) subgroup.
  have hbot_open : IsOpen ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    have h1 : IsClosed ({(1 : G)}ᶜ) := (Set.toFinite _).isClosed
    simpa only [compl_compl] using h1.isOpen_compl
  let B : OpenNormalSubgroup G := { toSubgroup := ⊥, isOpen' := hbot_open }
  obtain ⟨W, hW⟩ := NoMinimalOpenNormal.exists_lt (G := G) B
  -- `⊥ = B ≤ W` (every subgroup contains `1`), contradicting `W < B`.
  have hBW : B ≤ W := by
    intro x hx
    have hx1 : x = 1 := Subgroup.mem_bot.mp hx
    subst hx1
    exact one_mem W
  exact absurd (le_antisymm hW.le hBW) hW.ne

omit [TotallyDisconnectedSpace G] in
/-- An open subgroup `V` of an infinite compact group `G` is itself infinite:
it has finite index (finite quotient), so a finite `↥V` would force a finite `G`
via `Subgroup.finite_iff_finite_and_finiteIndex`. -/
theorem infinite_subtype_of_isOpen [Infinite G] {V : Subgroup G}
    (hV : IsOpen (V : Set G)) : Infinite ↥V := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (not_finite_iff_infinite.mpr ‹Infinite G›)
    ((Subgroup.finite_iff_finite_and_finiteIndex V).mpr ⟨hfin, inferInstance⟩)

/-- **Profinite non-degeneracy passes to open subgroups.**  For `G` a
non-degenerate compact profinite group and `U` an open subgroup, the open subgroup
`↥U` is again non-degenerate.

`↥U` is infinite (open ⇒ finite index ⇒ infinite, since `G` is infinite by
`infinite_of_noMinimalOpenNormal`).  Given any open normal `V ⊆ ↥U`, `↥V` is
infinite too, so `V` contains a point `x ≠ 1`; the profinite neighbourhood basis
of `1` supplies an open normal `M ⊆ {x}ᶜ`, and then `V ⊓ M < V` (it drops `x`). -/
theorem noMinimalOpenNormal_subtype [NoMinimalOpenNormal G] (U : OpenSubgroup G) :
    NoMinimalOpenNormal ↥(U : Subgroup G) := by
  have : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp U.isClosed.isCompact
  have : Infinite G := infinite_of_noMinimalOpenNormal
  have : Infinite ↥(U : Subgroup G) := infinite_subtype_of_isOpen U.isOpen
  refine ⟨fun V => ?_⟩
  -- `V` is open in `↥U`, hence `↥V` is infinite (as `↥U` is infinite).
  have : Infinite ↥(V : Subgroup ↥(U : Subgroup G)) := infinite_subtype_of_isOpen V.isOpen'
  -- pick `x ∈ V` with `x ≠ 1`
  obtain ⟨y, hy⟩ := exists_ne (1 : ↥(V : Subgroup ↥(U : Subgroup G)))
  set x : ↥(U : Subgroup G) := (y : ↥(U : Subgroup G)) with hx
  have hxV : x ∈ (V : Subgroup ↥(U : Subgroup G)) := y.property
  have hx1 : x ≠ 1 := fun h => hy (Subtype.ext h)
  -- an open normal subgroup `M` of `↥U` avoiding `x` (profinite basis of `1`)
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := ↥(U : Subgroup G)) (U := ({x}ᶜ : Set ↥(U : Subgroup G)))
    isClosed_singleton.isOpen_compl (by simpa using hx1.symm)
  have hxM : x ∉ M := fun hmem => (hM hmem) rfl
  -- `V ⊓ M < V`: it is `≤ V` but drops the point `x ∈ V`.
  refine ⟨V ⊓ M, lt_of_le_of_ne inf_le_left ?_⟩
  intro heq
  exact hxM (inf_eq_left.mp heq hxV)

/-- The `instance` form of `noMinimalOpenNormal_subtype`: profinite non-degeneracy
is inherited by every open subgroup, discharged automatically from
`[NoMinimalOpenNormal G]` at use sites (e.g. the `G := ↥W` engine instantiation in
`ResTorsionUNColumnLift.lean`). -/
instance instNoMinimalOpenNormalOpenSubgroup [NoMinimalOpenNormal G] (U : OpenSubgroup G) :
    NoMinimalOpenNormal ↥(U : Subgroup G) :=
  noMinimalOpenNormal_subtype U

end ClassFieldTheory
