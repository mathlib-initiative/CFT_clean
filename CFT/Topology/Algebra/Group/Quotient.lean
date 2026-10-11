/-
Copyright (c) 2026 Richard Hill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Hill, CFT contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# For Mathlib: the quotient map as a continuous monoid homomorphism

`QuotientTopGroup.mk` is staged verbatim from Mathlib PR #41545 (rmhi; open, blocked on #41539;
see `TechDebt.md` Part III §C12).  `QuotientTopGroup.map`, the continuous twin of
`QuotientGroup.map`, is ours, to be proposed alongside it.  Target:
`Mathlib/Topology/Algebra/Group/Quotient.lean`, after `continuous_mk`.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

namespace QuotientGroup

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- The quotient map `G → G ⧸ N` as a continuous monoid homomorphism.

`implicit_reducible`: a transparent wrapper (`mk' N` bundled with the `Prop` field
`continuous_mk`), so consumers see `QuotientGroup.mk` through it at `.implicit`. -/
@[to_additive QuotientTopAddGroup.mk
/-- The quotient map `G → G ⧸ N` as a continuous additive monoid homomorphism. -/,
implicit_reducible]
def _root_.QuotientTopGroup.mk (N : Subgroup G) [N.Normal] : G →ₜ* G ⧸ N where
  toMonoidHom := mk' N
  continuous_toFun := continuous_mk

@[to_additive (attr := simp) QuotientTopAddGroup.coe_mk]
lemma _root_.QuotientTopGroup.coe_mk (N : Subgroup G) [N.Normal] :
    ↑(QuotientTopGroup.mk N) = mk' N := rfl

@[to_additive (attr := simp) QuotientTopAddGroup.mk_apply]
lemma _root_.QuotientTopGroup.mk_apply (N : Subgroup G) [N.Normal] (g : G) :
    QuotientTopGroup.mk N g = (g : G ⧸ N) := rfl

variable {H : Type*} [TopologicalSpace H] [Group H]

/-- The map `G ⧸ N → H ⧸ M` induced by a continuous monoid homomorphism `f : G →ₜ* H` with
`N ≤ M.comap f`, as a continuous monoid homomorphism.

`implicit_reducible`: a transparent wrapper (`QuotientGroup.map N M f h` bundled with its
continuity proof). -/
@[to_additive QuotientTopAddGroup.map
/-- The map `G ⧸ N → H ⧸ M` induced by a continuous additive monoid homomorphism `f : G →ₜ+ H`
with `N ≤ M.comap f`, as a continuous additive monoid homomorphism. -/,
implicit_reducible]
def _root_.QuotientTopGroup.map (N : Subgroup G) [N.Normal] (M : Subgroup H) [M.Normal]
    (f : G →ₜ* H) (h : N ≤ M.comap f) : G ⧸ N →ₜ* H ⧸ M where
  toMonoidHom := QuotientGroup.map N M f h
  continuous_toFun := (isQuotientMap_mk N).continuous_iff.2 (continuous_mk.comp (map_continuous f))

@[to_additive (attr := simp) QuotientTopAddGroup.coe_map]
lemma _root_.QuotientTopGroup.coe_map (N : Subgroup G) [N.Normal] (M : Subgroup H) [M.Normal]
    (f : G →ₜ* H) (h : N ≤ M.comap f) :
    ↑(QuotientTopGroup.map N M f h) = QuotientGroup.map N M f h := rfl

@[to_additive (attr := simp) QuotientTopAddGroup.map_mk]
lemma _root_.QuotientTopGroup.map_mk (N : Subgroup G) [N.Normal] (M : Subgroup H) [M.Normal]
    (f : G →ₜ* H) (h : N ≤ M.comap f) (g : G) :
    QuotientTopGroup.map N M f h (g : G ⧸ N) = (f g : H ⧸ M) := rfl

end QuotientGroup
