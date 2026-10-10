/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Inverse-limit presentation of a profinite abelian group

For a profinite abelian group `X` the blueprint (`\label{cf:tate-les-lc}`(iii),
blueprint.tex ~7560–7575) presents `X` *canonically and functorially* as the
inverse limit of its finite abelian quotients `X ⧸ U`, `U` ranging over the open
subgroups:

> A profinite abelian group `X` decomposes canonically and functorially …
> `X_ℓ = varprojlim_U X_{U,ℓ}`.

This module supplies that presentation as a topological additive-group
isomorphism `X ≃ₜ+ varprojlim (X ⧸ U)`.

## Reuse

Mathlib already proves the *multiplicative* statement in full
(`Mathlib/Topology/Algebra/Category/ProfiniteGrp/Limits.lean`):

* `ProfiniteGrp.diagram P : OpenNormalSubgroup P ⥤ ProfiniteGrp` — the diagram
  of finite quotients `P ⧸ U` with the canonical transition maps
  `QuotientGroup.map` for `V ≤ U`;
* `ProfiniteGrp.toLimit P : P ⟶ limit (diagram P)` — the canonical continuous
  homomorphism into the inverse limit;
* `ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P :
  P ≃ₜ* limit (diagram P)` — the proof that it is a topological isomorphism.

Since `X` is *additive* abelian and profinite, `Multiplicative X` is a profinite
(multiplicative) group, so we package `X` as `ProfiniteGrp.of (Multiplicative X)`,
transport the Mathlib multiplicative equivalence back through the
`Additive`/`Multiplicative` type-tag adjunction, and obtain the additive
presentation. This is a thin, faithful wrapper: the indexing (open normal
subgroups, which for an abelian group are *all* the open subgroups), the finite
quotients, the transition maps, and the canonical map are exactly Mathlib's.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

universe u

variable (X : Type u) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- `X`, an abelian profinite group, packaged as a profinite *multiplicative*
group via the `Multiplicative` type-tag.  All the topological hypotheses transfer
to `Multiplicative X`, and every subgroup of an abelian group is normal, so the
indexing category `OpenNormalSubgroup (Multiplicative X)` is the full poset of
open subgroups of `X`. -/
-- blueprint.tex cf:tate-les-lc(iii) (the varprojlim_U X_U presentation)
noncomputable def asProfiniteGrp : ProfiniteGrp.{u} := ProfiniteGrp.of (Multiplicative X)

-- Transparent wrapper (`ProfiniteGrp.of (Multiplicative X)`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] asProfiniteGrp

/-- The canonical inverse system `U ↦ X ⧸ U` of finite abelian quotients of `X`,
indexed by the open (normal) subgroups `U`, with the canonical transition maps
`X ⧸ U → X ⧸ V` for `V ≤ U`.  This is Mathlib's `ProfiniteGrp.diagram` on
`Multiplicative X`. -/
-- blueprint.tex cf:tate-les-lc(iii)
noncomputable def quotientDiagram : OpenNormalSubgroup (asProfiniteGrp X) ⥤ ProfiniteGrp.{u} :=
  ProfiniteGrp.diagram (asProfiniteGrp X)

-- Transparent wrapper (Mathlib's `ProfiniteGrp.diagram`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] quotientDiagram

/-- The inverse limit `varprojlim_U (X ⧸ U)` of the finite abelian quotients,
as a type. -/
-- blueprint.tex cf:tate-les-lc(iii)
noncomputable def quotientLimit : Type u :=
  (ProfiniteGrp.limit (quotientDiagram X) : ProfiniteGrp.{u})

-- Transparent wrapper (the carrier of Mathlib's `ProfiniteGrp.limit`; instance search
-- runs at `instances` transparency and does not see through the tag):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] quotientLimit

noncomputable instance : Group (quotientLimit X) :=
  inferInstanceAs (Group (ProfiniteGrp.limit (quotientDiagram X) : ProfiniteGrp.{u}))

noncomputable instance : TopologicalSpace (quotientLimit X) :=
  inferInstanceAs (TopologicalSpace (ProfiniteGrp.limit (quotientDiagram X) : ProfiniteGrp.{u}))

/-- The canonical continuous multiplicative isomorphism
`Multiplicative X ≃ₜ* varprojlim_U (X ⧸ U)` supplied by Mathlib. -/
noncomputable def mulEquivQuotientLimit :
    Multiplicative X ≃ₜ* quotientLimit X :=
  ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor (asProfiniteGrp X)

-- Transparent wrapper (Mathlib's `continuousMulEquivLimittoFiniteQuotientFunctor`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] mulEquivQuotientLimit

/-- **Inverse-limit presentation of a profinite abelian group** (blueprint
`\label{cf:tate-les-lc}`(iii), blueprint.tex ~7560–7575).  The canonical
continuous map `X → varprojlim_U (X ⧸ U)` is a topological additive-group
isomorphism: `X` is the inverse limit of its finite abelian layers.

Obtained by transporting Mathlib's multiplicative equivalence
`mulEquivQuotientLimit` through the `Additive`/`Multiplicative` type-tag
adjunction. -/
-- blueprint.tex cf:tate-les-lc(iii)
noncomputable def presentation :
    X ≃ₜ+ Additive (quotientLimit X) where
  __ := MulEquiv.toAdditiveRight (mulEquivQuotientLimit X).toMulEquiv
  continuous_toFun := (mulEquivQuotientLimit X).continuous_toFun
  continuous_invFun := (mulEquivQuotientLimit X).continuous_invFun

-- Transparent wrapper (a relabel of `MulEquiv.toAdditiveRight` of `mulEquivQuotientLimit`,
-- with its continuity fields): tagged so proofs need no defeq marker to see through it
-- (port standard rule 2).
attribute [implicit_reducible] presentation

end ClassFieldTheory
