/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Part 10: the `p`-primary component `X(p)` of the Tate groups

This module introduces the `p`-primary component `X(p)` used in part (ii) of the
abstract duality theorem, blueprint `\label{dual:abstract}` /
`\label{dual:ii-content}` (blueprint.tex lines ~8336–8365).

The theorem statement records the meaning of `X(p)`:

> Here, for an abelian **profinite** group `X` and a prime `p`, `X(p)` denotes
> the (unique) `p`-Sylow subgroup of `X`, and for a **discrete torsion** group
> its `p`-primary component.

The `(ii)` refinement `θᵢ(p) : Ĥⁱ(G,Hom(A,C))(p) ≅ Ĥ²⁻ⁱ(G,A)(p)^∨` pairs the two
kinds of `X(p)`:

* the **profinite** source `Ĥⁱ(G,Hom(A,C))` (`i ≤ 0`, profinite by
  `dual-1`'s `tateProfinite_homRep_profinite`) contributes its `p`-Sylow closed
  subgroup;
* the **discrete torsion** target `Ĥ²⁻ⁱ(G,A)` contributes its `p`-primary
  component.

## Two genuinely different notions

For a *finite* abelian group the `p`-Sylow subgroup and the `p`-primary component
(elements of `p`-power order) coincide, and Mathlib's
`AddCommGroup.primaryComponent` captures both. But for a general *profinite*
abelian group these differ: `AddCommGroup.primaryComponent` only sees elements of
*finite* `p`-power order, whereas the `p`-Sylow of e.g. `ℤ_p` is all of `ℤ_p`
(which is torsion-free). So the profinite side needs a separate construction.

## The profinite `p`-Sylow, canonically

For a profinite abelian group `X = varprojlim Xᵢ` (the `Xᵢ` finite) the blueprint
identifies `X(p)` with `varprojlim Xᵢ(p)`; it is the *unique* `p`-Sylow subgroup
(uniqueness because `X` is abelian, so the conjugacy of `foundations:profinite-sylow`
degenerates). We give a **canonical, choice-free** description valid intrinsically
on any abelian group:
`X(p) = ⋂_{m ≥ 1, p ∤ m} m • X`, the intersection over positive integers coprime
to `p` of the image subgroups `m • X` (the ranges of `nsmulAddMonoidHom m`). For a
profinite abelian `X` each `m • X` is closed (image of the compact `X` under the
continuous map `x ↦ m • x`), so `X(p)` is a closed subgroup, and it is exactly the
`p`-Sylow: writing `X = ∏_ℓ X(ℓ)`, any `m` coprime to `p` acts invertibly on the
`ℓ ≠ p` … `p`-part is untouched while the prime-to-`p` parts are driven to `0` by
the intersection (e.g. for `X = ℤ_q`, `q ≠ p`, `⋂_n qⁿ ℤ_q = 0`; for `X = ℤ_p`,
every `m` coprime to `p` is a unit so `m • ℤ_p = ℤ_p`). This is why the definition
does not require the inverse-limit presentation and carries the uniqueness for
free.

## Reuse

* profinite `p`-Sylow `X(p)` : `ClassFieldTheory.abelianProfinitePSylow`
  (`CFT/ClassFormations/ProfinitePSylow.lean`) — the notion lives low in the DAG,
  shared with the `cf:tate-les-lc`(iii) consumer; not redefined here.
* discrete `p`-primary component : `AddCommGroup.primaryComponent` (Mathlib) — not
  redefined.
* multiplication-by-`m` endomorphism : `nsmulAddMonoidHom` (Mathlib).
-/

@[expose] public section

open CategoryTheory MonoidalCategory ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The `p`-Sylow subgroup `X(p)` of an abelian profinite group.**

Reuses `ClassFieldTheory.abelianProfinitePSylow`
(`CFT/ClassFormations/ProfinitePSylow.lean`): the intersection over all positive
integers `m` coprime to `p` of the image subgroups `m • X`. The notion is shared
with the `cf:tate-les-lc`(iii) consumer, so it is defined once, low in the DAG.
Exposed here under the `TateCohomology` namespace for the duality statements. -/
-- blueprint.tex dual:abstract (the `X(p)` = p-Sylow legend for profinite `X`)
abbrev abelianProfinitePSylow (p : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  ClassFieldTheory.abelianProfinitePSylow p X

/-- **`X(p)` for the profinite source `Ĥⁱ(G,Hom(A,C))`** (`i ≤ 0`), the `p`-Sylow
closed subgroup of the abelian profinite group `tateProfinite (homRep A C) i`
(profinite by `dual-1`'s `tateProfinite_homRep_profinite`). This is the profinite
`X(p)` appearing on the *source* side of `θᵢ(p)` in `dual:ii-content`. -/
-- blueprint.tex dual:abstract / dual:ii-content (`Ĥⁱ(G,Hom(A,C))(p)`, i ≤ 0)
@[implicit_reducible] noncomputable def tateHomRepPSylow (A C : Rep ℤ G) (p : ℕ) (i : ℤ) :
    AddSubgroup ↥(tateProfinite (homRep A C) i) :=
  abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i)

/-- **`X(p)` for the discrete torsion target `Ĥ²⁻ⁱ(G,A)`**, the `p`-primary
component (elements of `p`-power order) of the discrete `G`-module Tate group
`tateProfinite A (2 - i)`. Reuses Mathlib's `AddCommGroup.primaryComponent`; this
is the discrete `X(p)` appearing on the *target* side of `θᵢ(p)` in
`dual:ii-content` (dualised by Pontryagin duality). -/
-- blueprint.tex dual:abstract / dual:ii-content (`Ĥ²⁻ⁱ(G,A)(p)`)
noncomputable def tateAPrimaryComponent (A : Rep ℤ G) (p : ℕ) (i : ℤ) :
    AddSubgroup ↥(tateProfinite A (2 - i)) :=
  AddCommGroup.primaryComponent (↥(tateProfinite A (2 - i))) p

end TateCohomology
