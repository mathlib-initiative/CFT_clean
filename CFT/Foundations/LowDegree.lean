/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CochainComplex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Foundations: low-degree group cohomology `H⁰`, `H¹`, `H²`

This module records the blueprint's explicit descriptions of the low-degree
cohomology groups `Hⁿ(G, A)` (`n = 0, 1, 2`) as a thin, well-namespaced
(`CFT.Foundations`) API over the Mathlib declarations that already establish
them. It builds directly on Mathlib's `groupCohomology` (the `foundations:Hn`
base).

* `CFT.Foundations.H0Iso` — `H⁰(G, A) ≅ Aᴳ`, the `G`-invariants.
  -- blueprint.tex foundations:H0 (Prop. 1.6)

* `CFT.Foundations.H1Iso` — `H¹(G, A)` as `1`-cocycles (crossed homomorphisms)
  modulo `1`-coboundaries (principal crossed homomorphisms `σ ↦ σ • a - a`);
  and `CFT.Foundations.H1IsoOfIsTrivial` — `H¹(G, A) ≅ Hom(G, A)` when `G`
  acts trivially on `A`.
  -- blueprint.tex foundations:H1 (Prop. 1.7)

* `CFT.Foundations.H2Iso` — `H²(G, A)` as `2`-cocycles modulo `2`-coboundaries.
  -- blueprint.tex foundations:H2 (Prop. 1.8)

## Reuse

Per `skeleton.md`, all three nodes are `reuse` over
`Mathlib/RepresentationTheory/Homological/GroupCohomology/LowDegree.lean`:
`groupCohomology.H0Iso`, `groupCohomology.H1Iso`,
`groupCohomology.H1IsoOfIsTrivial`, and `groupCohomology.H2Iso`. These are the
bundled cocycle/coboundary descriptions; we re-export them under stable
`CFT.Foundations` names rather than re-deriving them.

## Scope: the extension classification of `H²`

The blueprint's `foundations:H2` *proposition* is exactly the cocycle/coboundary
description recorded here, and it "holds for every profinite `G` and discrete
`A`". The accompanying **remark** states that `H²(G, A)` additionally classifies
the topological group extensions `1 → A → Ĝ → G → 1` — but *only* in the three
cases where a continuous normalized section exists (`G` finite, or `A` finite, or
the section supplied as data); for a bare profinite `G` and discrete `A` no
continuous section need exist, and the cocycle description does **not** by itself
classify extensions. That classification is a separate construction with no
Mathlib `reuse:` target, and is deferred to a follow-up task
(`foundations-2-1`), which must carry the continuous-section hypothesis exactly
and must not weaken it.
-/

open CategoryTheory

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Degree 0.** `H⁰(G, A) ≅ Aᴳ`, the submodule of `G`-invariants: on the
inhomogeneous cochain complex `Z⁰ = ker ∂¹ = {a | σ • a = a ∀ σ} = Aᴳ` and
`B⁰ = 0`. Thin wrapper over `groupCohomology.H0Iso`. -/
-- blueprint.tex foundations:H0 (Prop. 1.6)
noncomputable abbrev H0Iso (A : Rep k G) :
    groupCohomology A 0 ≅ ModuleCat.of k A.ρ.invariants :=
  groupCohomology.H0Iso A

/-- **Degree 1.** `H¹(G, A)` is the group of (continuous) crossed homomorphisms
`x : G → A` with `x(σ τ) = x(σ) + σ • x(τ)`, modulo the principal ones
`σ ↦ σ • a - a`. This is the isomorphism onto `cocycles₁ A ⧸ coboundaries₁ A`.
Thin wrapper over `groupCohomology.H1Iso`. -/
-- blueprint.tex foundations:H1 (Prop. 1.7)
noncomputable abbrev H1Iso (A : Rep k G) :
    groupCohomology A 1 ≅ (groupCohomology.shortComplexH1 A).moduleCatLeftHomologyData.H :=
  groupCohomology.H1Iso A

/-- **Degree 1, trivial action.** If `G` acts trivially on `A` then the cocycle
condition reads `x(σ τ) = x(σ) + x(τ)` and `B¹ = 0`, so
`H¹(G, A) = Hom_cts(G, A)`. Thin wrapper over `groupCohomology.H1IsoOfIsTrivial`
(the additive-hom description `Additive G →+ A`). -/
-- blueprint.tex foundations:H1 (Prop. 1.7)
noncomputable abbrev H1IsoOfIsTrivial (A : Rep k G) [A.IsTrivial] :
    groupCohomology A 1 ≅ ModuleCat.of k (Additive G →+ A) :=
  groupCohomology.H1IsoOfIsTrivial A

/-- **Degree 2.** `H²(G, A)` is the group of `2`-cocycles
`x(σ τ, ρ) + x(σ, τ) = x(σ, τ ρ) + σ • x(τ, ρ)` modulo the `2`-coboundaries
`x(σ, τ) = y(σ) - y(σ τ) + σ • y(τ)`. This description holds for every profinite
`G` and discrete `A`. Thin wrapper over `groupCohomology.H2Iso`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8)
noncomputable abbrev H2Iso (A : Rep k G) :
    groupCohomology A 2 ≅ (groupCohomology.shortComplexH2 A).moduleCatLeftHomologyData.H :=
  groupCohomology.H2Iso A

end CFT.Foundations
