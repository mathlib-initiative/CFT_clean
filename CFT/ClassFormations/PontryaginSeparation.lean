/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Character separation for compact Hausdorff abelian groups (Pontryagin faithfulness)

This module provides the **character-separation** fact for compact Hausdorff
abelian topological groups: continuous characters into the circle separate a
point from a closed subgroup that does not contain it.  This is the faithfulness
half of Pontryagin duality, equivalently a consequence of the Peter–Weyl theorem
for compact abelian groups.

It is the deep analytic input to the profiniteness argument for the finite-layer
Tate groups (`CFT/ClassFormations/LayerTateCompact.lean`): a compact connected
abelian group is divisible, because its character group is torsion-free, and
faithfulness is what makes "no nontrivial characters obstruct `n`-divisibility"
force `n`-divisibility.

## Status: MAJOR GAP

The Peter–Weyl theorem / Pontryagin-duality faithfulness for compact abelian
groups is **absent from Mathlib** (`Mathlib.Topology.Algebra.PontryaginDual`
provides `PontryaginDual A = A →ₜ* Circle` and basic functoriality only — no
point-separation result and no compact-connected ⇒ divisible lemma anywhere).
The Phase 1 blueprint does not develop this theory either.  Reconstructing it
here would mean formalizing a whole missing theory, so under `SOURCE.md`
clause 5 (MAJOR-GAP exception) the statement is recorded faithfully and closed
with a flagged `sorry`, to be fixed upstream in Mathlib / the blueprint.
-/

open scoped BigOperators

namespace CFT.ClassFormations

universe u

/-- **Character separation for compact Hausdorff abelian groups (Pontryagin
faithfulness / Peter–Weyl).**

For `H` a compact Hausdorff abelian topological group, a closed subgroup
`K : AddSubgroup H`, and a point `x ∉ K`, there is a continuous character
`χ : ContinuousMonoidHom (Multiplicative H) Circle` that is trivial on `K` and
nontrivial at `x`.  Equivalently, continuous characters into `Circle` separate
the points of the compact Hausdorff abelian quotient `H ⧸ K`.

This is the faithfulness half of Pontryagin duality.  See the module docstring:
it is absent from Mathlib and the blueprint, hence closed under `SOURCE.md`
clause 5. -/
-- blueprint.tex cf:universal-norms-lc / foundations:annihilation
--   (Pontryagin faithfulness / Peter–Weyl for compact abelian groups)
theorem exists_character_separating_closed_subgroup
    {H : Type u} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [CompactSpace H] [T2Space H] (K : AddSubgroup H) (hK : IsClosed (K : Set H))
    {x : H} (hx : x ∉ K) :
    ∃ χ : ContinuousMonoidHom (Multiplicative H) Circle,
      (∀ k ∈ K, χ (Multiplicative.ofAdd k) = 1) ∧
      χ (Multiplicative.ofAdd x) ≠ 1 :=
  -- Absent from both Mathlib and the Phase 1 blueprint; closed under `SOURCE.md` clause 5.
  sorry -- MAJOR GAP: Pontryagin faithfulness / Peter-Weyl for compact abelian groups

end CFT.ClassFormations
