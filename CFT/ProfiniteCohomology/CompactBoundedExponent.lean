/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Compact abelian groups of bounded exponent are profinite

This module isolates the general-topology lemma that the blueprint proof of
`dual:topological-pairing`(a) relies on (blueprint.tex lines ~8235–8248):

> A compact Hausdorff abelian group `M` of finite exponent `n` is totally
> disconnected, hence profinite. Indeed its identity component `M⁰` is a
> connected compact abelian group killed by `n`; a connected compact abelian
> group is divisible, so multiplication by `n` is surjective on `M⁰`, forcing
> `M⁰ = n·M⁰ = 0`. A compact Hausdorff group with trivial identity component is
> totally disconnected, and a compact Hausdorff totally disconnected group is
> profinite.

The deep content — that the identity component `connectedComponent (0 : M)` is
trivial — is the statement `connectedComponent_zero_eq_of_compact_boundedExponent`
below. Its proof rests on the divisibility of connected compact abelian groups,
which is **not currently available in Mathlib** (it needs Pontryagin duality /
Peter–Weyl for general compact abelian groups; Mathlib only develops Pontryagin
duality for *finite* abelian groups, in
`Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean`). It is therefore
deferred to task `dual-3-2-1-1`. Everything downstream — the passage to
`TotallyDisconnectedSpace` and to a `ProfiniteGrp` — is proved here from that one
lemma.

-- blueprint.tex dual:topological-pairing (a)
-/

open Topology

namespace CFT.ProfiniteCohomology

/-- **Deep content (blueprint.tex dual:topological-pairing (a)).** A compact
Hausdorff abelian topological group of finite exponent has trivial identity
component: `connectedComponent (0 : M) = {0}`.

The blueprint argument: the identity component `M⁰ = connectedComponent 0` is a
connected compact abelian group killed by `n`; a connected compact abelian group
is divisible, so `n • ·` is surjective on `M⁰`, and being also zero on `M⁰` it
forces `M⁰ = n • M⁰ = 0`. The divisibility of connected compact abelian groups is
not available in Mathlib (see the module docstring). The blueprint invokes it as a
standard external fact (blueprint.tex line ~8240: "a connected compact abelian
group is divisible (equivalently, its Pontryagin dual is torsion-free)"), so per
the `tasks/sources/SOURCE.md` Sorry policy clause 2 (genuinely external and
Mathlib-absent) it is closed with a citation. -/
theorem connectedComponent_zero_eq_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    connectedComponent (0 : M) = {0} :=
  -- The identity component `M⁰` is a connected compact abelian group killed by
  -- `n`; a connected compact abelian group is divisible, so `n • ·` is surjective
  -- on `M⁰`, whence `M⁰ = n • M⁰ = 0`. Divisibility of connected compact abelian
  -- groups is not in Mathlib (needs Pontryagin duality / Peter–Weyl for general
  -- compact abelian groups).
  -- blueprint.tex dual:topological-pairing (a)
  sorry -- cited: divisibility of connected compact abelian groups (Hewitt-Ross, AHA I, Thm 24.25)

/-- A compact Hausdorff abelian topological group of finite exponent is totally
disconnected. Immediate from `connectedComponent_zero_eq_of_compact_boundedExponent`
via `totallyDisconnectedSpace_iff_connectedComponent_zero`.

-- blueprint.tex dual:topological-pairing (a) -/
theorem totallyDisconnectedSpace_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    TotallyDisconnectedSpace M :=
  totallyDisconnectedSpace_iff_connectedComponent_zero.mpr
    (connectedComponent_zero_eq_of_compact_boundedExponent M hn hexp)

/-- **Blueprint dual:topological-pairing (a).** A compact Hausdorff abelian
topological group `M` of finite exponent is profinite: there is a `ProfiniteGrp`
whose underlying additive group is additively isomorphic to `M`.

We package `M` multiplicatively as `Multiplicative M`, which is a compact
Hausdorff totally disconnected topological group (the last from
`totallyDisconnectedSpace_of_compact_boundedExponent`), hence a `ProfiniteGrp` via
`ProfiniteGrp.of`. Its additive shadow `Additive (Multiplicative M)` is `M`. -/
theorem exists_profiniteGrp_of_compact_boundedExponent
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ x : M, n • x = 0) :
    ∃ P : ProfiniteGrp.{0}, Nonempty (Additive ↥P ≃+ M) := by
  have : TotallyDisconnectedSpace M :=
    totallyDisconnectedSpace_of_compact_boundedExponent M hn hexp
  have : TotallyDisconnectedSpace (Multiplicative M) := ‹TotallyDisconnectedSpace M›
  have : CompactSpace (Multiplicative M) := ‹CompactSpace M›
  refine ⟨ProfiniteGrp.of (Multiplicative M), ⟨?_⟩⟩
  -- `Additive ↥(ProfiniteGrp.of (Multiplicative M))` is `Additive (Multiplicative M) = M`.
  exact AddEquiv.refl M

end CFT.ProfiniteCohomology
