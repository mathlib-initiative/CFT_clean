/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.ResSylow

public import CFT.RepresentationTheory.Homological.ContCohomology.ResSylowClosed

public import CFT.RepresentationTheory.Homological.ContCohomology.Torsion

public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow


/-!
# Sylow-vanishing criterion — profinite regime (`foundations:sylow-vanish`)

This module states the **profinite** regime of the Sylow-vanishing corollary
`foundations:sylow-vanish` (blueprint.tex, Corollary):

> For a profinite group `G`, a discrete `G`-module `A`, and `n ≥ 1`: if
> `Hⁿ(Gₚ, A) = 0` for every prime `p` and every `p`-Sylow subgroup `Gₚ ⊆ G`,
> then `Hⁿ(G, A) = 0`.

The **finite-`G` regime** (all `n ∈ ℤ`, Tate cohomology) is already available as
`TateCohomology.isZero_tateCohomology_of_sylow_vanish` in `CFT/Foundations/Sylow.lean`; this
module covers only the remaining profinite `n ≥ 1` case, homed in the
`ProfiniteCohomology` part (chapter responsibility) over the project's continuous
cohomology model `continuousCohomology n (discreteModel A)`.

## Proof outline (blueprint)

Let `ξ ∈ Hⁿ(G, A)`.

* By profinite annihilation/torsion (`foundations:annihilation`, profinite =
  `ContinuousCohomology.exists_index_smul_eq_zero`) there is an open normal
  `U ⊴ G` with `[G : U] • ξ = 0`; write `N := [G : U] ≠ 0`.
* For every prime `q ∣ N`, the `q`-primary component `Hⁿ(G, A)(q)` injects into
  `Hⁿ(G_q, A)` under the continuous restriction `continuousRes` for a closed
  `q`-Sylow `G_q` (`foundations:res-sylow`, profinite non-open case =
  `foundations-13-3-4`), which vanishes by hypothesis; hence `Hⁿ(G, A)(q)` is
  trivial.
* A torsion element all of whose primary components (over the primes dividing its
  annihilator) are trivial is `0`
  (`TateCohomology.eq_zero_of_smul_eq_zero_of_primaryComponent_trivial`,
  `CFT/Foundations/SylowTransfer.lean`).  Applied to `ξ` with `N • ξ = 0` this
  gives `ξ = 0`, so `Hⁿ(G, A) = 0`.

The two inputs marked above are the dependencies of this node
(`foundations-13-3-4` for the profinite `res-sylow` injectivity on the `q`-part,
`foundations-12-3` / `profinite-cohom-1-4-1` for profinite annihilation); the
pure torsion-theory step is already general and `sorry`-free.  The proof was
completed in the covering child task `foundations-13-4-1-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] in
-- blueprint.tex foundations:sylow-vanish (Cor)
/-- **Sylow-vanishing criterion, profinite regime.**  For a profinite group `G`,
a discrete `G`-module `A`, and `n ≥ 1`: if the continuous cohomology
`Hⁿ(Gₚ, A)` vanishes for every prime `p` and every `p`-Sylow subgroup `Gₚ ⊆ G`
(`TateCohomology.IsProSylow p Gₚ`, the `Gₚ`-module being the restriction
`Rep.res Gₚ.toSubgroup.subtype A`), then `Hⁿ(G, A) = 0`.

This is the profinite `n ≥ 1` complement of the finite-`G` Tate statement
`TateCohomology.isZero_tateCohomology_of_sylow_vanish`. -/
theorem isZero_continuousCohomology_of_sylow_vanish (A : Rep.{u} k G)
    (hA : IsDiscrete A) {n : ℕ} (hn : 1 ≤ n)
    (hSylow : ∀ (p : ℕ), p.Prime → ∀ (Gp : ClosedSubgroup G), TateCohomology.IsProSylow p Gp →
      IsZero (continuousCohomology n
        (discreteModel (Rep.res Gp.toSubgroup.subtype A)))) :
    IsZero (continuousCohomology n (discreteModel A)) := by
  classical
  -- Reduce `IsZero X` to: every element of the apex is `0` (as in the finite case
  -- `TateCohomology.isZero_tateCohomology_of_sylow_vanish`).
  set X := continuousCohomology n (discreteModel A) with hX
  rw [IsZero.iff_id_eq_zero]
  -- It suffices to show every class `ξ ∈ Hⁿ(G, A)` is `0`.
  suffices hz : ∀ ξ : X, ξ = 0 by
    apply (ConcreteCategory.hom_ext_iff (f := 𝟙 X) (g := 0)).2
    intro ξ
    simp [hz ξ]
  intro ξ
  -- (1) Profinite torsion: some open normal `U` with `N • ξ = 0`, `N := [G : U]`.
  obtain ⟨U, hU⟩ := exists_index_smul_eq_zero A hA hn ξ
  set N := (U : Subgroup G).index with hNdef
  have hNne : N ≠ 0 := by
    have : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
    exact Subgroup.index_ne_zero_iff_finite.2 inferInstance
  -- (3) Pure torsion step: reduce to per-prime primary-component triviality.
  refine TateCohomology.eq_zero_of_smul_eq_zero_of_primaryComponent_trivial (M := X) N hNne ?_ hU
  intro q hq _hqN y hy
  have : Fact q.Prime := ⟨hq⟩
  -- (2) For each prime `q ∣ N`, the `q`-primary component is trivial: pick a closed
  -- `q`-Sylow `G_q`, restrict, and use injectivity on the `q`-part together with
  -- the vanishing hypothesis `Hⁿ(G_q, A) = 0`.
  obtain ⟨Gq, hGq⟩ := TateCohomology.exists_isProSylow (G := G) (p := q)
  have hres0 : (continuousRes A Gq.toSubgroup n) y = 0 := by
    have hz := hSylow q hq Gq hGq
    rw [IsZero.iff_id_eq_zero] at hz
    have h2 := (ConcreteCategory.hom_ext_iff (f := 𝟙 _) (g := 0)).1 hz
      ((continuousRes A Gq.toSubgroup n) y)
    simpa using h2
  exact continuousRes_injOn_primaryComponent_of_isProSylow A q hA Gq hGq n hn y hy hres0

end ContinuousCohomology
