/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginSeparation


/-!
# Part 9: profinite structure on the finite-layer Tate groups `Ĥⁿ(G/U, Cᵁ)`

This module upgrades the compact Hausdorff topological-additive-group structure on
the finite-layer Tate cohomology group

  `Ĥⁿ(G/U, Cᵁ) = (tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)`

(built in `CFT/ClassFormations/WholeLayerCompact.lean` as `wholeLayerTopology`,
for a *level-compact* coefficient module `C` and an open normal subgroup `U`) to a
**profinite** structure: the layer is compact Hausdorff *and* totally disconnected.

This is the topological base case underlying `cf:universal-norms-lc`
(blueprint.tex 7268–7302), here established uniformly for every degree `n : ℤ`
(so in particular for the negative-degree range `n ≤ 0` that the blueprint uses).

## Strategy (blueprint `foundations:annihilation`)

The finite-group Tate cohomology `Ĥⁿ(G/U, Cᵁ)` is annihilated by the index
`#(G/U) = [G:U]` (`TateCohomology.card_smul_tateCohomology`), so it is a compact
abelian group of **bounded exponent**. A compact Hausdorff abelian group of
bounded exponent is totally disconnected: its identity component is a connected
compact abelian group, hence divisible, and a divisible group of bounded exponent
is trivial — so the identity component is `{0}` and the space is totally
disconnected.

## Main results

* `card_smul_layerTate` — `#(G/U)` annihilates the Tate layer `Ĥⁿ(G/U, Cᵁ)`.
* `totallyDisconnectedSpace_of_boundedExponent` — a compact Hausdorff abelian
  topological group of bounded exponent is totally disconnected (abstract).
* `totallyDisconnectedSpace_layerTate` — the Tate layer `Ĥⁿ(G/U, Cᵁ)` is totally
  disconnected for `wholeLayerTopology`; together with the compactness/Hausdorff/
  topological-group facts from `WholeLayerCompact` this is the profinite package.

## Reuse

Deliverable 1 of the task (the compact Hausdorff topological-additive-group
structure on the layer) is already provided by `WholeLayerCompact.lean`
(`wholeLayerTopology` + `wholeLayerTopology_compactSpace` / `_t2Space` /
`_isTopologicalAddGroup`), so this module reuses those directly rather than
rebuilding the term/cycles/quotient topology tower. What is new here is the
bounded-exponent annihilation and the totally-disconnected conclusion.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

section Abstract

-- `Circle` is a Mathlib `def` over `Submonoid.unitSphere ℂ`: the preimage under the coercion
-- is only type-correct at default transparency (`Circle.coe_pow` does not match otherwise).
set_option backward.isDefEq.respectTransparency.types false in
/-- The `n`-th roots of unity in `Circle` (`n > 0`) form a finite set: they embed in the
roots of `X ^ n - 1` in `ℂ`. -/
private theorem finite_setOf_circle_pow_eq_one {n : ℕ} (hn : 0 < n) :
    {z : Circle | z ^ n = 1}.Finite := by
  have hCfin : {w : ℂ | w ^ n = 1}.Finite := by
    apply Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact hw
  have hsub : {z : Circle | z ^ n = 1} ⊆ ((↑) : Circle → ℂ) ⁻¹' {w : ℂ | w ^ n = 1} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    rw [← Circle.coe_pow, hz, Circle.coe_one]
  exact (Set.Finite.preimage (Circle.coe_injective.injOn) hCfin).subset hsub

/-- **A connected compact Hausdorff abelian topological group is divisible.**
For every `n > 0` and every `x`, the equation `n • y = x` is solvable. This is
the analytic core of the profiniteness argument (a connected compact abelian
group is divisible — via Pontryagin duality / the structure theory of compact
connected abelian groups). Its proof is deferred. -/
-- blueprint.tex cf:universal-norms-lc / foundations:annihilation
--   (compact connected abelian ⇒ divisible; base case for `n ≤ 0`)
theorem divisible_of_connected_compact_t2 {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H] [T2Space H]
    [ConnectedSpace H] (n : ℕ) (hn : 0 < n) (x : H) : ∃ y : H, n • y = x := by
  -- Suppose not: then `x` lies outside the range `K` of the multiplication-by-`n`
  -- endomorphism, a compact hence closed subgroup of the T2 group `H`.
  by_contra hcon
  simp only [not_exists] at hcon
  -- Multiplication-by-`n` as a continuous additive endomorphism.
  let φ : H →+ H := AddMonoidHom.mk' (fun y => n • y) (fun a b => smul_add n a b)
  have hφc : Continuous φ := continuous_nsmul n
  set K : AddSubgroup H := φ.range with hKdef
  have hKclosed : IsClosed (K : Set H) := by
    have hcompact : IsCompact (K : Set H) := by
      have hrange : (K : Set H) = Set.range φ := rfl
      rw [hrange]; exact isCompact_range hφc
    exact hcompact.isClosed
  have hxK : x ∉ K := by
    rintro ⟨y, hy⟩
    exact hcon y hy
  -- Character separating `x` from `K` (Pontryagin faithfulness).
  obtain ⟨χ, hχK, hχx⟩ := exists_character_separating_closed_subgroup K hKclosed hxK
  set f : H → Circle := fun y => χ (Multiplicative.ofAdd y) with hf
  have hfc : Continuous f := (map_continuous χ).comp continuous_ofAdd
  -- Every value of `f` is an `n`-th root of unity, since `n • y ∈ K`.
  have hroot : ∀ y, f y ^ n = 1 := by
    intro y
    have hmem : n • y ∈ K := ⟨y, rfl⟩
    have hy := hχK (n • y) hmem
    rwa [ofAdd_nsmul, map_pow] at hy
  -- The `n`-th roots of unity in `Circle` form a finite, hence discrete, set.
  have hTdisc : IsDiscrete {z : Circle | z ^ n = 1} :=
    (finite_setOf_circle_pow_eq_one hn).isDiscrete
  -- On the connected space `H`, the continuous map `f` into the discrete root set
  -- is constant, so `f x = f 0 = 1`, contradicting `f x ≠ 1`.
  have hconst : f x = f 0 :=
    isPreconnected_univ.constant_of_mapsTo hTdisc hfc.continuousOn
      (fun y _ => hroot y) (Set.mem_univ x) (Set.mem_univ 0)
  have hf0 : f 0 = 1 := by
    change χ (Multiplicative.ofAdd (0 : H)) = 1
    rw [ofAdd_zero, map_one]
  rw [hf0] at hconst
  exact hχx hconst

/-- **A compact Hausdorff abelian topological group of bounded exponent is
totally disconnected.** If `m > 0` annihilates every element, then the identity
component `connectedComponent 0` is a connected compact abelian group (hence
divisible by `divisible_of_connected_compact_t2`) of bounded exponent, so it is
trivial; therefore the whole space is totally disconnected. -/
-- blueprint.tex foundations:annihilation (bounded exponent ⇒ totally disconnected)
theorem totallyDisconnectedSpace_of_boundedExponent {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H] [T2Space H]
    {m : ℕ} (hm : 0 < m) (hann : ∀ x : H, m • x = 0) : TotallyDisconnectedSpace H := by
  -- Reduce to showing the identity component is `{0}`.
  rw [totallyDisconnectedSpace_iff_connectedComponent_zero]
  -- The identity component as a subgroup, with induced instances.
  set K : AddSubgroup H := AddSubgroup.connectedComponentOfZero H with hK
  have hKcarrier : (K : Set H) = connectedComponent 0 := rfl
  -- Connectedness of the subspace `↥K`.
  have hconn : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (by
      rw [hKcarrier]; exact isConnected_connectedComponent)
  -- `↥K` is compact: `connectedComponent 0` is closed in the compact space `H`.
  have hcompact : CompactSpace K :=
    isCompact_iff_compactSpace.mp (IsClosed.isCompact (by
      rw [hKcarrier]; exact isClosed_connectedComponent))
  -- Now show every `x ∈ connectedComponent 0` is `0`.
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hxK : x ∈ K := by rw [hK]; exact hx
    -- Divisibility of `↥K`: solve `m • y = ⟨x, _⟩`.
    obtain ⟨y, hy⟩ := divisible_of_connected_compact_t2 (H := K) m hm ⟨x, hxK⟩
    -- Bounded exponent kills `m • y`.
    have h0 : ((m • y : K) : H) = 0 := by
      push_cast
      exact hann _
    have hxval : ((⟨x, hxK⟩ : K) : H) = 0 := by rw [← hy]; exact h0
    simpa using hxval
  · rintro rfl
    exact mem_connectedComponent

end Abstract

section Layer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {A : Rep k G} (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)

/-- **The index annihilates the Tate layer** `Ĥⁿ(G/U, Cᵁ)`
(`foundations:annihilation`): for the finite quotient `G/U` the order
`#(G/U) = [G:U]` kills the finite-group Tate cohomology group in every degree
`n : ℤ`. Directly `TateCohomology.card_smul_tateCohomology` for the finite group
`G ⧸ U` with coefficients `Cᵁ = Rep.quotientToInvariants A U.toSubgroup`. -/
-- blueprint.tex foundations:annihilation (Prop 1.15): `#(G/U)` kills `Ĥⁿ(G/U, Cᵁ)`
theorem card_smul_layerTate (n : ℤ)
    (x : (tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :
    Fintype.card (G ⧸ U.toSubgroup) • x = 0 :=
  TateCohomology.card_smul_tateCohomology (Rep.quotientToInvariants A U.toSubgroup) n x

/-- **The Tate layer `Ĥⁿ(G/U, Cᵁ)` is totally disconnected** for the compact
Hausdorff topological-group topology `wholeLayerTopology` (every degree `n : ℤ`,
in particular `n ≤ 0`). It is annihilated by the positive integer `#(G/U)`
(`card_smul_layerTate`), so bounded exponent + compact Hausdorff abelian gives
total disconnectedness (`totallyDisconnectedSpace_of_boundedExponent`).

Together with `wholeLayerTopology_compactSpace`, `wholeLayerTopology_t2Space`, and
`wholeLayerTopology_isTopologicalAddGroup` (from `WholeLayerCompact.lean`), this is
the **profinite** package for the finite-layer Tate group. -/
-- blueprint.tex cf:universal-norms-lc (profinite structure on the Tate layers)
theorem totallyDisconnectedSpace_layerTate (n : ℤ) :
    @TotallyDisconnectedSpace _ (wholeLayerTopology hlc U n) := by
  let :
      TopologicalSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlc U n
  have : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlc U n
  have : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_t2Space hlc U n
  have : IsTopologicalAddGroup
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlc U n
  refine totallyDisconnectedSpace_of_boundedExponent
    (m := Fintype.card (G ⧸ U.toSubgroup)) Fintype.card_pos ?_
  intro x
  exact card_smul_layerTate U n x

end Layer

end ClassFieldTheory
