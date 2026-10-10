/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Torsion

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation


/-!
# Part 7: profinite annihilation/torsion and prime-to-order vanishing

This module records the **profinite** clauses of the two Foundations
annihilation/vanishing nodes, homed in the ProfiniteCohomology part because they
are proved by passing to the finite-layer colimit description
`Hⁿ(G, A) = colim_U Hⁿ(G ⧸ U, A^U)` (`prop:colim-finite`,
`isColimit_finiteLayerCocone`) — the bridge from finite to profinite cohomology,
which lives here rather than in TateCohomology.

* `foundations:annihilation` (profinite): for profinite `G` and discrete `A`,
  `Hⁿ(G, A)` is torsion for every `n ≥ 1`. This is exactly the torsion statement
  `ContinuousCohomology.isTorsion_groupCohomology` of `profinite-cohom:torsion`
  (each finite layer `Hⁿ(G ⧸ U, A^U)` is annihilated by `#(G ⧸ U) = [G : U]` by
  finite-group annihilation, and torsionness passes to the colimit); we re-export
  it here under the `foundations:annihilation` label to make the coverage
  explicit.
* `foundations:prime-to-order-vanish` (profinite): if multiplication by
  `[G : U] = #(G ⧸ U)` is an automorphism of `A` for every open normal
  `U ◁ G`, then `Hⁱ(G, A) = 0` for all `i ≥ 1`. The blueprint proof applies the
  finite-group vanishing to each layer `Hⁱ(G ⧸ U, A^U) = 0` (multiplication by
  `#(G ⧸ U)`, being central and `G`-equivariant, preserves the invariants `A^U`,
  so remains an automorphism there) and passes to the colimit. Within the
  standing discrete-module convention this covers `A` torsion of order prime to
  `#G` and `A` uniquely divisible (the remark's supernatural-order form).

## Status

The finite-layer step `isZero_layer_of_primeToOrder` is now proved in full
(`foundations-12-3-1`): the vanishing of each finite layer `Hⁱ(G ⧸ U, A^U)` rests
on the card-indexed finite-group prime-to-order vanishing
(`isZero_tate_of_card_bijective`, the degree-`≥ 1` transport of
`TateCohomology.card_smul_tateCohomology`/
`isZero_tateCohomology_of_primeToOrder_bijective` along `tateCohomologyIsoGroupCohomology`)
together with the fact that the central automorphism `#(G ⧸ U) • –` is preserved on the
invariants `A^U`. The continuous finite layer is identified with the discrete one by
`layerContAgreementIso`, and the passage to the colimit (`isZero_of_isColimit`) is proved here
in full.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep groupCohomology

namespace ContinuousCohomology

universe u

/-- A filtered/general colimit of a diagram all of whose objects are zero has a
zero apex: if every `F.obj j` is a zero object then the colimit `c.pt` is zero.
Each cocone leg `c.ι.app j` has zero source hence is the zero morphism, so the
identity of `c.pt` agrees with `0` after precomposition with every leg, and a
colimit cocone is jointly epic. -/
theorem isZero_of_isColimit {J : Type*} [Category J] {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, IsZero (F.obj j)) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  apply hc.hom_ext
  intro j
  have hj : c.ι.app j = 0 := (h j).eq_zero_of_src _
  simp [hj]

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  -- Coefficient module in the same universe as the group, matching the colimit
  -- description `isColimit_finiteLayerCocone` (whose cochain-level proof route is
  -- single-universe). No mathematical restriction for concrete instances.
  (A : Rep.{u, u, u} k G)

/-- **Annihilation by the index, profinite case** (`foundations:annihilation`).
For profinite `G`, a discrete `G`-module `A`, and every `n ≥ 1`, the cohomology
group `Hⁿ(G, A)` is torsion. This is the torsion statement
`profinite-cohom:torsion`, re-exported here under the `foundations:annihilation`
label; the blueprint deduces it from `prop:colim-finite`, each finite layer being
annihilated by `#(G ⧸ U) = [G : U]`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15, profinite clause)
theorem isTorsion_groupCohomology_of_profinite (hA : IsDiscrete A) {n : ℕ} (hn : 1 ≤ n) :
    IsAddTorsion (continuousCohomology n (discreteModel A)) :=
  isTorsion_groupCohomology A hA hn

section CardBijective

/-- The enumeration `Fintype.card H` of the card-bijective vanishing below is taken through
`Fintype.ofFinite`, the instance `TateCohomology.card_smul_tateCohomology` bakes in. -/
noncomputable local instance instFintypeOfFinitePrimeToOrderVanishing (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Card-bijective vanishing of Tate cohomology** (finite group). If
multiplication by `#H` is a bijection of a finite-group representation `B`, then
`Ĥⁱ(H, B) = 0` for every `i`. This is the card-indexed form of the finite-group
prime-to-order vanishing
`TateCohomology.isZero_tateCohomology_of_primeToOrder_bijective`:
`#H • 𝟙 B` is an isomorphism (from bijectivity), hence so is `#H • 𝟙 Ĥⁱ(H, B)`,
but `#H` annihilates `Ĥⁱ(H, B)` (`card_smul_tateCohomology`), so the group is
zero. Used to discharge the finite-layer step below with `B = A^U`, `H = G ⧸ U`. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16, finite-group card form)
private theorem isZero_tate_of_card_bijective {H : Type u} [Group H] [Finite H]
    (B : Rep k H) (hB : Function.Bijective (fun b : B => Fintype.card H • b)) (j : ℤ) :
    IsZero (tateCohomology B j) := by
  set m := Fintype.card H with hm
  have : IsIso (m • 𝟙 B : B ⟶ B) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hfun : (⇑(m • 𝟙 B : B ⟶ B) : B → B) = fun b => m • b := by
      funext b
      change (m • 𝟙 B : B ⟶ B).hom b = m • b
      rw [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply]
      simp
    rw [hfun]; exact hB
  have : (tateCohomologyFunctor (R := k) (G := H) j).Additive := by
    unfold _root_.tateCohomologyFunctor
    infer_instance
  have : IsIso ((tateCohomologyFunctor (R := k) (G := H) j).map
      (m • 𝟙 B : B ⟶ B)) := inferInstance
  have hmap : (tateCohomologyFunctor (R := k) (G := H) j).map (m • 𝟙 B : B ⟶ B)
      = m • 𝟙 (tateCohomology B j) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [hmap, ConcreteCategory.isIso_iff_bijective] at this
  have hinj := this.injective
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : tateCohomology B j, z = 0 := by
    intro z
    have hz : m • z = 0 := by rw [hm]; exact TateCohomology.card_smul_tateCohomology B j z
    apply hinj
    simp [hz]
  rw [key x, key y]

end CardBijective

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Multiplication by `m` restricts to the invariants.** If `a ↦ m • a` is a bijection of `A`,
then it is a bijection of the invariants `A^U = Rep.quotientToInvariants A U` (it is central and
`G`-equivariant, so preimages of invariant vectors are invariant). -/
theorem bijective_nsmul_quotientToInvariants (U : Subgroup G) [U.Normal] {m : ℕ}
    (hbijA : Function.Bijective (fun a : A => m • a)) :
    Function.Bijective (fun b : (Rep.quotientToInvariants A U) => m • b) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hbijA.injective
    have : ((m • x : (Rep.quotientToInvariants A U)) : A.V) =
        ((m • y : (Rep.quotientToInvariants A U)) : A.V) :=
      congrArg (fun z : (Rep.quotientToInvariants A U) => (z : A.V)) hxy
    simpa using this
  · intro y
    obtain ⟨a, ha⟩ := hbijA.surjective (y : A.V)
    have hae : m • a = (y : A.V) := ha
    have hmem : a ∈ Representation.invariants (A.ρ.comp U.subtype) := by
      rw [Representation.mem_invariants]
      intro g
      have hy : (A.ρ.comp U.subtype) g (y : A.V) = (y : A.V) := by
        have := y.2; rw [Representation.mem_invariants] at this; exact this g
      apply hbijA.injective
      change m • ((A.ρ.comp U.subtype) g a) = m • a
      rw [← map_nsmul, hae, hy]
    refine ⟨⟨a, hmem⟩, ?_⟩
    apply Subtype.ext
    change ((m • (⟨a, hmem⟩ : (Rep.quotientToInvariants A U)) :
      (Rep.quotientToInvariants A U)) : A.V) = (y : A.V)
    simpa using hae

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Vanishing of a finite layer under prime-to-order coefficients**
(`foundations:prime-to-order-vanish`, layer step). If multiplication by the index
`[G : U] = #(G ⧸ U)` is an automorphism of `A`, then the finite-layer cohomology
`Hⁱ(G ⧸ U, A^U)` vanishes for `i ≥ 1`.

Blueprint proof: multiplication by `#(G ⧸ U)` is central and `G`-equivariant, so
it restricts to an automorphism of the invariants `A^U = Rep.quotientToInvariants A U`; the
finite-group vanishing (`foundations:prime-to-order-vanish` in the ordinary range
`i ≥ 1`, via `tateCohomologyIsoGroupCohomology`) then kills
`Hⁱ(G ⧸ U, A^U)`. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16, finite-layer step)
theorem isZero_layer_of_primeToOrder {U : Subgroup G} [U.Normal]
    (hU : Function.Bijective (fun a : A => (U.index) • a))
    {i : ℕ} (hi : 1 ≤ i) :
    IsZero (groupCohomology (Rep.quotientToInvariants A U) i) := by
  have : NeZero i := ⟨by omega⟩
  by_cases hidx : U.index = 0
  · -- `[G : U] = 0`: multiplication by `0` is bijective on `A`, forcing `A` (hence
    -- the invariants `A^U`) to be a subsingleton, so `Hⁱ(G ⧸ U, A^U)` is a zero
    -- object and in particular zero.
    have : Subsingleton A := ⟨fun a b => hU.injective (by
      show U.index • a = U.index • b; rw [hidx]; simp)⟩
    have hBzero : IsZero (Rep.quotientToInvariants A U) := by
      rw [IsZero.iff_id_eq_zero]
      ext b
      exact Subsingleton.elim _ _
    exact (groupCohomology.functor k (G ⧸ U) i).map_isZero hBzero
  · -- `[G : U] ≠ 0`: the quotient `G ⧸ U` is finite. Multiplication by
    -- `m = #(G ⧸ U) = [G : U]`, being central and `G`-equivariant, restricts to a
    -- bijection of the invariants `A^U`; the finite-group prime-to-order vanishing
    -- then kills `Ĥⁱ(G ⧸ U, A^U)`, and `Ĥⁱ ≅ Hⁱ` for `i ≥ 1`.
    have : Finite (G ⧸ U) := (Subgroup.index_ne_zero_iff_finite).1 hidx
    -- pin `Fintype (G ⧸ U)` to `ofFinite` so `m` and the goal of
    -- `isZero_tate_of_card_bijective` (which bakes `ofFinite`) share one instance
    let : Fintype (G ⧸ U) := Fintype.ofFinite _
    have hmA : U.index = Fintype.card (G ⧸ U) := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
    set m := Fintype.card (G ⧸ U) with hmdef
    have hbijA : Function.Bijective (fun a : A => m • a) := by rw [← hmA]; exact hU
    -- Multiplication by `m` is a bijection of the invariants `A^U`.
    have hbijB := bijective_nsmul_quotientToInvariants A U hbijA
    -- Transport the finite-group vanishing `Ĥⁱ(G ⧸ U, A^U) = 0` along `Ĥⁱ ≅ Hⁱ`.
    have hz := isZero_tate_of_card_bijective (Rep.quotientToInvariants A U)
      (by rw [← hmdef]; exact hbijB) (i : ℤ)
    exact hz.of_iso
      (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U) i).symm

omit [TotallyDisconnectedSpace G] in
/-- **Vanishing of a continuous finite layer under prime-to-order coefficients**
(`foundations:prime-to-order-vanish`, continuous-layer step). Continuous variant
of `isZero_layer_of_primeToOrder`: if multiplication by the index
`[G : U] = #(G ⧸ U)` is an automorphism of `A`, then the *continuous* finite-layer
cohomology object `continuousCohomology i ((relInvariantsFunctor k U).obj (discreteModel A))` —
the object appearing as `(finiteLayerSystemCont A i).obj U` in the colimit
description — vanishes for `i ≥ 1`.

This is the layer input needed to assemble the profinite clause on the continuous
apex. It reduces to the already-proved discrete layer vanishing
`isZero_layer_of_primeToOrder` via the identification of the continuous cohomology
of the *finite* discrete group `G ⧸ U` with ordinary group cohomology of
`A^U` (`layerContAgreementIso`). -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16, continuous finite-layer step)
theorem isZero_layer_of_primeToOrder_cont (U : OpenNormalSubgroup G)
    (hU : Function.Bijective (fun a : A => ((U : Subgroup G).index) • a))
    {i : ℕ} (hi : 1 ≤ i) :
    IsZero (continuousCohomology i
      ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) := by
  -- `G ⧸ U` is finite and discrete: the continuous layer agrees with the ordinary group
  -- cohomology `Hⁱ(G ⧸ U, A^U)` (`layerContAgreementIso`), which vanishes by the discrete
  -- layer step.
  rw [← isZero_forget₂_iff]
  exact (isZero_layer_of_primeToOrder A hU hi).of_iso (layerContAgreementIso A U i)

/-- **Prime-to-order vanishing, profinite case** (`foundations:prime-to-order-vanish`).
For profinite `G` and discrete `A`, if multiplication by the index
`[G : U] = #(G ⧸ U)` is an automorphism of `A` for every open normal subgroup
`U ◁ G`, then the (continuous) profinite cohomology `Hⁱ(G, A) = 0` for all
`i ≥ 1`.

Here `Hⁱ(G, A)` is the **continuous** cohomology object
`continuousCohomology i (discreteModel A)`, matching the blueprint's
convention (a profinite group's cohomology is continuous cohomology) and the
ProfiniteCohomology colimit API: `isColimit_finiteLayerCocone` exhibits this
continuous apex as the filtered colimit of the continuous finite layers. The
discrete object `groupCohomology A i` is identified with this continuous apex only
through the still-unavailable discrete/continuous bridge, so the profinite clause
is homed on the continuous object throughout this part (cf. `Torsion.lean`,
`profinite-cohom:torsion`).

Proof: each continuous finite layer vanishes
(`isZero_layer_of_primeToOrder_cont`), and the continuous apex is the colimit of
these layers (`isColimit_finiteLayerCocone`, `prop:colim-finite`), so it is zero
(`isZero_of_isColimit`). Covers `A` torsion of order prime to `#G` and `A`
uniquely divisible. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16, profinite clause; continuous apex)
theorem isZero_groupCohomology_of_primeToOrder (hA : IsDiscrete A)
    (h : ∀ U : OpenNormalSubgroup G,
      Function.Bijective (fun a : A => ((U : Subgroup G).index) • a))
    {i : ℕ} (hi : 1 ≤ i) :
    IsZero (continuousCohomology i (discreteModel A)) := by
  obtain ⟨hc⟩ := isColimit_finiteLayerCocone A hA i
  refine isZero_of_isColimit hc (fun U => ?_)
  exact isZero_layer_of_primeToOrder_cont A U.unop (h U.unop) hi

end ContinuousCohomology
