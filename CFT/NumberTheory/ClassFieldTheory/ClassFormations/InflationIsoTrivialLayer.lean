/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationRestriction


/-!
# Part 9: degree-1 inflation transitions are isos below a trivial-action layer (A-side)

This module proves the categorical input `class-formations-8-2-2-1` for the
A-side stationary colimit leg in degree 1 of the profinite Nakayama–Tate
proposition (`cf:nakayama-tate-profinite`, `i = 1`).

## Main results

* `ContinuousCohomology.isZero_groupCohomology_one_of_trivial_torsionFree` —
  for a finite group `H` acting **trivially** on an additively **torsion-free**
  module `M`, `H¹(H, M) = 0`.  Route: `groupCohomology.H1IsoOfIsTrivial`
  identifies `H¹(H, M)` with the additive homs `Additive H →+ M`, and any hom
  from a finite group into a torsion-free abelian group is `0` (multiply by
  `Nat.card H`).

* `ContinuousCohomology.isIso_inflationMap_one_of_trivial_below` — for `G`
  profinite, `A : Rep ℤ G` `ℤ`-free, and open normal `V ≤ U₀` with `U₀` acting
  trivially on `A`, the finite-layer inflation transition
  `inflationMap (A := A) (h : V ≤ U₀) 1 : H¹(G⧸U₀, A^{U₀}) ⟶ H¹(G⧸V, A^V)` is a
  categorical isomorphism.

  Route (blueprint `cf:nakayama-tate-profinite`, `i = 1`): the residual pair is
  `Q = G⧸V`, `S = U₀⧸V = quotOfQuot V U₀`, coefficients `M = A^V`.  In the
  five-term inflation–restriction sequence (`groupCohomology.H1InfRes`,
  `foundations:inf-res`) inflation `H¹(Q⧸S, M^S) → H¹(Q, M)` is a monomorphism
  (Mathlib `Mono` instance); it is also epi because exactness at `H¹(Q, M)` makes
  its image the kernel of restriction to `H¹(S, M) = H¹(U₀⧸V, A^V)`, which
  VANISHES (`isZero_groupCohomology_one_of_trivial_torsionFree`, since `U₀⧸V` is
  finite and acts trivially on the torsion-free `A^V`).  A mono + epi map in the
  abelian category `ModuleCat k` is an iso.  Finally the discrete finite-layer
  `inflationMap` is bridged to this abstract inflation `inf (A^V) (U₀⧸V) 1` via
  the third-isomorphism identifications `QuotientGroup.quotientQuotientEquivQuotient`/
  `infTransCoeffIso`/`revCoeffIso` (packaged as `isIso_inflationMap_one`), so `IsIso`
  transports.

-- blueprint.tex cf:nakayama-tate-profinite (i = 1) — trivial-action inflation iso
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section Vanishing

/-- **H¹ of a finite group acting trivially on a torsion-free module vanishes.**

For a finite group `H` and an additively torsion-free module `M` on which `H`
acts trivially, `H¹(H, M) = 0`.  Via `groupCohomology.H1IsoOfIsTrivial`,
`H¹(H, M)` is the additive homs `Additive H →+ M`; any such hom `f` satisfies
`(Nat.card H) • f x = f ((Nat.card H) • x) = f 0 = 0` (Lagrange, additive form),
so `f x = 0` since `M` is torsion-free and `Nat.card H ≠ 0`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) — vanishing input
theorem isZero_groupCohomology_one_of_trivial_torsionFree
    {k H : Type u} [CommRing k] [Group H] [Finite H] (M : Rep k H) [M.ρ.IsTrivial]
    [IsAddTorsionFree M] :
    IsZero (groupCohomology M 1) := by
  have : Nonempty (Additive H) := ⟨Additive.ofMul 1⟩
  have hzero : ∀ (f : Additive H →+ M) (x : Additive H), f x = 0 := by
    intro f x
    have hcard : (Nat.card (Additive H)) • x = 0 := card_nsmul_eq_zero'
    have hne : Nat.card (Additive H) ≠ 0 := Nat.card_pos.ne'
    have h1 : (Nat.card (Additive H)) • f x = (Nat.card (Additive H)) • (0 : M) := by
      rw [smul_zero, ← map_nsmul, hcard, map_zero]
    exact IsAddTorsionFree.nsmul_right_injective hne h1
  have : Subsingleton (Additive H →+ M) :=
    ⟨fun f g => AddMonoidHom.ext fun x => by rw [hzero f x, hzero g x]⟩
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _)
    (groupCohomology.H1IsoOfIsTrivial M)

end Vanishing

section Main

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The residual layer `U₀⧸V` acts trivially on `A^V`.**

If `U₀` acts trivially on `A` and `V ≤ U₀`, then `A^V = A^{U₀}` is fixed by every
element of `U₀`, so the induced action of `S = quotOfQuot V U₀ = U₀⧸V` (as a
subgroup of `G⧸V`) on the fixed module `A^V` is trivial. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) — residual triviality
theorem isTrivial_res_fixedRep_quotOfQuot (A : Rep.{u, u, u} k G)
    {V U₀ : Subgroup G} [V.Normal] [U₀.Normal]
    (htriv : Representation.IsTrivial (A.ρ.comp U₀.subtype)) :
    (Rep.res (TateCohomology.quotOfQuot V U₀).subtype
      (Rep.quotientToInvariants A V)).ρ.IsTrivial := by
  refine ⟨fun g => ?_⟩
  obtain ⟨u, hu, hval⟩ := g.2
  refine LinearMap.ext fun x => ?_
  -- `g.val = mk' V u` with `u ∈ U₀`; the `G⧸V`-action of `mk' V u` on `A^V` is
  -- `A.ρ u` restricted to the invariants, which is the identity since `A.ρ u = 1`.
  change (Rep.quotientToInvariants A V).ρ (g : G ⧸ V) x = x
  have hgval : (g : G ⧸ V) = QuotientGroup.mk' V u := hval.symm
  apply Subtype.ext
  rw [hgval]
  change A.ρ u (x : A.V) = (x : A.V)
  exact Representation.isTrivial_apply (A.ρ.comp U₀.subtype) ⟨u, hu⟩ (x : A.V)

omit [TopologicalSpace k] [DiscreteTopology k] [TotallyDisconnectedSpace G] in
/-- **Degree-1 inflation transitions are isos below a trivial-action `U₀`
(torsion-free form).**

For `G` profinite, `A : Rep k G` additively torsion-free, and an open normal `U₀`
acting trivially on `A`, the finite-layer inflation transition
`inflationMap (A := A) (h : V ≤ U₀) 1 : H¹(G⧸U₀, A^{U₀}) ⟶ H¹(G⧸V, A^V)` is a
categorical isomorphism for every open normal `V ≤ U₀`.

Proof: the abstract residual-pair inflation `inf (A^V) (U₀⧸V) 1` is mono (Mathlib
`H1InfRes` mono) and epi (exactness at the middle term + vanishing of the
restriction target `H¹(U₀⧸V, A^V) = 0`), hence iso; the discrete `inflationMap`
is `ε' ≫ inf …` with `ε'` an iso (third-isomorphism transport); the last two steps
are `isIso_inflationMap_one`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) — trivial-action inflation iso
theorem isIso_inflationMap_one_of_trivial_below (A : Rep.{u, u, u} k G)
    [IsAddTorsionFree A] {V U₀ : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    IsIso (inflationMap (A := A) h 1) := by
  -- Package the pointwise trivial-action hypothesis as `Representation.IsTrivial`
  -- (stated pointwise in the signature to stay diamond-free at `k = ℤ`).
  have htrivR : Representation.IsTrivial (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    ⟨fun u => LinearMap.ext fun a => htriv u a⟩
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set K := TateCohomology.quotOfQuot (V : Subgroup G) (U₀ : Subgroup G) with hKdef
  -- `A^V` is torsion-free (submodule of the torsion-free `A`).
  have : IsAddTorsionFree (Rep.res K.subtype B) :=
    (Submodule.injective_subtype
      (Representation.invariants (A.ρ.comp (V : Subgroup G).subtype))).isAddTorsionFree
      (Submodule.subtype _).toAddMonoidHom
  -- `U₀⧸V` acts trivially on `A^V`.
  have : (Rep.res K.subtype B).ρ.IsTrivial :=
    isTrivial_res_fixedRep_quotOfQuot A htrivR
  -- Vanishing of `H¹(U₀⧸V, A^V)`; the third-isomorphism transport and the
  -- five-term-sequence argument are `isIso_inflationMap_one`.
  exact isIso_inflationMap_one A h
    (isZero_groupCohomology_one_of_trivial_torsionFree (Rep.res K.subtype B))

end Main

section Integer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-1 inflation transitions are isos below a trivial-action `U₀`
(`ℤ`-free form, `class-formations-8-2-2-1`).**

Specialisation of `isIso_inflationMap_one_of_trivial_below` to `A : Rep ℤ G`
finitely generated and `ℤ`-free: `Module.Free ℤ A` supplies the additive
torsion-freeness (a free `ℤ`-module has no additive torsion).  The trivial-action
hypothesis is stated pointwise (`A.ρ u a = a`) to avoid the `Module ℤ ↑A` diamond
(`A.hV2` vs `AddCommGroup.toIntModule`) that stating `Representation.IsTrivial`
directly at `k = ℤ` would trigger; cf. `finite_homFixedLayer`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) — ℤ-free inflation iso
theorem isIso_inflationMap_one_of_trivial_below_int (A : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Free ℤ A] {V U₀ : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    IsIso (inflationMap (A := A) h 1) := by
  -- `isTorsionFree_int_iff_isAddTorsionFree` is over `AddCommGroup.toIntModule`; torsion-freeness
  -- from `Module.Free` is over `A.hV2` (the default since Mathlib #44219); the structures agree.
  have : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by
        convert (inferInstance : Module.IsTorsionFree ℤ A) using 2
        exact Subsingleton.elim _ _)
  exact isIso_inflationMap_one_of_trivial_below (k := ℤ) A h htriv

end Integer

end ContinuousCohomology
