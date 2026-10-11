/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNFaithfulPontryagin


/-!
# Reduction-step helpers for the relative NT iso in Pontryagin form (`i ≥ 2`)

This module previously assembled the **all-`N` relative finite Nakayama–Tate iso in
Pontryagin form** `relativeHomFixedLayerPontryaginEquiv` on the `N`-fixed
`Hom(A,D)` layer with `N` acting possibly non-trivially on `A`.  That assembly
bottomed out at a faithful-action base case that is **REFUTED and absent from the
blueprint** (see `class-formations-8-1-1-1-2-1-1-1-3`); the blueprint only ever
uses `A^U = A` trivial-action layers, handled by
`cofinalLayerNakayamaTatePontryaginEquiv`.  The false assembly
`relativeHomFixedLayerPontryaginEquiv` has therefore been **removed**
(`class-formations-8-1-1-1-2-1-3-2`).

What remains here are the honest reduction-step `MulEquiv` helpers
(`relativeHomReductionHomEquiv`, `relativeHomReductionAEquiv`,
`relativeHomReductionAPontryaginEquiv`) and the Pontryagin-dual congruence helpers
(`ctsMonoidHomOfMulEquiv`, `pontryaginDualCongr`), which are correct in isolation
(they encode Noether-III / dimension-shift reductions, not the refuted base case).

`[Module.Free ℤ A]` and `[Module.Finite ℤ A]` are carried exactly; no new axioms.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteRelativeHomTNPontryagin
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open ContinuousCohomology (nestedInvariantsIso)

/-! ## Pontryagin-dual functoriality on discrete finite groups

The route-B′ assembly (`class-formations-8-3-1-1-1-1-1-3`) transports the
`PontryaginDual` on the A side *covariantly* along the A-side reduction
`MulEquiv`.  Mathlib's `PontryaginDual.map` is the contravariant functor on
`ContinuousMonoidHom`s; the two `PontryaginDual.map`s of a group isomorphism and
its inverse are mutually inverse, giving the induced isomorphism of duals.  On a
discrete group every group hom is continuous, so we package this for the discrete
Tate-cohomology layers. -/

/-- A group isomorphism between discrete groups as a `ContinuousMonoidHom` (every
map out of a discrete space is continuous). -/
noncomputable def ctsMonoidHomOfMulEquiv {X Y : Type*} [Monoid X] [Monoid Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    (e : X ≃* Y) : X →ₜ* Y :=
  { e.toMonoidHom with continuous_toFun := continuous_of_discreteTopology }

@[simp]
theorem ctsMonoidHomOfMulEquiv_apply {X Y : Type*} [Monoid X] [Monoid Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    (e : X ≃* Y) (x : X) : ctsMonoidHomOfMulEquiv e x = e x := rfl

/-- **Pontryagin-dual congruence.**  A group isomorphism `e : X ≃* Y` between
discrete topological groups induces an isomorphism `PontryaginDual X ≃* PontryaginDual Y`
of their Pontryagin duals, covariantly: it is `PontryaginDual.map (e.symm)` with
inverse `PontryaginDual.map e` (recall `PontryaginDual.map` is contravariant). -/
noncomputable def pontryaginDualCongr {X Y : Type*} [CommGroup X] [CommGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] (e : X ≃* Y) :
    PontryaginDual X ≃* PontryaginDual Y where
  toFun := PontryaginDual.map (ctsMonoidHomOfMulEquiv e.symm)
  invFun := PontryaginDual.map (ctsMonoidHomOfMulEquiv e)
  left_inv χ := by
    ext x
    simp only [PontryaginDual.map_apply, ctsMonoidHomOfMulEquiv_apply,
      MulEquiv.symm_apply_apply]
  right_inv χ := by
    ext y
    simp only [PontryaginDual.map_apply, ctsMonoidHomOfMulEquiv_apply,
      MulEquiv.apply_symm_apply]
  map_mul' a b := map_mul _ a b

/-! ## Route-B′ inductive-step reduction `MulEquiv`s (`K = N ⊓ ker(Γ → Aut A)`)

For a finite discrete group `Γ`, `N ⊴ Γ`, an open normal `Kon ⊴ Γ` with
`Kon ≤ N` acting **trivially** on `A` (the peeled-off part of `N` — in the
assembly `Kon = N ⊓ ker(Γ → Aut A)`), these `MulEquiv`s identify both sides of
the Pontryagin Nakayama–Tate target at `(Γ, N)` with the corresponding sides at
the strictly smaller quotient `(Γ/K, N/K)`.  They are the `MulEquiv` analogues of
the reduction transported in the `K ≠ ⊥` branch of `finite_relativeHomFixedLayer`
(`RelativeHomTN.lean`), built from the very same machinery
(`homFixedReductionIso` / `nestedInvariantsIso` +
`tateCohomologyIsoOfCompatiblePair`). -/

/-- **Hom-side inductive-step reduction `MulEquiv`.**  Relates the `N`-fixed
Pontryagin NT Hom layer at `(Γ, N)` to the `(N/K)`-fixed layer at `(Γ/K, N/K)`:
`Multiplicative Ĥⁱ(Γ/N, Hom(A,D)^N) ≃* Multiplicative Ĥⁱ((Γ/K)/(N/K), Hom(A^K,D^K)^{N/K})`.
Built from `homFixedReductionIso` (Noether III + trivial-`K`-action coefficient
identification) and `tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; route-B′ reduction step, iso).
noncomputable def relativeHomReductionHomEquiv
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (_fm : FormationModule D)
    (i : ℤ)
    (Kon : OpenNormalSubgroup Γ) (hKN : (Kon : Subgroup Γ) ≤ N)
    (htriv : ∀ (u : (Kon : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ)))
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (Kon : Subgroup Γ))).obj
            (Rep.quotientToInvariants D (Kon : Subgroup Γ)))
          (N.map (QuotientGroup.mk' (Kon : Subgroup Γ))))) := by
  haveI : CompactSpace Γ := Finite.compactSpace
  haveI : TotallyDisconnectedSpace Γ := inferInstance
  exact AddEquiv.toMultiplicative
    (tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (Kon : Subgroup Γ) N hKN)
        (homFixedReductionIso A D Kon N hKN htriv) i).toLinearEquiv.toAddEquiv

/-- **A-side inductive-step reduction `MulEquiv`.**  Relates the `N`-fixed
Pontryagin NT A layer at `(Γ, N)` to the `(N/K)`-fixed layer at `(Γ/K, N/K)`,
using `A^N = (A^K)^{N/K}` (Noether III on invariants):
`Multiplicative Ĥ^{2-i}(Γ/N, A^N) ≃* Multiplicative Ĥ^{2-i}((Γ/K)/(N/K), (A^K)^{N/K})`.
Built from `nestedInvariantsIso` and `tateCohomologyIsoOfCompatiblePair` at degree
`2 - i`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; route-B′ reduction step, iso;
-- A-side nested invariants).
noncomputable def relativeHomReductionAEquiv
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    (i : ℤ)
    (Kon : OpenNormalSubgroup Γ) (hKN : (Kon : Subgroup Γ) ≤ N) :
    Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants A (N : Subgroup Γ)))
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (Kon : Subgroup Γ))
          (N.map (QuotientGroup.mk' (Kon : Subgroup Γ))))) :=
  AddEquiv.toMultiplicative
    (tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (Kon : Subgroup Γ) N hKN)
        (nestedInvariantsIso A (Kon : Subgroup Γ) N hKN) (2 - i)).toLinearEquiv.toAddEquiv

/-- **A-side inductive-step reduction on Pontryagin duals.**  The `PontryaginDual`
of `relativeHomReductionAEquiv`, obtained via `pontryaginDualCongr` (the discrete
Tate layers carry the discrete topology):
`PontryaginDual (Multiplicative Ĥ^{2-i}(Γ/N, A^N))`
`≃* PontryaginDual (Multiplicative Ĥ^{2-i}((Γ/K)/(N/K), (A^K)^{N/K}))`.
This is what the assembly composes on the right of the recursive call at `Γ/K`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; route-B′ reduction step,
-- Pontryagin-dual A side).
noncomputable def relativeHomReductionAPontryaginEquiv
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    (i : ℤ)
    (Kon : OpenNormalSubgroup Γ) (hKN : (Kon : Subgroup Γ) ≤ N) :
    PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants A (N : Subgroup Γ))))
      ≃* PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (Kon : Subgroup Γ))
          (N.map (QuotientGroup.mk' (Kon : Subgroup Γ)))))) := by
  haveI : Fintype (Γ ⧸ (Kon : Subgroup Γ)) := Fintype.ofFinite _
  haveI : DecidableEq (Γ ⧸ (Kon : Subgroup Γ)) := Classical.decEq _
  haveI : Fintype ((Γ ⧸ (Kon : Subgroup Γ)) ⧸
      (N.map (QuotientGroup.mk' (Kon : Subgroup Γ)))) := Fintype.ofFinite _
  haveI : DecidableEq ((Γ ⧸ (Kon : Subgroup Γ)) ⧸
      (N.map (QuotientGroup.mk' (Kon : Subgroup Γ)))) := Classical.decEq _
  exact pontryaginDualCongr (relativeHomReductionAEquiv N A i Kon hKN)

end ClassFieldTheory
