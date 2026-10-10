/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Part 10: reusable topological-isomorphism packaging for `θᵢ` (`dual:abstract` (i))

This module provides the **topology plumbing** that turns the mathematical input of
`dual:abstract`(i) — additivity (`dual-4-1`), forward continuity (`dual-1-3-1`),
and *bijectivity* of the adjoint pairing map `θᵢ` (`dual-4-3` / `dual-4-4`) — into
a genuine **topological isomorphism** `ContinuousAddEquiv` (`≃ₜ+`) whose underlying
function is the given `θᵢ`, matching the `∃ e, ⇑e = thetaXCts` conclusions in
`CFT/Duality/Abstract.lean`.  The point is to *isolate* the topology arguments
(compact-to-Hausdorff homeomorphisms, discreteness of the source) from the
mathematical bijectivity, so the final `dual-4-5` assembly only has to supply the
bijectivity (and the non-automatic continuity) as hypotheses.

## The three degree regimes (`dual:topological-pairing` / `dual:abstract`)

The adjoint pairing map `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` lives in three
topological regimes, one per degree band:

* **compact → compact** (`i ≤ 0`): the source `Ĥⁱ(G,Hom(A,C))` is profinite
  (`homRepProfiniteGrp`, hence `CompactSpace`) and the target `Ĥ²⁻ⁱ(G,A)^∨` is the
  Pontryagin dual of the discrete `Ĥ²⁻ⁱ(G,A)` (`T2Space`).  A continuous additive
  *bijection* from a compact space to a Hausdorff space is automatically a
  homeomorphism (`Continuous.homeoOfEquivCompactToT2`), so the inverse is continuous
  for free; only forward continuity (`dual-1-3-1`) and bijectivity are needed.  Both
  `thetaLeZero_topological_iso` (general) and `..._free` use this regime.

* **discrete → discrete** (`i ≥ 2`): the source `Ĥⁱ(G,Hom(A,C))` is discrete
  (`TateDisc`) and so is the target dual `Ĥ²⁻ⁱ(G,A)^∨` (the Pontryagin dual of the
  *compact* `Ĥ²⁻ⁱ(G,A)`).  Forward continuity is automatic from the discrete source;
  the inverse continuity is automatic once the target is known discrete.  We package
  the inverse continuity as an explicit hypothesis (the dual-of-compact-is-discrete
  fact is not a Mathlib instance for the `→ₜ+ QModZd` incarnation), so the assembly
  only has to supply bijectivity plus that continuity.

* **discrete → profinite** (`i = 1`): the source `Ĥ¹(G,Hom(A,C))` is discrete
  (`TateDisc`) and the target `Ĥ¹(G,A)^∨` is profinite.  Forward continuity is
  automatic from the discrete source; the inverse continuity is the genuinely
  non-automatic leg and is taken as a hypothesis.

## Generic helpers

The regime lemmas are thin specializations of three source- and target-agnostic
helpers, which are the reusable core:

* `exists_continuousAddEquiv_of_continuous_bijective` — compact source, Hausdorff
  target: continuous additive bijection ⟹ `≃ₜ+`.
* `exists_continuousAddEquiv_of_bijective_discrete` — both discrete: additive
  bijection ⟹ `≃ₜ+`.
* `exists_continuousAddEquiv_of_bijective_discrete_domain` — discrete source,
  arbitrary target, with the inverse continuity supplied: additive bijection ⟹
  `≃ₜ+`.

## Reuse (do not redefine)

* `ContinuousAddEquiv` (`≃ₜ+`) and `Continuous.homeoOfEquivCompactToT2` : Mathlib.
* `AddEquiv.ofBijective` : Mathlib (a bijective `AddMonoidHom` is an `AddEquiv`).
* bundled adjoint homs `thetaLeZeroCtsHom` / `thetaOneCtsHom` / `thetaGeTwoCtsHom`
  and the bare maps `thetaXCts` : `TateCohomology.TopologicalDual` (`dual-1-3`,
  `dual-4-1`).
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

/-! ### Generic topology-plumbing helpers -/

/-- **Compact → Hausdorff packaging.**  A continuous additive *bijection* from a
compact additive group to a Hausdorff additive group underlies a
`ContinuousAddEquiv` with the same underlying function: the inverse is continuous
for free by `Continuous.homeoOfEquivCompactToT2`.  This is the topology plumbing for
the `i ≤ 0` (compact → compact) regime of `dual:abstract`(i). -/
-- blueprint.tex dual:abstract (i) (compact→compact topological-iso packaging)
theorem exists_continuousAddEquiv_of_continuous_bijective
    {X : Type*} {Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    (f : X →+ Y) (hf : Continuous f) (hbij : Function.Bijective f) :
    ∃ e : X ≃ₜ+ Y, ⇑e = ⇑f := by
  let ae : X ≃+ Y := AddEquiv.ofBijective f hbij
  have hcont : Continuous ⇑ae.toEquiv := hf
  let homeo : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := ae.toEquiv) hcont
  exact ⟨{ toAddEquiv := ae
           continuous_toFun := homeo.continuous_toFun
           continuous_invFun := homeo.continuous_invFun }, rfl⟩

/-- **Discrete → discrete packaging.**  An additive *bijection* between two discrete
additive groups underlies a `ContinuousAddEquiv` with the same underlying function:
continuity of both the map and its inverse is automatic (`continuous_of_discreteTopology`).
This is the topology plumbing for the `i ≥ 2` (discrete → discrete) regime of
`dual:abstract`(i) when the target is known discrete. -/
-- blueprint.tex dual:abstract (i) (discrete→discrete topological-iso packaging)
theorem exists_continuousAddEquiv_of_bijective_discrete
    {X : Type*} {Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y]
    (f : X →+ Y) (hbij : Function.Bijective f) :
    ∃ e : X ≃ₜ+ Y, ⇑e = ⇑f :=
  ⟨{ toAddEquiv := AddEquiv.ofBijective f hbij
     continuous_toFun := continuous_of_discreteTopology
     continuous_invFun := continuous_of_discreteTopology }, rfl⟩

/-- **Discrete-domain packaging.**  An additive *bijection* out of a discrete
additive group underlies a `ContinuousAddEquiv` with the same underlying function
as soon as its inverse is continuous: forward continuity is automatic
(`continuous_of_discreteTopology`), and the inverse continuity — the genuinely
non-automatic leg — is supplied.  This is the topology plumbing for the `i = 1`
(discrete → profinite) regime, and also covers `i ≥ 2` when the target's
discreteness is available only through the inverse map rather than as an instance. -/
-- blueprint.tex dual:abstract (i) (discrete-source topological-iso packaging)
theorem exists_continuousAddEquiv_of_bijective_discrete_domain
    {X : Type*} {Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    (f : X →+ Y) (hbij : Function.Bijective f)
    (hinv : Continuous ⇑(AddEquiv.ofBijective f hbij).symm) :
    ∃ e : X ≃ₜ+ Y, ⇑e = ⇑f :=
  ⟨{ toAddEquiv := AddEquiv.ofBijective f hbij
     continuous_toFun := continuous_of_discreteTopology
     continuous_invFun := hinv }, rfl⟩

section Regimes

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### Regime `i ≤ 0`: compact → compact

The source `Additive ↥(homRepProfiniteGrp …)` is `CompactSpace` (a `ProfiniteGrp`
incarnation) and the target `TateDisc A (2-i) →ₜ+ QModZd` is `T2Space` (the
compact-open dual of a discrete group), so `exists_continuousAddEquiv_of_continuous_bijective`
applies: bijectivity (`dual-4-3` / `dual-4-4`) plus forward continuity (`dual-1-3-1`)
give the topological isomorphism. -/

/-- **Packaging for `θᵢ`, `i ≤ 0`** (`dual:abstract`(i), compact → compact).  Given
forward continuity (`dual-1-3-1`) and bijectivity (`dual-4-3`/`dual-4-4`) of the
adjoint pairing map `thetaLeZeroCts`, produce a `ContinuousAddEquiv`
`Ĥⁱ(G,Hom(A,C)) ≃ₜ+ Ĥ²⁻ⁱ(G,A)^∨` whose underlying function is `thetaLeZeroCts`.
The inverse continuity is automatic (compact source, Hausdorff target). -/
-- blueprint.tex dual:abstract (i) (θᵢ topological-iso packaging, i ≤ 0)
theorem thetaLeZero_iso_of_continuous_bijective (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hcont : Continuous (thetaLeZeroCts A C fmC hCd i hi hlc eSrc))
    (hbij : Function.Bijective (thetaLeZeroCts A C fmC hCd i hi hlc eSrc)) :
    ∃ e : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃ₜ+ (TateDisc A (2 - i) →ₜ+ QModZd),
      ⇑e = thetaLeZeroCts A C fmC hCd i hi hlc eSrc :=
  exists_continuousAddEquiv_of_continuous_bijective
    (thetaLeZeroCtsHom A C fmC hCd i hi hlc eSrc) hcont hbij

/-! ### Regime `i = 1`: discrete → profinite

The source `TateDisc (homRep A C) 1` is discrete, so forward continuity is
automatic; the inverse continuity is supplied via
`exists_continuousAddEquiv_of_bijective_discrete_domain`. -/

/-- **Packaging for `θ₁`, `i = 1`** (`dual:abstract`(i), discrete → profinite).
Given bijectivity of `thetaOneCts` and the (non-automatic) continuity of its
inverse, produce a `ContinuousAddEquiv` `Ĥ¹(G,Hom(A,C)) ≃ₜ+ Ĥ¹(G,A)^∨` whose
underlying function is `thetaOneCts`.  Forward continuity is automatic (discrete
source). -/
-- blueprint.tex dual:abstract (i) (θ₁ topological-iso packaging, i = 1)
theorem thetaOne_iso_of_bijective_continuous_inv (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hbij : Function.Bijective (thetaOneCts A C fmC hCd))
    (hinv : Continuous ⇑(AddEquiv.ofBijective (thetaOneCtsHom A C fmC hCd) hbij).symm) :
    ∃ e : TateDisc (homRep A C) 1 ≃ₜ+ (TateDisc A 1 →ₜ+ QModZd),
      ⇑e = thetaOneCts A C fmC hCd :=
  exists_continuousAddEquiv_of_bijective_discrete_domain
    (thetaOneCtsHom A C fmC hCd) hbij hinv

/-! ### Regime `i ≥ 2`: discrete → discrete

The source `TateDisc (homRep A C) i` is discrete, so forward continuity is
automatic; the inverse continuity (equivalently, discreteness of the compact-open
dual target) is supplied via `exists_continuousAddEquiv_of_bijective_discrete_domain`. -/

/-- **Packaging for `θᵢ`, `i ≥ 2`** (`dual:abstract`(i), discrete → discrete).  Given
bijectivity of `thetaGeTwoCts` and the continuity of its inverse (automatic once the
compact-open dual target is known discrete), produce a `ContinuousAddEquiv`
`Ĥⁱ(G,Hom(A,C)) ≃ₜ+ Ĥ²⁻ⁱ(G,A)^∨` whose underlying function is `thetaGeTwoCts`.
Forward continuity is automatic (discrete source). -/
-- blueprint.tex dual:abstract (i) (θᵢ topological-iso packaging, i ≥ 2)
theorem thetaGeTwo_iso_of_bijective_continuous_inv (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (hbij : Function.Bijective (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ))
    (hinv : Continuous
      ⇑(AddEquiv.ofBijective (thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ) hbij).symm) :
    ∃ e : TateDisc (homRep A C) i ≃ₜ+
        (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd),
      ⇑e = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ :=
  exists_continuousAddEquiv_of_bijective_discrete_domain
    (thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ) hbij hinv

end Regimes

end TateCohomology
