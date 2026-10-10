/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary


/-!
# Degree-transport helpers for the pos δ-rung square (`dual-5-2-2-3-3`)

The pos lower connecting rung `ladderMapG2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`) reads its `R`-corner at the
**raised** degree `3-i`, whereas the `R`-corner θ-vertical `ladderThetaRPos Vim1`
(over the degree-`i-1` bundle `Vim1`) produces it at degree `2-(i-1)`.  These two
integers are equal (`2-(i-1) = 3-i` by `ring`) but *not definitionally* equal
(stuck `ℤ` subtraction), so the profinite incarnation datum and the θ-vertical
value must be transported across the degree equality.

The three helpers `eTgtRaised`/`hTgtRaised`/`dualRaised` perform this transport (the
pos analog of the `eqToHom`/`ladderThetaA_deltaDegreeBridge` casts of the `i ≤ 0`
proof), by generalizing the degree to a free variable and `subst`ing the equality.
They are consumed by the connecting square `ladderSquare2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquare.lean`) and its two transport
bridges (`CFT/Duality/GeneralBijectivityPosPrimaryDeltaF2.lean`,
`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquareLHS.lean`); they live in this
shared base module so both the square and its bridges can import them without a
dependency cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Transport a projection-compatible profinite target incarnation of `Ĥᵃ(G,M)`
across a degree equality `a = b`. -/
noncomputable def eTgtRaised (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ} (hab : a = b)
    (ha : a ≤ 0)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a)) :
    Additive ↥(tateProfiniteProfiniteGrp M b (hab ▸ ha)) ≃+ ↥(tateProfinite M b) :=
  hab ▸ e

omit [TotallyDisconnectedSpace G] in
/-- The cone-leg law transports across the degree equality. -/
theorem hTgtRaised (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ} (hab : a = b) (ha : a ≤ 0)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a))
    (hTgt : ∀ (U : OpenNormalSubgroup G) (x : ↥(tateProfiniteProfiniteGrp M a ha)),
        (tateProfiniteπ M a ha U) (e (Additive.ofMul x))
          = limit.π (tateProfiniteFiniteDiagram M a ha ⋙ forget₂ FiniteGrp ProfiniteGrp) U x) :
    ∀ (U : OpenNormalSubgroup G) (x : ↥(tateProfiniteProfiniteGrp M b (hab ▸ ha))),
        (tateProfiniteπ M b (hab ▸ ha) U) (eTgtRaised M hab ha e (Additive.ofMul x))
          = limit.π (tateProfiniteFiniteDiagram M b (hab ▸ ha) ⋙ forget₂ FiniteGrp ProfiniteGrp)
              U x := by
  subst hab; rw [eTgtRaised]; exact hTgt

/-- Transport a `ℚ/ℤ`-character on the `p`-Sylow comap subgroup across the degree
equality, matching the transported incarnation `eTgtRaised`. -/
noncomputable def dualRaised (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ} (hab : a = b)
    (ha : a ≤ 0) (p : ℕ)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a))
    (φ : ↥((abelianProfinitePSylow p ↥(tateProfinite M a)).comap e.toAddMonoidHom) →ₜ+ QModZd) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite M b)).comap
        (eTgtRaised M hab ha e).toAddMonoidHom) →ₜ+ QModZd := by
  subst hab; exact φ

end TateCohomology
