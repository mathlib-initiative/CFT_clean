/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimarySquares


/-!
# The raised `ρ`-rung functoriality square `sq₁` for the pos ladder `L₂` node
(`dual-5-2-2-4-2`)

The `i ≥ 3` `FiveLemmaLadder` assembly of `dual-5-2-2-4` reads its two left-hand
lower nodes `L₁ = D(F, 3-i)(p)`, `L₂ = D(R, 3-i)(p)` at the **raised** degree
`3-i`, while the degree-`(i-1)` `θ`-verticals `Vim1.ladderThetaFPos` /
`ladderThetaRPos` produce their values at the spelling `2-(i-1)`.  The bundled
transports `dualRaisedHom` / `dualRaisedEquiv` and the raised `ρ`-rung
`ladderMapGrhoRaised` live in `GeneralBijectivityPosPrimaryDeltaSquare.lean`
together with the naturality identity `ladderMapGrhoRaised_dualRaisedHom`
(deliverable 3).

This module assembles that naturality identity with the degree-`(i-1)`
functoriality square `ladderSquareJPos` into the raised functoriality square
`raisedSquareJPos = sq₁` that the ladder consumes directly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {m : ℤ} {hi : 2 ≤ m} {hj : (2 - m : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p m hi hj A F R)

/-- **Raised `ρ`-rung functoriality square `sq₁`** (`dual-5-2-2-4-2`, deliverable
3).  For the raised transport verticals `θ₁ := dualRaisedHom_F ∘ ladderThetaFPos`,
`θ₂ := dualRaisedHom_R ∘ ladderThetaRPos` and the raised `ρ`-dual
`g₁ := ladderMapGrhoRaised V hab`, the square `g₁ (θ₁ u) = θ₂ (f₁ u)` holds with
`f₁ = ladderMapF4Pos S p m` (`= ladderMapF1Pos` at `m = i-1`).  It reduces, via the
transport naturality `ladderMapGrhoRaised_dualRaisedHom` and the degree-`m`
functoriality square `ladderSquareJPos V`, to those two landed facts — no new
analytic content.  This is the `sq₁` field the `i ≥ 3` FiveLemmaLadder assembly at
the `L₂` node consumes (instantiated at `Vim1`, `m = i-1`, `b = 3-i`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (raised ρ-rung square sq₁; L₂ node bridge)
theorem raisedSquareJPos {b : ℤ} (hab : (2 - m : ℤ) = b)
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) m) p)) :
    V.ladderMapGrhoRaised hab (dualRaisedHom F hab hj p V.eTgtF (V.ladderThetaFPos u))
      = dualRaisedHom R hab hj p V.eTgtR
          (V.ladderThetaRPos (ladderMapF4Pos S p m u)) := by
  rw [ladderMapGrhoRaised_dualRaisedHom, ladderSquareJPos V S hSj]

end ThetaResolutionVerticalsPos

end TateCohomology
