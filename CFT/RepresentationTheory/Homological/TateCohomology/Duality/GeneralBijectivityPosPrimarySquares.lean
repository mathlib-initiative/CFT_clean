/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PosFunctorialitySquares


/-!
# The pos `p`-primary functoriality squares (`dual-5-2-2-3-2`)

Task `dual-5-2-2-3-2`.  Pos, `p`-primary analogs of `ladderSquareJ` /
`ladderSquareIota` (`CFT/Duality/GeneralBijectivityLadder.lean`), over the
`i ≥ 2` five-lemma ladder of `CFT/Duality/GeneralBijectivityPosPrimary.lean`
(task `dual-5-2-2-1`).

The two functoriality (same-degree) rungs of the pos `p`-primary five-lemma
diagram commute:

* **`ladderSquareJPos`** — the `ρ`/`j`-rung square
  `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)`, i.e.
  `ladderMapGrhoPos (ladderThetaFPos u) = ladderThetaRPos (ladderMapF4Pos S p i u)`,
  once `hSj : S.j = (MonoidalClosed.pre V.ρ).app C`.  Consumed as `sq₄` at `Vi`
  (degree `i`) and `sq₁` at `Vim1` (degree `i-1`).
* **`ladderSquareIotaPos`** — the `π`/`ι`-rung square
  `g₃ (θ(A)(p) u) = θ(F)(p) (f₃ u)`, i.e.
  `ladderMapGpiPos (ladderThetaAPos u) = ladderThetaFPos (ladderMapF3Pos S p i u)`,
  once `hSi : S.i = (MonoidalClosed.pre V.π).app C`.  Consumed as `sq₃`.

## Blueprint

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (functoriality rungs
sq₁/sq₃/sq₄) / `prop:profinite-cup-compat`(ii).

## Proofs

The proofs reduce — exactly as `ladderSquareJ`/`ladderSquareIota` reduce to
`ThetaResolutionVerticals.thetaFunctorialitySquare_j`/`_iota` in the `i ≤ 0`
branch — to the pos functoriality engine
`thetaGeTwoFunctorialitySquare_j`/`_iota` of task `dual-5-2-2-3-1` (its
functoriality-engine child `dual-5-2-2-3-1-2`).  The only glue is the
`hSj`/`hSi` identification of the extracted upper maps
`ladderMapF4Pos`/`ladderMapF3Pos` (`= (S.mapj/mapι i)(p)`) with the engine's
`(Hom ρ/π)_*(p) = (tateProfiniteMap ((pre ρ/π).app C) i)(p)`, via
`LevelCompactSES.mapj/mapι = tateLESMapj/ι = tateProfiniteMap`.  The engine is
consumed, **not** inlined.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

open MonoidalCategory in
/-- **`j`-rung functoriality square, pos `p`-primary** (`dual:abstract`(ii)
Step 3 / `prop:profinite-cup-compat`(ii)): `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)`
for the extracted pos ladder maps, with `f₄ = ladderMapF4Pos S p i`
(`= (S.mapj i)(p) = (tateProfiniteMap ((pre ρ).app C) i)(p)` once
`hSj : S.j = (pre ρ).app C`), `θ(F)(p) = ladderThetaFPos V`,
`θ(R)(p) = ladderThetaRPos V`, and `g₄ = ladderMapGrhoPos V`.  The `dual-5-2-2`
assembly uses this at `Vi` (for `sq₄`, degree `i`) and at `Vim1` (for `sq₁`,
degree `i-1`, where `ladderMapF4Pos S p (i-1)` matches `ladderMapF1Pos`).

Pos analog of `TateCohomology.ladderSquareJ`
(`CFT/Duality/GeneralBijectivityLadder.lean`); reduces (like it) to the pos
functoriality engine `thetaGeTwoFunctorialitySquare_j` of task
`dual-5-2-2-3-1` (child `dual-5-2-2-3-1-2`) after the `hSj` identification of
`ladderMapF4Pos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (j-rung square sq₁/sq₄; prop:profinite-cup-compat (ii))
theorem ladderSquareJPos
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) i) p)) :
    V.ladderMapGrhoPos (V.ladderThetaFPos u)
      = V.ladderThetaRPos (ladderMapF4Pos S p i u) := by
  -- Identify the extracted upper map `f₄ = (S.mapj i)(p)` with the engine's
  -- `(Hom ρ)_*(p) = (tateProfiniteMap ((pre ρ).app C) i)(p)` via
  -- `hSj : S.j = (pre ρ).app C` (`S.mapj = tateLESMapj = tateProfiniteMap`).
  have hf4 : ladderMapF4Pos S p i u
      = primaryComponentMap (tateProfiniteMap (homRep F C) (homRep R C)
          ((MonoidalClosed.pre V.ρ).app C) i).hom.toAddMonoidHom p u := by
    rw [ladderMapF4Pos, LevelCompactSES.mapj, tateLESMapj, hSj]
  rw [hf4]
  exact thetaGeTwoFunctorialitySquare_j V u

open MonoidalCategory in
/-- **`ι`-rung functoriality square, pos `p`-primary** (`dual:abstract`(ii)
Step 3 / `prop:profinite-cup-compat`(ii)): `g₃ (θ(A)(p) u) = θ(F)(p) (f₃ u)`
for the extracted pos ladder maps, with `f₃ = ladderMapF3Pos S p i`
(`= (S.mapι i)(p) = (tateProfiniteMap ((pre π).app C) i)(p)` once
`hSi : S.i = (pre π).app C`), `θ(A)(p) = ladderThetaAPos V`,
`θ(F)(p) = ladderThetaFPos V`, and `g₃ = ladderMapGpiPos V`.  The `dual-5-2-2`
assembly uses this at `Vi` (for `sq₃`).

Pos analog of `TateCohomology.ladderSquareIota`
(`CFT/Duality/GeneralBijectivityLadder.lean`); reduces (like it) to the pos
functoriality engine `thetaGeTwoFunctorialitySquare_iota` of task
`dual-5-2-2-3-1` (child `dual-5-2-2-3-1-2`) after the `hSi` identification of
`ladderMapF3Pos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (ι-rung square sq₃; prop:profinite-cup-compat (ii))
theorem ladderSquareIotaPos
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSi : S.i = (MonoidalClosed.pre V.π).app C)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p)) :
    V.ladderMapGpiPos (V.ladderThetaAPos u)
      = V.ladderThetaFPos (ladderMapF3Pos S p i u) := by
  -- Identify the extracted upper map `f₃ = (S.mapι i)(p)` with the engine's
  -- `(Hom π)_*(p) = (tateProfiniteMap ((pre π).app C) i)(p)` via
  -- `hSi : S.i = (pre π).app C` (`S.mapι = tateLESMapι = tateProfiniteMap`).
  have hf3 : ladderMapF3Pos S p i u
      = primaryComponentMap (tateProfiniteMap (homRep A C) (homRep F C)
          ((MonoidalClosed.pre V.π).app C) i).hom.toAddMonoidHom p u := by
    rw [ladderMapF3Pos, LevelCompactSES.mapι, tateLESMapι, hSi]
  rw [hf3]
  exact thetaGeTwoFunctorialitySquare_iota V u

end ThetaResolutionVerticalsPos

end TateCohomology
