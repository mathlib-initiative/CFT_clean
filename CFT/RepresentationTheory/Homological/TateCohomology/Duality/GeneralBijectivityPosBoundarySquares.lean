/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.OneFunctorialitySquares


/-!
# The `i = 2` boundary functoriality square `sq₁` (`dual-5-2-2-5-3-1`)

Task `dual-5-2-2-5-3-1` — the first commuting square (`FiveLemmaLadder.sq₁`) of the
`i = 2` boundary five-lemma ladder (`dual-5-2-2-5-3`).

Unlike the `i ≥ 3` case — where `sq₁` reuses `Vim1.ladderSquareJPos`
(`CFT/Duality/GeneralBijectivityPosPrimarySquares.lean`) on the `(i-1)` incarnation
bundle — at `i = 2` the upper-left corners are the **discrete degree-1** (`i = 1`
Tate regime) corners `θ₁ = thetaOnePrimaryMap F`, `θ₂ = thetaOnePrimaryMap R`
(`CFT/Duality/PrimaryComponentOneIso.lean`) and the lower rung is the new discrete
degree-1 map `g₁ = ladderMapGrhoBoundary`
(`CFT/Duality/GeneralBijectivityPosBoundary.lean`, `dual-5-2-2-5-1`).  So `sq₁` is
a genuinely new degree-1 functoriality square, not a `Vi` reuse.

## Deliverable

`ladderSquareJBoundary`: for the presentation's `A`-side coefficient map
`ρ = V.ρ : R ⟶ F`, the dual level-compact SES
`S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)` with
`hSj : S.j = (MonoidalClosed.pre V.ρ).app C`, and eval cups of `F`/`R` at the seam
bidegree `(1, 1)`,

    ladderMapGrhoBoundary V.ρ p (thetaOnePrimaryMap F C fmC hCd p x)
      = thetaOnePrimaryMap R C fmC hCd p (ladderMapF1Pos S p 2 x)

for `x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) 1) p)`.  The types
line up because `TateDisc M j := ↥(tateProfinite M j)`, so `θ₁`'s domain is defeq to
`f₁`'s domain and `f₁`'s codomain (degree `i-1 = 2-1 = 1`) is defeq to `θ₂`'s
domain.

## Engine

This is the naturality of the degree-1 duality pairing in the coefficient argument —
the degree-1 analog of the `i ≥ 2` functoriality engine `thetaGeTwoFunctorialitySquare_j`
(`dual-5-2-2-3-1-2`).  The engine already lives in
`CFT/Duality/OneFunctorialitySquares.lean` as
`ThetaResolutionVerticalsOne.thetaOneFunctorialitySquare_j` (`dual-5-3-1-1-3-1-2`,
built from the both-positive profinite-cup functoriality
`profiniteEvalCupBothPos_functoriality`, `prop:profinite-cup-compat`(ii)).  This
module **consumes** that engine (it does not inline it), with only the glue
identifications:

* `g₁ = ladderMapGrhoBoundary V.ρ p` unfolds to the engine's discrete degree-1 dual
  `ladderMapGrhoOnePrimaryDisc V.ρ 1 p` (both are the `ℚ/ℤ`-dual of the `p`-part of
  `ρ_* : Ĥ¹(G,R) → Ĥ¹(G,F)`; `tateProfiniteMapDisc = tateProfiniteMap` as the
  `TateDisc.equiv` identifications are `AddEquiv.refl`);
* `f₁ = ladderMapF1Pos S p 2 = (S.mapj 1)(p)` matches the engine's upper map
  `(Hom ρ)_*(p) = (tateProfiniteMap … ((pre V.ρ).app C) 1)(p)` via
  `hSj` (`S.mapj = tateLESMapj = tateProfiniteMap`), exactly as `ladderSquareJPos`
  glues to its engine.

Faithful to `blueprint.tex` `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ThetaResolutionVerticalsOne

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsOne C fmC hCd p A F R)

open MonoidalCategory in
/-- **`j`-rung functoriality square `sq₁` of the `i = 2` boundary five-lemma ladder**
(`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); `dual-5-2-2-5-3-1`).

At `i = 2` the upper-left ladder corners degenerate to the discrete degree-1
(`i = 1` Tate) regime, so `sq₁` is a genuinely new degree-1 functoriality square
(not a `Vi` reuse): the discrete degree-1 outer verticals `θ₁ = thetaOnePrimaryMap F`
and `θ₂ = thetaOnePrimaryMap R` intertwine the boundary lower rung
`g₁ = ladderMapGrhoBoundary V.ρ p` with the upper map
`f₁ = ladderMapF1Pos S p 2` (`= (S.mapj 1)(p) = (tateProfiniteMap … ((pre V.ρ).app C) 1)(p)`
once `hSj : S.j = (pre V.ρ).app C`):

    ladderMapGrhoBoundary V.ρ p (thetaOnePrimaryMap F C fmC hCd p x)
      = thetaOnePrimaryMap R C fmC hCd p (ladderMapF1Pos S p 2 x).

Reduces (like the `i ≥ 3` `ladderSquareJPos`) to the degree-1 functoriality engine
`thetaOneFunctorialitySquare_j` (`dual-5-3-1-1-3-1-2`,
`CFT/Duality/OneFunctorialitySquares.lean`) — the degree-1 analog of
`thetaGeTwoFunctorialitySquare_j` — after the `hSj` identification of `f₁` and the
unfolding of `g₁` to the engine's discrete dual `ladderMapGrhoOnePrimaryDisc`.  The
eval cups of `F`/`R` at the seam bidegree `(1, 1)` are carried as hypotheses exactly
as in `prop:profinite-cup-compat`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary j-rung square sq₁)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem ladderSquareJBoundary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (cupF : tateProfinite (homRep F C) 1 ⊗ tateProfinite F 1 ⟶ tateProfinite C (1 + 1))
    (cupR : tateProfinite (homRep R C) 1 ⊗ tateProfinite R 1 ⟶ tateProfinite C (1 + 1))
    (hcupF : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep F C) F C
        (groupCohomology.evalPairing F C) 1 1 cupF)
    (hcupR : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep R C) R C
        (groupCohomology.evalPairing R C) 1 1 cupR)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) 1) p)) :
    ladderMapGrhoBoundary V.ρ p (thetaOnePrimaryMap F C fmC hCd p x)
      = thetaOnePrimaryMap R C fmC hCd p (ladderMapF1Pos S p 2 x) := by
  -- Identify the extracted upper map `f₁ = (S.mapj (2-1))(p)` with the engine's
  -- `(Hom ρ)_*(p) = (tateProfiniteMap … ((pre V.ρ).app C) (2-1))(p)` via
  -- `hSj : S.j = (pre V.ρ).app C` (`S.mapj = tateLESMapj = tateProfiniteMap`).
  have hf1 : ladderMapF1Pos S p 2 x
      = primaryComponentMap (tateProfiniteMap (homRep F C) (homRep R C)
          ((MonoidalClosed.pre V.ρ).app C) (2 - 1)).hom.toAddMonoidHom p x := by
    rw [ladderMapF1Pos, LevelCompactSES.mapj, tateLESMapj, hSj]
  rw [hf1]
  -- Unfold `g₁ = ladderMapGrhoBoundary` to the engine's discrete degree-1 dual
  -- `ladderMapGrhoOnePrimaryDisc` (same map: `tateProfiniteMapDisc = tateProfiniteMap`).
  have hg : ladderMapGrhoBoundary V.ρ p (thetaOnePrimaryMap F C fmC hCd p x)
      = ladderMapGrhoOnePrimaryDisc V.ρ 1 p (thetaOnePrimaryMap F C fmC hCd p x) := by
    apply ContinuousAddMonoidHom.ext
    intro z
    -- `tateProfiniteMapDisc = tateProfiniteMap` since the `TateDisc.equiv` retypes
    -- are `AddEquiv.refl`.
    have hmap : tateProfiniteMapDisc V.ρ
        = (tateProfiniteMap R F V.ρ 1).hom.toAddMonoidHom :=
      AddMonoidHom.ext fun y => by
        rw [tateProfiniteMapDisc, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom, TateDisc.equiv_apply,
          AddEquiv.symm_apply_eq, TateDisc.equiv_apply]
    rw [ladderMapGrhoBoundary_apply_apply, ladderMapGrhoOnePrimaryDisc_apply, hmap]
  rw [hg]
  -- Consume the degree-1 functoriality engine (`dual-5-3-1-1-3-1-2`).
  exact V.thetaOneFunctorialitySquare_j cupF cupR hcupF hcupR x

end ThetaResolutionVerticalsOne

end TateCohomology
