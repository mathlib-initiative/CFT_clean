/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.OneFunctorialitySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimarySquares


/-!
# The `i = 1` seam `p`-primary functoriality squares (`dual-5-3-1-1-3-2`)

Task `dual-5-3-1-1-3-2`.  Seam (`i = 1`), `p`-primary analogs of `ladderSquareJ` /
`ladderSquareIota` (`CFT/Duality/GeneralBijectivityLadder.lean`) and the pos
functoriality squares `ladderSquareJPos`/`ladderSquareIotaPos`
(`CFT/Duality/GeneralBijectivityPosPrimarySquares.lean`, `dual-5-2-2-3-2`), for the
`i = 1` five-lemma ladder of `thetaOnePrimaryMap`.

The five columns of the seam five lemma

```
 Θ⁰(F) → Θ⁰(R) → Θ¹(A) → Θ¹(F) → Θ¹(R)
```

straddle the seam `Ĥ⁰ → Ĥ¹`, so the same-degree (functoriality, non-connecting)
rungs live at two regimes.  This module supplies all three of them:

This module supplies all three same-degree rungs.
The seam **degree-`0`** `ρ`/`j`-rung `sq₁` (`ladderSquareJZeroOne`, `Θ⁰(F) → Θ⁰(R)`,
`f₁ = ladderMapF1One S p …`, `θ = ladderThetaFZero`/`ladderThetaRZero`, `g =
ladderMapGrhoOnePrimaryDisc V.ρ (2 - 0) p`) reduces to the `i ≤ 0` `p`-primary
square `ladderSquareJNonposPrimary`, instantiated at `i = 0` over the forgetful
bundle `toNonposPrimaryZero` (task `dual-5-3-1-1-3-2-1`; the `AddCommGroup`
instance obstruction on `ladderMapF1One` was cleared by `dual-5-3-1-1-3-2-2`).

* **`ladderSquareIotaOne`** — the **degree-`1`** `π`/`ι`-rung `Θ¹(A) → Θ¹(F)`
  (`sq₃`): `g₃ (θ(A)(p) x) = θ(F)(p) (f₃ x)` with `f₃ = ladderMapF3One S p`, `θ(A)`
  the degree-`1` middle vertical `ladderThetaAOne` (`= thetaOnePrimaryMap A C …`),
  `θ(F) = thetaOnePrimaryMap F C …`, and `g₃ = ladderMapGpiOnePrimaryDisc V.π 1 p`.
* **`ladderSquareJOne`** — the **degree-`1`** `ρ`/`j`-rung `Θ¹(F) → Θ¹(R)` (`sq₄`):
  `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)` with `f₄ = ladderMapF4One S p`, the flanking
  degree-`1` corners `thetaOnePrimaryMap F/R C …`, and `g₄ =
  ladderMapGrhoOnePrimaryDisc V.ρ 1 p`.

## The degree-0 lower dual is the discrete regime (`ladderMapGrhoOnePrimaryDisc`)

The deferred seam degree-`0` rung `Θ⁰(F) → Θ⁰(R)` has *source* `Ĥ⁰(G,Hom(-,C))`
profinite (hence the `p`-part is the profinite `p`-Sylow comap subgroup, so `f₁`
lives on `p`-Sylow comaps), but its *target* is `Ĥ^{2-0} = Ĥ²(G,-)`, which is
discrete torsion — so the lower functoriality dual acts on the discrete
`primaryComponent` characters and is `ladderMapGrhoOnePrimaryDisc … (2 - 0)`,
**not** the profinite-target dual `ladderMapGrhoOnePrimaryProf` (which lives at
target degree `≤ 0`, i.e. cohomological degree `≥ 2`, absent from this five-lemma
diagram).  This is the same discrete lower dual `ladderMapGrhoNonposPrimary …
(2 - i)` that the `i ≤ 0` squares use.

## Proofs

The two degree-`1` squares consume the seam functoriality engine
`thetaOneFunctorialitySquare_j`/`_iota` (`OneFunctorialitySquares.lean`,
`dual-5-3-1-1-3-1`) — its both-positive eval cups are supplied internally via the
seam-regime existence `ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos`
(exactly as `ladderSquareJ` discharges them via `exists_evalCup_ladderColumn`) —
after the `hSj`/`hSi` identification of the extracted upper maps
`ladderMapF4One = (S.mapj 1)(p)` / `ladderMapF3One = (S.mapι 1)(p)` with the
engine's `(Hom ρ/π)_*(p) = (tateProfiniteMap ((pre ρ/π).app C) 1)(p)`, exactly the
reduction pattern of `ladderSquareJPos`/`ladderSquareIotaPos`.  The degree-`0`
square reduces to the `i ≤ 0` `p`-primary `ladderSquareJNonposPrimary`, whose own
engine already carries the cup–functoriality content.  The engines are **consumed**,
`profiniteCupSwapped_graded_comm`/`profiniteEvalCupBothPos_functoriality` are not
inlined.

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (`i = 1` seam
functoriality squares); `prop:profinite-cup-compat`(ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ThetaResolutionVerticalsOne

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsOne C fmC hCd p A F R)

/-! ### The degree-`1` functoriality squares `sq₃`, `sq₄` -/

-- NOTE (`dual-5-3-1-1-3-2-1`): the seam **degree-`0`** `ρ`/`j`-rung `sq₁`
-- (`ladderSquareJZeroOne`, `Θ⁰(F) → Θ⁰(R)`) is stated and proved below, by
-- forgetting the seam bundle's degree-`0` fields to a
-- `ThetaResolutionVerticalsNonposPrimary` at `i = 0` (`toNonposPrimaryZero`) and
-- invoking `ladderSquareJNonposPrimary`.  The `AddCommGroup` instance
-- over-constraint on `ladderMapF1One`'s `eSrc` parameters that once blocked this
-- was cleared by the prerequisite fix task `dual-5-3-1-1-3-2-2`.

open MonoidalCategory in
/-- **Degree-`1` `ι`-rung functoriality square of the seam `p`-primary five-lemma
ladder** (`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the
non-connecting rung `Θ¹(A) → Θ¹(F)` at the seam degree-`1` discrete
`primaryComponent` node, `sq₃`): `g₃ (θ(A)(p) x) = θ(F)(p) (f₃ x)`, i.e.

    ladderMapGpiOnePrimaryDisc V.π 1 p (ladderThetaAOne V x)
      = thetaOnePrimaryMap F C fmC hCd p (ladderMapF3One S p x),

once `hSi : S.i = (pre V.π).app C`, with `f₃ = ladderMapF3One S p` (`= (S.mapι 1)(p)
= (tateProfiniteMap ((pre π).app C) 1)(p)`), `θ(A)(p) = ladderThetaAOne V`
(`= thetaOnePrimaryMap A C …`), `θ(F)(p) = thetaOnePrimaryMap F C …`, and `g₃ =
ladderMapGpiOnePrimaryDisc V.π 1 p`.

Seam analog of `TateCohomology.ladderSquareIota`; reduces (like it) to the seam
functoriality engine `thetaOneFunctorialitySquare_iota` (`dual-5-3-1-1-3-1`) after
the `hSi` identification of `ladderMapF3One`, its both-positive eval cups supplied
by `exists_isProfiniteEvalCupPairingBothPos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam degree-1 ι-rung sq₃; prop:profinite-cup-compat)
theorem ladderSquareIotaOne
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSi : S.i = (MonoidalClosed.pre V.π).app C)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)) :
    ladderMapGpiOnePrimaryDisc V.π 1 p (thetaOnePrimaryMap A C fmC hCd p x)
      = thetaOnePrimaryMap F C fmC hCd p (ladderMapF3One S p x) := by
  obtain ⟨cupA, hcupA⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 (by norm_num) (by norm_num)
  obtain ⟨cupF, hcupF⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep F C) F C (groupCohomology.evalPairing F C) 1 1 (by norm_num) (by norm_num)
  -- Identify the extracted upper map `f₃ = (S.mapι 1)(p)` with the engine's
  -- `(Hom π)_*(p) = (tateProfiniteMap ((pre π).app C) 1)(p)` via `hSi`.
  have hf3 : ladderMapF3One S p x
      = primaryComponentMap (tateProfiniteMap (homRep A C) (homRep F C)
          ((MonoidalClosed.pre V.π).app C) 1).hom.toAddMonoidHom p x := by
    rw [ladderMapF3One, ladderMapF3Pos, LevelCompactSES.mapι, tateLESMapι, hSi]
  rw [hf3]
  exact thetaOneFunctorialitySquare_iota V cupA cupF hcupA hcupF x

open MonoidalCategory in
/-- **Degree-`1` `j`-rung functoriality square of the seam `p`-primary five-lemma
ladder** (`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the
non-connecting rung `Θ¹(F) → Θ¹(R)` at the seam degree-`1` discrete
`primaryComponent` node, `sq₄`): `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)`, i.e.

    ladderMapGrhoOnePrimaryDisc V.ρ 1 p (thetaOnePrimaryMap F C fmC hCd p u)
      = thetaOnePrimaryMap R C fmC hCd p (ladderMapF4One S p u),

once `hSj : S.j = (pre V.ρ).app C`, with `f₄ = ladderMapF4One S p` (`= (S.mapj 1)(p)
= (tateProfiniteMap ((pre ρ).app C) 1)(p)`), the flanking degree-`1` corners
`thetaOnePrimaryMap F/R C …`, and `g₄ = ladderMapGrhoOnePrimaryDisc V.ρ 1 p`.

Seam analog of `TateCohomology.ladderSquareJ`; reduces (like it) to the seam
functoriality engine `thetaOneFunctorialitySquare_j` (`dual-5-3-1-1-3-1`) after the
`hSj` identification of `ladderMapF4One`, its both-positive eval cups supplied by
`exists_isProfiniteEvalCupPairingBothPos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam degree-1 j-rung sq₄; prop:profinite-cup-compat)
theorem ladderSquareJOne
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) 1) p)) :
    ladderMapGrhoOnePrimaryDisc V.ρ 1 p (thetaOnePrimaryMap F C fmC hCd p u)
      = thetaOnePrimaryMap R C fmC hCd p (ladderMapF4One S p u) := by
  obtain ⟨cupF, hcupF⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep F C) F C (groupCohomology.evalPairing F C) 1 1 (by norm_num) (by norm_num)
  obtain ⟨cupR, hcupR⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep R C) R C (groupCohomology.evalPairing R C) 1 1 (by norm_num) (by norm_num)
  -- Identify the extracted upper map `f₄ = (S.mapj 1)(p)` with the engine's
  -- `(Hom ρ)_*(p) = (tateProfiniteMap ((pre ρ).app C) 1)(p)` via `hSj`.
  have hf4 : ladderMapF4One S p u
      = primaryComponentMap (tateProfiniteMap (homRep F C) (homRep R C)
          ((MonoidalClosed.pre V.ρ).app C) 1).hom.toAddMonoidHom p u := by
    rw [ladderMapF4One, ladderMapF4Pos, LevelCompactSES.mapj, tateLESMapj, hSj]
  rw [hf4]
  exact thetaOneFunctorialitySquare_j V cupF cupR hcupF hcupR u

/-! ### The seam degree-`0` `ρ`/`j`-rung functoriality square `sq₁` -/

/-- **Forgetful bundle to the `i ≤ 0` `p`-primary verticals at `i = 0`**
(`dual:abstract`(ii) Step 3, seam degree-`0` regime): carry the seam bundle's
degree-`0` fields (`hAd/hFd/hRd`, `ρ/π/hρπ/hSE`, `hlcA/F/R`, the degree-`0`
SOURCE incarnations `eSrc0A/F/R` and their cone-leg laws) into a
`ThetaResolutionVerticalsNonposPrimary` at `i = 0`.  Every field transfers
unchanged — the two structures share the same degree-`0` `i ≤ 0`-regime data —
so the seam degree-`0` verticals `ladderThetaFZero`/`ladderThetaRZero` are
*definitionally* this bundle's `ladderThetaFNonposPrimary`/`…RNonposPrimary`
(both `thetaLeZeroPrimaryMap … 0 (le_refl 0) …`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam degree-0 forgetful bundle, i ≤ 0 at i = 0)
@[implicit_reducible]
noncomputable def toNonposPrimaryZero :
    ThetaResolutionVerticalsNonposPrimary C fmC hCd p 0 (le_refl 0) A F R where
  hAd := V.hAd
  hFd := V.hFd
  hRd := V.hRd
  ρ := V.ρ
  π := V.π
  hρπ := V.hρπ
  hSE := V.hSE
  hlcA := V.hlcA
  hlcF := V.hlcF
  hlcR := V.hlcR
  eSrcA := V.eSrc0A
  hSrcπA := V.hSrc0πA
  eSrcF := V.eSrc0F
  hSrcπF := V.hSrc0πF
  eSrcR := V.eSrc0R
  hSrcπR := V.hSrc0πR

omit [TotallyDisconnectedSpace G] in
/-- The discrete `i = 1`-seam lower map `ladderMapGrhoOnePrimaryDisc` *is* the `i ≤ 0`
`p`-primary lower map `ladderMapGrhoNonposPrimary` (both are `compLeft QModZd` of the
`p`-primary restriction of `ρ_*`). Definitional; the bridge consumers rewrite with. -/
theorem ladderMapGrhoOnePrimaryDisc_eq_ladderMapGrhoNonposPrimary {R F : Rep ℤ G}
    (ρ : R ⟶ F) (n : ℤ) (p : ℕ) :
    ladderMapGrhoOnePrimaryDisc ρ n p = ladderMapGrhoNonposPrimary ρ n p := rfl

/-- The seam degree-`0` vertical `ladderThetaFZero` *is* the `i ≤ 0` `p`-primary
vertical `ladderThetaFNonposPrimary` of the forgetful bundle `V.toNonposPrimaryZero`
(both `thetaLeZeroPrimaryMap F C … 0 (le_refl 0) V.hlcF V.eSrc0F`). Definitional; the
bridge consumers rewrite with. -/
theorem ladderThetaFZero_eq_ladderThetaFNonposPrimary :
    V.ladderThetaFZero = V.toNonposPrimaryZero.ladderThetaFNonposPrimary := rfl

/-- The seam degree-`0` vertical `ladderThetaRZero` *is* the `i ≤ 0` `p`-primary
vertical `ladderThetaRNonposPrimary` of the forgetful bundle `V.toNonposPrimaryZero`.
Definitional; the bridge consumers rewrite with. -/
theorem ladderThetaRZero_eq_ladderThetaRNonposPrimary :
    V.ladderThetaRZero = V.toNonposPrimaryZero.ladderThetaRNonposPrimary := rfl

open MonoidalCategory in
/-- **Degree-`0` `j`-rung functoriality square of the seam `p`-primary five-lemma
ladder** (`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the
non-connecting rung `Θ⁰(F) → Θ⁰(R)` at the seam degree-`0` `i ≤ 0` node, `sq₁`):
`g₁ (θ(F)(p) u) = θ(R)(p) (f₁ u)`, i.e.

    ladderMapGrhoOnePrimaryDisc V.ρ (2 - 0) p (V.ladderThetaFZero u)
      = V.ladderThetaRZero (ladderMapF1One S p V.eSrc0F V.eSrc0R u),

once `hSj : S.j = (pre V.ρ).app C`, with `f₁ = ladderMapF1One S p V.eSrc0F
V.eSrc0R` (`= (S.mapj 0)(p)` on the profinite `p`-Sylow comaps), the flanking
degree-`0` corners `ladderThetaFZero`/`ladderThetaRZero`, and the *discrete*
lower dual `g₁ = ladderMapGrhoOnePrimaryDisc V.ρ (2 - 0) p` (target degree
`2 - 0 = 2`, discrete torsion `Ĥ²`, so its `p`-part is `primaryComponent` and the
dual acts on discrete characters — exactly the `i ≤ 0` regime).

Reduces to the `i ≤ 0` `p`-primary square `ladderSquareJNonposPrimary` at `i = 0`
over the forgetful bundle `V.toNonposPrimaryZero`: `ladderThetaFZero`/`RZero` and
`ladderMapGrhoOnePrimaryDisc … (2 - 0)` are definitionally the `NonposPrimary`
verticals and `ladderMapGrhoNonposPrimary … (2 - 0)`, and `ladderMapF1One` is
`ladderMapF4NonposPrimary … 0` up to `AddMonoidHom.comp` re-association
(identified by `Subtype.ext`).  The cup–functoriality content is carried by the
`ladderSquareJNonposPrimary` engine (consumed, not inlined). -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam degree-0 j-rung sq₁)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem ladderSquareJZeroOne
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep F C) 0)).comap
        V.eSrc0F.toAddMonoidHom)) :
    ladderMapGrhoOnePrimaryDisc V.ρ (2 - 0) p (V.ladderThetaFZero u)
      = V.ladderThetaRZero (ladderMapF1One S p V.eSrc0F V.eSrc0R u) := by
  have hF1 : ladderMapF1One S p V.eSrc0F V.eSrc0R u
      = ladderMapF4NonposPrimary S p 0 (le_refl 0) V.hlcF V.hlcR V.eSrc0F V.eSrc0R u := by
    apply Subtype.ext
    rw [ladderMapF1One_coe, ladderMapF4NonposPrimary_coe, LinearMap.toAddMonoidHom_coe]
  rw [hF1, ladderMapGrhoOnePrimaryDisc_eq_ladderMapGrhoNonposPrimary,
    ladderThetaFZero_eq_ladderThetaFNonposPrimary, ladderThetaRZero_eq_ladderThetaRNonposPrimary]
  exact ThetaResolutionVerticalsNonposPrimary.ladderSquareJNonposPrimary
    V.toNonposPrimaryZero S hSj u

end ThetaResolutionVerticalsOne

end TateCohomology
