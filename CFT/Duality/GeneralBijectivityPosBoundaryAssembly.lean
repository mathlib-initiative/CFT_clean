/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityPosReduction
import CFT.Duality.GeneralBijectivityPosDualSES
import CFT.Duality.GeneralBijectivityPosPrimarySquares
import CFT.Duality.GeneralBijectivityPosBoundaryRows
import CFT.Duality.GeneralBijectivityPosBoundaryDeltaSquare
import CFT.Duality.GeneralBijectivityPosBoundarySquares
import CFT.Duality.PrimaryComponentOneIso
import CFT.Duality.GeneralBijectivityOnePrimaryAssembly
import CFT.Duality.TopologicalPairingSeamBridge
import CFT.ClassFormations.TateLESFiveLemmaPackage
import CFT.Duality.FreePresentation
import CFT.Duality.ProfiniteAssembly
import CFT.Duality.GeneralBijectivityLadder
import CFT.Duality.DualPreContinuity
import CFT.ProfiniteCup.UNSurjHypProvider

/-!
# General branch, `i = 2` boundary, `p`-primary: bijectivity of `θ₂(p)`
(`dual-5-2-2-5-4`)

Blueprint `\label{dual:abstract}` part (ii) / `\label{dual:ii-content}`, **general
case**, `i = 2` boundary (blueprint Step 3), `p`-primary component.  This module
houses the **`i = 2` boundary assembly** `thetaGeTwoPrimaryMap_bijective_boundaryTwo`
that discharges the `i = 2` branch of `thetaGeTwoPrimaryMap_bijective`
(`CFT/Duality/GeneralBijectivityPos.lean`).

## Why a separate module and a separate lemma

The `i ≥ 3` branch of `thetaGeTwoPrimaryMap_bijective` reuses the raised-degree
`Vim1` incarnation bundle and the general `p`-primary ladder pieces
(`GeneralBijectivityPosPrimary*.lean`).  At the `i = 2` boundary the upper-left
ladder corners degenerate to the **discrete degree-1** (`i = 1` Tate) regime, so
`sq₁` and the lower rows/rung use the degenerate-corner boundary machinery of
`dual-5-2-2-5-1/2/3` instead: `ladderMapGrhoBoundary`/`ladderMapG2Boundary`
(`GeneralBijectivityPosBoundary.lean`), `exactL₂/₃Boundary`
(`GeneralBijectivityPosBoundaryRows.lean`), `ladderSquare2Boundary`
(`GeneralBijectivityPosBoundaryDeltaSquare.lean`), and
`ThetaResolutionVerticalsOne.ladderSquareJBoundary`
(`GeneralBijectivityPosBoundarySquares.lean`).  Keeping the boundary assembly in
its own lemma keeps `GeneralBijectivityPos.lean` under the elaboration budget and
isolates the (heavy) `ThetaResolutionVerticalsOne` bundle construction.

## Proof engine (`i = 2`)

Mirror the opening reduction of the `i ≥ 3` branch (identical for all `2 ≤ i`):
`thetaGeTwoPrimaryMap_bijective_of_quotient` reduces to the `p`-power-torsion
quotient `A' = A ⧸ T_{p'}`, `exists_profiniteFreePresentation` gives a `ℤ`-free
presentation `0 → R → F → A' → 0`, and `dualLevelCompactSES` builds the dual
level-compact Tate LES upper row.  Then instantiate
`CFT.ClassFormations.FiveLemmaLadder` with the **`i = 2` boundary** ladder pieces
(upper maps `ladderMapF1..F4Pos` reused, valid at `i = 2`; lower boundary rung
`ladderMapG2Boundary`; the discrete degree-1 outer verticals `θ₁/θ₂ =
thetaOnePrimaryMap F/R` and the degree-2 middle/right verticals `Vi.ladderThetaA/F/RPos`;
rows from `dual-5-2-2-5-2`, squares from `dual-5-2-2-5-3`).  Its `middle_bijective`
is definitionally `thetaGeTwoPrimaryMap A' C … 2 …`, feeding the reduction's `hquot`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Algebraic bijectivity of the restricted map `θ₂(p)`, `i = 2` boundary**
(`dual-5-2-2-5-4`, blueprint Step 3).  The `i = 2` boundary case of
`thetaGeTwoPrimaryMap_bijective`: the compact-abelian five lemma over the degenerate
`i = 2` boundary window of the (Pontryagin-dualised) Tate ladder, whose upper-left
corners are the discrete degree-1 `p`-primary components.  The middle vertical of
the ladder is definitionally `thetaGeTwoPrimaryMap A' C … 2 …`, so its
`middle_bijective` feeds the general-`A → A ⧸ T_{p'}` reduction
`thetaGeTwoPrimaryMap_bijective_of_quotient`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (algebraic θ₂(p) bijective, i = 2)
theorem thetaGeTwoPrimaryMap_bijective_boundaryTwo (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C)
    (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (hi : (2 : ℤ) ≤ 2) (hj : (2 - 2 : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - 2) hj) ≃+ ↥(tateProfinite A (2 - 2)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - 2) hj)),
        (tateProfiniteπ A (2 - 2) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - 2) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p 2 hi hj eTgt hTgtπ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  -- Opening move (identical for all `2 ≤ i`): reduce the general `A` to
  -- `A' = A ⧸ T_{p'}` (`p`-power torsion), whose dual sequence is short exact.
  set A' := quotientByPrimeToPTorsion p hp A with hA'def
  have hA' : IsDiscrete A' := isDiscrete_quotientByPrimeToPTorsion p hp A hA
  refine thetaGeTwoPrimaryMap_bijective_of_quotient A C hA fmC hCd hC hdiv p hp hpG hCp
    2 hi hj eTgt hTgtπ
    (tateProfiniteTransportGrp A' (2 - 2) hj).addEquiv
    (tateProfiniteTransportGrp A' (2 - 2) hj).π_apply ?_
  -- Step 1: a `ℤ`-free presentation `0 → R → F → A' → 0`.
  obtain ⟨P⟩ := exists_profiniteFreePresentation A' hA'
  haveI : Module.Finite ℤ P.sa.X₂ := by convert P.finF using 2 <;> exact Subsingleton.elim _ _
  haveI : Module.Free ℤ P.sa.X₂ := by convert P.freeF using 2 <;> exact Subsingleton.elim _ _
  haveI : Module.Finite ℤ P.sa.X₁ := by convert P.finR using 2 <;> exact Subsingleton.elim _ _
  haveI : Module.Free ℤ P.sa.X₁ := by convert P.freeR using 2 <;> exact Subsingleton.elim _ _
  have i1 : @Module.Finite ℤ (↑P.sa.X₁) Int.instSemiring P.sa.X₁.hV1.toAddCommMonoid
      P.sa.X₁.hV2 := by convert P.finR using 2 <;> exact Subsingleton.elim _ _
  have i2 : @Module.Free ℤ (↑P.sa.X₁) Int.instSemiring P.sa.X₁.hV1.toAddCommMonoid
      P.sa.X₁.hV2 := by convert P.freeR using 2 <;> exact Subsingleton.elim _ _
  have i3 : @Module.Finite ℤ (↑P.sa.X₂) Int.instSemiring P.sa.X₂.hV1.toAddCommMonoid
      P.sa.X₂.hV2 := by convert P.finF using 2 <;> exact Subsingleton.elim _ _
  have i4 : @Module.Free ℤ (↑P.sa.X₂) Int.instSemiring P.sa.X₂.hV1.toAddCommMonoid
      P.sa.X₂.hV2 := by convert P.freeF using 2 <;> exact Subsingleton.elim _ _
  -- The casted presentation `SA : 0 → R → F → A' → 0`.
  set πA : P.sa.X₂ ⟶ A' := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
  have hρπA : P.sa.f ≫ πA = 0 := by
    rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
  have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
    have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp) (by simp [hπAdef])
    exact ShortComplex.shortExact_of_iso e P.hse
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk P.sa.f πA hρπA with hSAdef
  haveI : Module.Finite ℤ SA.X₁.V := P.finR
  haveI : Module.Free ℤ SA.X₁.V := P.freeR
  haveI : Module.Finite ℤ SA.X₂.V := P.finF
  haveI : Module.Free ℤ SA.X₂.V := P.freeF
  haveI : Module.Finite ℤ SA.X₃.V := (inferInstance : Module.Finite ℤ A'.V)
  haveI : @Module.Finite ℤ (↑SA.X₃) Int.instSemiring SA.X₃.hV1.toAddCommMonoid
      SA.X₃.hV2 :=
    moduleFinite_of_addGroupFG SA.X₃.hV2
      (addGroupFG_of_moduleFinite (instModuleFiniteQuotientByPrimeToPTorsion p hp A))
  -- **Global dual short exactness** (`dual-5-2-2-4-4`).
  have hApp : primeToPTorsion p hp SA.X₃ = ⊥ :=
    primeToPTorsion_quotientByPrimeToPTorsion_eq_bot p hp A
  have hSD : (Cup.dualSC SA C).ShortExact :=
    dualSC_shortExact_of_pDivisible SA hSEA C p hp hCp hApp
  have hUN' := @CFT.ProfiniteCup.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
      i1 i2 i3 i4 ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv P.U₀
      (fun m g => P.hfixF m g.1 g.2) (fun m g => P.hfixR m g.1 g.2)
  have hSD' : Cup.DualLeftExact SA C := Cup.dualLeftExact_of_shortExact_source hSEA C
  -- **Upper row** (`cf:tate-les-lc`(iii)): the level-compact Tate LES of the dual
  -- sequence, bundled via `dualLevelCompactSES`.
  let hSES : CFT.ClassFormations.LevelCompactSES
      (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ :=
    dualLevelCompactSES SA C hSD'
      (homRepLevelCompact SA.X₃ C P.hAd hC)
      (homRepLevelCompact SA.X₂ C P.hFd hC)
      (homRepLevelCompact SA.X₁ C P.hRd hC)
      (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
      (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
      hUN'
  have hSEdS : (ShortComplex.mk hSES.i hSES.j hSES.hij).ShortExact := hSD
  -- The degree-`2` incarnation bundle `Vi`.  Its `A'`-corner uses the reduction's
  -- transport, so the middle vertical `Vi.ladderThetaAPos` is definitionally the
  -- `hquot` goal.
  let Vi : ThetaResolutionVerticalsPos C fmC hCd p 2 hi hj A' P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      eTgtA := (tateProfiniteTransportGrp A' (2 - 2) hj).addEquiv
      hTgtπA := (tateProfiniteTransportGrp A' (2 - 2) hj).π_apply
      eTgtF := (tateProfiniteTransportGrp P.sa.X₂ (2 - 2) hj).addEquiv
      hTgtπF := (tateProfiniteTransportGrp P.sa.X₂ (2 - 2) hj).π_apply
      eTgtR := (tateProfiniteTransportGrp P.sa.X₁ (2 - 2) hj).addEquiv
      hTgtπR := (tateProfiniteTransportGrp P.sa.X₁ (2 - 2) hj).π_apply }
  -- The degree-1 `θ`-vertical bundle `Vone`, built from the SAME presentation data,
  -- needed to instantiate the boundary functoriality square `sq₁`.
  let Vone : ThetaResolutionVerticalsOne C fmC hCd p A' P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := homRepLevelCompact A' C P.hAd hC
      hlcF := homRepLevelCompact P.sa.X₂ C P.hFd hC
      hlcR := homRepLevelCompact P.sa.X₁ C P.hRd hC
      eSrc0A := (homRepProfiniteTransportGrp A' C (homRepLevelCompact A' C P.hAd hC)
        0 (le_refl 0)).addEquiv
      hSrc0πA := (homRepProfiniteTransportGrp A' C (homRepLevelCompact A' C P.hAd hC)
        0 (le_refl 0)).π_apply
      eSrc0F := (homRepProfiniteTransportGrp P.sa.X₂ C (homRepLevelCompact P.sa.X₂ C P.hFd hC)
        0 (le_refl 0)).addEquiv
      hSrc0πF := (homRepProfiniteTransportGrp P.sa.X₂ C (homRepLevelCompact P.sa.X₂ C P.hFd hC)
        0 (le_refl 0)).π_apply
      eSrc0R := (homRepProfiniteTransportGrp P.sa.X₁ C (homRepLevelCompact P.sa.X₁ C P.hRd hC)
        0 (le_refl 0)).addEquiv
      hSrc0πR := (homRepProfiniteTransportGrp P.sa.X₁ C (homRepLevelCompact P.sa.X₁ C P.hRd hC)
        0 (le_refl 0)).π_apply
      eTgt2A := (tateProfiniteTransportGrp A' (2 - 2) (by norm_num)).addEquiv
      hTgt2πA := (tateProfiniteTransportGrp A' (2 - 2) (by norm_num)).π_apply
      eTgt2F := (tateProfiniteTransportGrp P.sa.X₂ (2 - 2) (by norm_num)).addEquiv
      hTgt2πF := (tateProfiniteTransportGrp P.sa.X₂ (2 - 2) (by norm_num)).π_apply
      eTgt2R := (tateProfiniteTransportGrp P.sa.X₁ (2 - 2) (by norm_num)).addEquiv
      hTgt2πR := (tateProfiniteTransportGrp P.sa.X₁ (2 - 2) (by norm_num)).π_apply
      hp := hp, hpG := hpG, hCp := hCp }
  -- The seam eval cups of `F`/`R` at bidegree `(1, 1)` (`prop:profinite-cup-compat`,
  -- both-positive regime), consumed by `sq₁`.
  obtain ⟨cupF, hcupF⟩ := CFT.ProfiniteCup.exists_isProfiniteEvalCupPairingBothPos
    (homRep P.sa.X₂ C) P.sa.X₂ C (evalPairing P.sa.X₂ C) 1 1 (by norm_num) (by norm_num)
  obtain ⟨cupR, hcupR⟩ := CFT.ProfiniteCup.exists_isProfiniteEvalCupPairingBothPos
    (homRep P.sa.X₁ C) P.sa.X₁ C (evalPairing P.sa.X₁ C) 1 1 (by norm_num) (by norm_num)
  -- **The `i = 2` boundary five-lemma ladder**.
  have hlad : CFT.ClassFormations.FiveLemmaLadder
      (ladderMapF1Pos hSES p 2) (ladderMapF2Pos hSES p hSEdS 2)
      (ladderMapF3Pos hSES p 2) (ladderMapF4Pos hSES p 2)
      (ladderMapGrhoBoundary Vi.ρ p)
      (ladderMapG2Boundary (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE P.U₀
        P.hfixR P.hfixF P.hfixA p hp Vi.eTgtA Vi.hTgtπA)
      Vi.ladderMapGpiPos Vi.ladderMapGrhoPos
      (thetaOnePrimaryMap P.sa.X₂ C fmC hCd p) (thetaOnePrimaryMap P.sa.X₁ C fmC hCd p)
      Vi.ladderThetaAPos Vi.ladderThetaFPos Vi.ladderThetaRPos :=
    { exactU₂ := exactU₂Pos hSES hSEdS p 2 hi
      exactU₃ := exactU₃Pos hSES hSEdS p 2 hi
      exactU₄ := exactU₄Pos hSES hSEdS p 2 hi
      exactL₂ := exactL₂Boundary Vi hp P.U₀ P.hfixR P.hfixF P.hfixA
      exactL₃ := exactL₃Boundary Vi hp P.U₀ P.hfixR P.hfixF P.hfixA
      exactL₄ := exactL₄Pos Vi hp
      sq₁ := fun x =>
        Vone.ladderSquareJBoundary hSES rfl cupF cupR hcupF hcupR x
      sq₂ := fun x =>
        ladderSquare2Boundary SA hSEA C fmC hCd p hp hSD
          P.freeR P.finR P.freeF P.finF inferInstance hC hdiv
          (homRepLevelCompact SA.X₃ C P.hAd hC)
          (homRepLevelCompact SA.X₂ C P.hFd hC)
          (homRepLevelCompact SA.X₁ C P.hRd hC)
          (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
          (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
          hUN' hSES hSEdS rfl rfl P.U₀ P.hfixR P.hfixF P.hfixA Vi x
      sq₃ := fun u => Vi.ladderSquareIotaPos hSES rfl u
      sq₄ := fun u => Vi.ladderSquareJPos hSES rfl u
      bij₁ := thetaOnePrimaryMap_bijective P.sa.X₂ C P.hFd fmC hCd hC hdiv p hp hpG hCp
      bij₂ := thetaOnePrimaryMap_bijective P.sa.X₁ C P.hRd fmC hCd hC hdiv p hp hpG hCp
      bij₄ := Vi.ladderThetaFPos_bijective_primary hp
      bij₅ := Vi.ladderThetaRPos_bijective_primary hp }
  -- The middle vertical `θ₃ = Vi.ladderThetaAPos` is definitionally
  -- `thetaGeTwoPrimaryMap A' C … 2 …`, so the five lemma closes the `hquot` goal.
  exact hlad.middle_bijective

end CFT.Duality
