/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosReduction

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosDualSES

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimarySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundaryDeltaSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundarySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSeamBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreContinuity

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider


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
`ClassFieldTheory.FiveLemmaLadder` with the **`i = 2` boundary** ladder pieces
(upper maps `ladderMapF1..F4Pos` reused, valid at `i = 2`; lower boundary rung
`ladderMapG2Boundary`; the discrete degree-1 outer verticals `θ₁/θ₂ =
thetaOnePrimaryMap F/R` and the degree-2 middle/right verticals `Vi.ladderThetaA/F/RPos`;
rows from `dual-5-2-2-5-2`, squares from `dual-5-2-2-5-3`).  Its `middle_bijective`
is definitionally `thetaGeTwoPrimaryMap A' C … 2 …`, feeding the reduction's `hquot`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The `i = 2` boundary five lemma over a `ℤ`-free resolution** (`dual-5-2-2-5-4`,
blueprint Step 3 after its opening move).  For a short exact `0 → R → F → A → 0` of discrete
modules fixed by one open normal subgroup `U₀`, with `R`, `F` finitely generated and
`ℤ`-free and `A` without prime-to-`p` torsion, the restricted map `θ₂(p)` of `A` (with its
canonical target transport) is bijective: the compact-abelian five lemma over the
degenerate `i = 2` boundary window of the (Pontryagin-dualised) Tate ladder, whose
upper-left corners are the discrete degree-1 `p`-primary components. -/
-- Length (rule 6, > 40 lines): extracted from `thetaGeTwoPrimaryMap_bijective_boundaryTwo`
-- (which keeps only the reduction to `A ⧸ T_{p'}` and the choice of a presentation).  The body
-- is the shared local data — the bundled dual SES `hSES`, the degree-2 and degree-1
-- `θ`-vertical bundles `Vi`/`Vone` (literals that only thread transport isomorphisms) and the
-- seam eval cups — and one structure literal `FiveLemmaLadder` whose fifteen fields are named
-- pieces of `GeneralBijectivityPos{Boundary,Primary}*`; only `sq₂` instantiates a long
-- argument list (`ladderSquare2Boundary`).  The strategy is the blueprint's and is not
-- circular; splitting further would make these locals parameters of every piece, i.e. the
-- same text again.
theorem thetaGeTwoPrimaryMap_bijective_boundaryTwo_of_resolution {A F R : Rep ℤ G}
    [Module.Finite ℤ A]
    (ρ : R ⟶ F) (πA : F ⟶ A) (hρπA : ρ ≫ πA = 0)
    (hSEA : (ShortComplex.mk ρ πA hρπA).ShortExact)
    (finR : Module.Finite ℤ R.V) (freeR : Module.Free ℤ R.V)
    (finF : Module.Finite ℤ F.V) (freeF : Module.Free ℤ F.V)
    (hAd : IsDiscrete A) (hFd : IsDiscrete F) (hRd : IsDiscrete R)
    (U₀ : OpenNormalSubgroup G) (hfixA : IsFixedBy A (U₀ : Subgroup G))
    (hfixF : IsFixedBy F (U₀ : Subgroup G)) (hfixR : IsFixedBy R (U₀ : Subgroup G))
    (C : Rep ℤ G) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (hApp : primeToPTorsion p hp A = ⊥) (hi : (2 : ℤ) ≤ 2) (hj : (2 - 2 : ℤ) ≤ 0) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p 2 hi hj
      (tateProfiniteTransportGrp A (2 - 2) hj).addEquiv
      (tateProfiniteTransportGrp A (2 - 2) hj).π_apply) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk ρ πA hρπA
  -- **Global dual short exactness** (`dual-5-2-2-4-4`).
  have hSD : (groupCohomology.dualSC SA C).ShortExact :=
    dualSC_shortExact_of_pDivisible SA hSEA C p hp hCp hApp
  have hUN' := @ContinuousCohomology.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
      (by convert finR using 2) (by convert freeR using 2) (by convert finF using 2)
      (by convert freeF using 2) ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv U₀
      (fun m g => hfixF m g.val g.property) (fun m g => hfixR m g.val g.property)
  -- **Upper row** (`cf:tate-les-lc`(iii)): the level-compact Tate LES of the dual
  -- sequence, bundled via `dualLevelCompactSES`.
  let hSES : ClassFieldTheory.LevelCompactSES
      (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ :=
    dualLevelCompactSES SA C (groupCohomology.dualLeftExact_of_shortExact_source hSEA C)
      (homRepLevelCompact SA.X₃ C hAd hC)
      (homRepLevelCompact SA.X₂ C hFd hC)
      (homRepLevelCompact SA.X₁ C hRd hC)
      (isContinuousFixedMap_dualSC_f SA C hFd hAd hC)
      (isContinuousFixedMap_dualSC_g SA C hRd hFd hC)
      hUN'
  have hSEdS : (ShortComplex.mk hSES.i hSES.j hSES.hij).ShortExact := hSD
  -- The degree-`2` incarnation bundle `Vi`.  Its `A`-corner uses the canonical
  -- transport, so the middle vertical `Vi.ladderThetaAPos` is definitionally the goal.
  let Vi : ThetaResolutionVerticalsPos C fmC hCd p 2 hi hj A F R :=
    { hAd := hAd, hFd := hFd, hRd := hRd
      ρ := ρ, π := πA, hρπ := hρπA, hSE := hSEA
      eTgtA := (tateProfiniteTransportGrp A (2 - 2) hj).addEquiv
      hTgtπA := (tateProfiniteTransportGrp A (2 - 2) hj).π_apply
      eTgtF := (tateProfiniteTransportGrp F (2 - 2) hj).addEquiv
      hTgtπF := (tateProfiniteTransportGrp F (2 - 2) hj).π_apply
      eTgtR := (tateProfiniteTransportGrp R (2 - 2) hj).addEquiv
      hTgtπR := (tateProfiniteTransportGrp R (2 - 2) hj).π_apply }
  -- The degree-1 `θ`-vertical bundle `Vone`, built from the SAME resolution data,
  -- needed to instantiate the boundary functoriality square `sq₁`.
  let TA := homRepProfiniteTransportGrp A C (homRepLevelCompact A C hAd hC) 0 (le_refl 0)
  let TF := homRepProfiniteTransportGrp F C (homRepLevelCompact F C hFd hC) 0 (le_refl 0)
  let TR := homRepProfiniteTransportGrp R C (homRepLevelCompact R C hRd hC) 0 (le_refl 0)
  let Vone : ThetaResolutionVerticalsOne C fmC hCd p A F R :=
    { hAd := hAd, hFd := hFd, hRd := hRd
      ρ := ρ, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := homRepLevelCompact A C hAd hC
      hlcF := homRepLevelCompact F C hFd hC
      hlcR := homRepLevelCompact R C hRd hC
      eSrc0A := TA.addEquiv
      hSrc0πA := TA.π_apply
      eSrc0F := TF.addEquiv
      hSrc0πF := TF.π_apply
      eSrc0R := TR.addEquiv
      hSrc0πR := TR.π_apply
      eTgt2A := (tateProfiniteTransportGrp A (2 - 2) (by norm_num)).addEquiv
      hTgt2πA := (tateProfiniteTransportGrp A (2 - 2) (by norm_num)).π_apply
      eTgt2F := (tateProfiniteTransportGrp F (2 - 2) (by norm_num)).addEquiv
      hTgt2πF := (tateProfiniteTransportGrp F (2 - 2) (by norm_num)).π_apply
      eTgt2R := (tateProfiniteTransportGrp R (2 - 2) (by norm_num)).addEquiv
      hTgt2πR := (tateProfiniteTransportGrp R (2 - 2) (by norm_num)).π_apply
      hp := hp, hpG := hpG, hCp := hCp }
  -- The seam eval cups of `F`/`R` at bidegree `(1, 1)` (`prop:profinite-cup-compat`,
  -- both-positive regime), consumed by `sq₁`.
  obtain ⟨cupF, hcupF⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep F C) F C (groupCohomology.evalPairing F C) 1 1 (by norm_num) (by norm_num)
  obtain ⟨cupR, hcupR⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep R C) R C (groupCohomology.evalPairing R C) 1 1 (by norm_num) (by norm_num)
  -- **The `i = 2` boundary five-lemma ladder**.
  have hlad : ClassFieldTheory.FiveLemmaLadder
      (ladderMapF1Pos hSES p 2) (ladderMapF2Pos hSES p hSEdS 2)
      (ladderMapF3Pos hSES p 2) (ladderMapF4Pos hSES p 2)
      (ladderMapGrhoBoundary Vi.ρ p)
      (ladderMapG2Boundary (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀
        hfixR hfixF hfixA p hp Vi.eTgtA Vi.hTgtπA)
      Vi.ladderMapGpiPos Vi.ladderMapGrhoPos
      (thetaOnePrimaryMap F C fmC hCd p) (thetaOnePrimaryMap R C fmC hCd p)
      Vi.ladderThetaAPos Vi.ladderThetaFPos Vi.ladderThetaRPos :=
    { exactU₂ := exactU₂Pos hSES hSEdS p 2 hi
      exactU₃ := exactU₃Pos hSES hSEdS p 2 hi
      exactU₄ := exactU₄Pos hSES hSEdS p 2 hi
      exactL₂ := exactL₂Boundary Vi hp U₀ hfixR hfixF hfixA
      exactL₃ := exactL₃Boundary Vi hp U₀ hfixR hfixF hfixA
      exactL₄ := exactL₄Pos Vi hp
      sq₁ := fun x =>
        Vone.ladderSquareJBoundary hSES rfl cupF cupR hcupF hcupR x
      sq₂ := fun x =>
        ladderSquare2Boundary SA hSEA C fmC hCd p hp hSD
          freeR finR freeF finF inferInstance hC hdiv
          (homRepLevelCompact SA.X₃ C hAd hC)
          (homRepLevelCompact SA.X₂ C hFd hC)
          (homRepLevelCompact SA.X₁ C hRd hC)
          (isContinuousFixedMap_dualSC_f SA C hFd hAd hC)
          (isContinuousFixedMap_dualSC_g SA C hRd hFd hC)
          hUN' hSES hSEdS rfl rfl U₀ hfixR hfixF hfixA Vi x
      sq₃ := fun u => Vi.ladderSquareIotaPos hSES rfl u
      sq₄ := fun u => Vi.ladderSquareJPos hSES rfl u
      bij₁ := thetaOnePrimaryMap_bijective F C hFd fmC hCd hC hdiv p hp hpG hCp
      bij₂ := thetaOnePrimaryMap_bijective R C hRd fmC hCd hC hdiv p hp hpG hCp
      bij₄ := Vi.ladderThetaFPos_bijective_primary hp
      bij₅ := Vi.ladderThetaRPos_bijective_primary hp }
  -- The middle vertical `θ₃ = Vi.ladderThetaAPos` is definitionally
  -- `thetaGeTwoPrimaryMap A C … 2 …`, so the five lemma closes the goal.
  exact hlad.middle_bijective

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
  -- Opening move (identical for all `2 ≤ i`): reduce the general `A` to
  -- `A' = A ⧸ T_{p'}` (`p`-power torsion), whose dual sequence is short exact.
  set A' := quotientByPrimeToPTorsion p hp A
  have hA' : IsDiscrete A' := isDiscrete_quotientByPrimeToPTorsion p hp A hA
  refine thetaGeTwoPrimaryMap_bijective_of_quotient A C hA fmC hCd hC hdiv p hp hpG hCp
    2 hi hj eTgt hTgtπ
    (tateProfiniteTransportGrp A' (2 - 2) hj).addEquiv
    (tateProfiniteTransportGrp A' (2 - 2) hj).π_apply ?_
  -- A `ℤ`-free presentation `0 → R → F → A' → 0`, with its quotient map cast onto `A'`.
  obtain ⟨P⟩ := exists_profiniteFreePresentation A' hA'
  set πA : P.sa.X₂ ⟶ A' := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
  have hρπA : P.sa.f ≫ πA = 0 := by
    rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
  have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
    have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp)
        (by rw [eqToIso.hom]; simp [hπAdef])
    exact ShortComplex.shortExact_of_iso e P.hse
  exact thetaGeTwoPrimaryMap_bijective_boundaryTwo_of_resolution P.sa.f πA hρπA hSEA
    P.finR P.freeR P.finF P.freeF P.hAd P.hFd P.hRd P.U₀ P.hfixA P.hfixF P.hfixR
    C fmC hCd hC hdiv p hp hpG hCp (primeToPTorsion_quotientByPrimeToPTorsion_eq_bot p hp A)
    hi hj

end TateCohomology
