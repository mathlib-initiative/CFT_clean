/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimarySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosReduction

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosDualSES

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PosFunctorialitySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualExactRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualFunctionExactRows

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreContinuity

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundaryAssembly


/-!
# General branch, `i ≥ 2`, `p`-primary: bijectivity of `θᵢ(p)` (`dual:abstract` (ii), Step 3)

Blueprint `\label{dual:abstract}` part (ii) / `\label{dual:ii-content}`, **general
case**, `i ≥ 2` (blueprint Step 3), `p`-primary component.  This module houses the
**algebraic bijectivity** of the restricted `p`-primary adjoint pairing map
`thetaGeTwoPrimaryMap` and its topological-isomorphism consumer
`thetaGeTwoPrimary_topological_iso`, both **relocated here from
`CFT/Duality/Abstract.lean`** (task `dual-5-2-2-4`).

## Why here and not in `Abstract`

The five-lemma proof of `thetaGeTwoPrimaryMap_bijective` consumes every named pos
`p`-primary ladder piece (`ThetaResolutionVerticalsPos`, `ladderThetaA/F/RPos`,
`ladderMapF1..F4Pos`, `ladderMapGrho/Gpi/G2Pos`, `exactU₂/₃/₄Pos`,
`exactL₂/₃/₄Pos`, `ladderSquareJ/IotaPos`, `ladderSquare2Pos`), which all live in
`CFT/Duality/GeneralBijectivityPosPrimary*.lean` and `import TateCohomology.Abstract`.
Proving the theorem in `Abstract` would therefore be a cyclic import.  This mirrors
the `i ≤ 0` architecture, where `thetaLeZeroCts_bijective` lives in
`CFT/Duality/GeneralBijectivityNonpos.lean` (downstream of `Abstract`), not in
`Abstract`.  The upstream utilities `compactSpace_tateProfinitePSylowComap`,
`thetaGeTwoPrimaryMap`, and `thetaGeTwoPrimaryMap_apply_apply` remain in `Abstract`.

## Proof engine (`i ≥ 3`; the `i = 2` boundary is `dual-5-2-2-5`)

The `i ≥ 3` branch mirrors the `i ≤ 0` assembly `thetaLeZeroCts_bijective`
(`CFT/Duality/GeneralBijectivityNonpos.lean`): a `ℤ`-free presentation
`0 → R → F → A → 0` (`exists_profiniteFreePresentation`), the two incarnation
bundles `Vi : ThetaResolutionVerticalsPos … i` and `Vim1 : … (i-1)` (needs
`2 ≤ i-1`, i.e. `i ≥ 3`), and the compact-abelian five lemma
`ClassFieldTheory.FiveLemmaLadder` over the `p`-primary Tate ladder of the
swapped profinite pairing.  The middle vertical `ladderThetaAPos` is definitionally
`thetaGeTwoPrimaryMap`, so `hlad.middle_bijective` transfers to the statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The `i ≥ 3` five lemma over a `ℤ`-free resolution** (`dual-5-2-2`, blueprint Step 3 after
its opening move).  For a short exact `0 → R → F → A → 0` of discrete modules fixed by one open
normal subgroup `U₀`, with `R`, `F` finitely generated and `ℤ`-free and `A` without prime-to-`p`
torsion, the restricted map `θᵢ(p)` of `A` (with its canonical target transport) is bijective for
`i ≥ 3`: the compact-abelian five lemma over the `p`-primary Tate ladder of the swapped profinite
pairing, with the degree-`i` and degree-`(i-1)` incarnation bundles. -/
-- Length (rule 6, > 40 lines): extracted from `thetaGeTwoPrimaryMap_bijective` (which keeps only
-- the `i = 2` / `i ≥ 3` split, the reduction to `A ⧸ T_{p'}` and the choice of a presentation),
-- mirroring `thetaGeTwoPrimaryMap_bijective_boundaryTwo_of_resolution`.  The body is the shared
-- local data — the bundled dual SES `hSES`, the degree-`i` and degree-`(i-1)` `θ`-vertical
-- bundles `Vi`/`Vim1` (literals that only thread transport isomorphisms) — and one structure
-- literal `FiveLemmaLadder` whose fifteen fields are named pieces of
-- `GeneralBijectivityPosPrimary*`; only `sq₂` instantiates a long argument list
-- (`ladderSquare2Pos`).  The strategy is the blueprint's and is not circular; splitting further
-- would make these locals parameters of every piece, i.e. the same text again.
theorem thetaGeTwoPrimaryMap_bijective_geThree_of_resolution {A F R : Rep ℤ G}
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
    (p : ℕ) (hp : p.Prime) (hCp : IsPDivisible C p)
    (hApp : primeToPTorsion p hp A = ⊥) (i : ℤ) (hi : 2 ≤ i) (hi3 : 3 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj
      (tateProfiniteTransportGrp A (2 - i) hj).addEquiv
      (tateProfiniteTransportGrp A (2 - i) hj).π_apply) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have : Module.Finite ℤ F := by convert finF using 2
  have : Module.Free ℤ F := by convert freeF using 2
  have : Module.Finite ℤ R := by convert finR using 2
  have : Module.Free ℤ R := by convert freeR using 2
  have finA : Module.Finite ℤ A.V := by convert ‹Module.Finite ℤ A› using 2
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk ρ πA hρπA
  -- **Global dual short exactness** (`dual-5-2-2-4-4`): `A` is `p`-power torsion and `C` is
  -- `p`-divisible, so `Ext¹_ℤ(A,C) = 0` and the dual sequence `groupCohomology.dualSC SA C` is
  -- short exact.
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
  -- The two incarnation bundles `Vi` (degree `i`) and `Vim1` (degree `i-1`, needs
  -- `2 ≤ i-1`, i.e. `i ≥ 3`).  The `A`-corner of `Vi` uses the canonical transport, so the
  -- middle vertical `Vi.ladderThetaAPos` is definitionally the goal.
  have hjm1 : (2 : ℤ) - (i - 1) ≤ 0 := by omega
  have him1 : (2 : ℤ) ≤ i - 1 := by omega
  let Vi : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R :=
    { hAd := hAd, hFd := hFd, hRd := hRd
      ρ := ρ, π := πA, hρπ := hρπA, hSE := hSEA
      eTgtA := (tateProfiniteTransportGrp A (2 - i) hj).addEquiv
      hTgtπA := (tateProfiniteTransportGrp A (2 - i) hj).π_apply
      eTgtF := (tateProfiniteTransportGrp F (2 - i) hj).addEquiv
      hTgtπF := (tateProfiniteTransportGrp F (2 - i) hj).π_apply
      eTgtR := (tateProfiniteTransportGrp R (2 - i) hj).addEquiv
      hTgtπR := (tateProfiniteTransportGrp R (2 - i) hj).π_apply }
  let Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) him1 hjm1 A F R :=
    { hAd := hAd, hFd := hFd, hRd := hRd
      ρ := ρ, π := πA, hρπ := hρπA, hSE := hSEA
      eTgtA := (tateProfiniteTransportGrp A (2 - (i - 1)) hjm1).addEquiv
      hTgtπA := (tateProfiniteTransportGrp A (2 - (i - 1)) hjm1).π_apply
      eTgtF := (tateProfiniteTransportGrp F (2 - (i - 1)) hjm1).addEquiv
      hTgtπF := (tateProfiniteTransportGrp F (2 - (i - 1)) hjm1).π_apply
      eTgtR := (tateProfiniteTransportGrp R (2 - (i - 1)) hjm1).addEquiv
      hTgtπR := (tateProfiniteTransportGrp R (2 - (i - 1)) hjm1).π_apply }
  have hab : (2 : ℤ) - (i - 1) = 3 - i := by ring
  -- **The five-lemma ladder** (`dual:abstract`(ii) Step 3): every field cited by NAME from
  -- the pos declarations (`dual-5-2-2-1/2/3`) and the raised-degree transport (`dual-5-2-2-4-2`).
  have hlad : ClassFieldTheory.FiveLemmaLadder
      (ladderMapF1Pos hSES p i) (ladderMapF2Pos hSES p hSEdS i)
      (ladderMapF3Pos hSES p i) (ladderMapF4Pos hSES p i)
      (Vim1.ladderMapGrhoRaised hab)
      (Vi.ladderMapG2Pos hi3 U₀ hfixR hfixF hfixA
        (eTgtRaised R hab hjm1 Vim1.eTgtR)
        (hTgtRaised R hab hjm1 Vim1.eTgtR Vim1.hTgtπR))
      Vi.ladderMapGpiPos Vi.ladderMapGrhoPos
      ((dualRaisedHom F hab hjm1 p Vim1.eTgtF).comp Vim1.ladderThetaFPos)
      ((dualRaisedHom R hab hjm1 p Vim1.eTgtR).comp Vim1.ladderThetaRPos)
      Vi.ladderThetaAPos Vi.ladderThetaFPos Vi.ladderThetaRPos :=
    { exactU₂ := exactU₂Pos hSES hSEdS p i hi
      exactU₃ := exactU₃Pos hSES hSEdS p i hi
      exactU₄ := exactU₄Pos hSES hSEdS p i hi
      exactL₂ := exactL₂Pos Vi hp hi3 U₀ hfixR hfixF hfixA
        (eTgtRaised R hab hjm1 Vim1.eTgtR)
        (hTgtRaised R hab hjm1 Vim1.eTgtR Vim1.hTgtπR)
        (eTgtRaised F hab hjm1 Vim1.eTgtF)
        (hTgtRaised F hab hjm1 Vim1.eTgtF Vim1.hTgtπF)
      exactL₃ := exactL₃Pos Vi hp hi3 U₀ hfixR hfixF hfixA
        (eTgtRaised R hab hjm1 Vim1.eTgtR)
        (hTgtRaised R hab hjm1 Vim1.eTgtR Vim1.hTgtπR)
      exactL₄ := exactL₄Pos Vi hp
      sq₁ := fun u => (Vim1.ladderMapGrhoRaised_dualRaisedHom hab _).trans
        (congrArg (dualRaisedHom R hab hjm1 p Vim1.eTgtR) (Vim1.ladderSquareJPos hSES rfl u))
      sq₂ := fun u => (congrArg (Vi.ladderMapG2Pos hi3 U₀ hfixR hfixF hfixA
          (eTgtRaised R hab hjm1 Vim1.eTgtR)
          (hTgtRaised R hab hjm1 Vim1.eTgtR Vim1.hTgtπR))
          (dualRaisedHom_apply R hab hjm1 p Vim1.eTgtR (Vim1.ladderThetaRPos u))).trans
        (ladderSquare2Pos SA hSEA C fmC hCd p i hi3 hSD
          freeR finR freeF finF finA hC hdiv
          (homRepLevelCompact SA.X₃ C hAd hC)
          (homRepLevelCompact SA.X₂ C hFd hC)
          (homRepLevelCompact SA.X₁ C hRd hC)
          (isContinuousFixedMap_dualSC_f SA C hFd hAd hC)
          (isContinuousFixedMap_dualSC_g SA C hRd hFd hC)
          hUN' hSES hSEdS rfl rfl U₀ Vi Vim1 hfixR hfixF hfixA rfl u)
      sq₃ := fun u => Vi.ladderSquareIotaPos hSES rfl u
      sq₄ := fun u => Vi.ladderSquareJPos hSES rfl u
      bij₁ := (dualRaisedHom_bijective F hab hjm1 p Vim1.eTgtF).comp
        (Vim1.ladderThetaFPos_bijective_primary hp)
      bij₂ := (dualRaisedHom_bijective R hab hjm1 p Vim1.eTgtR).comp
        (Vim1.ladderThetaRPos_bijective_primary hp)
      bij₄ := Vi.ladderThetaFPos_bijective_primary hp
      bij₅ := Vi.ladderThetaRPos_bijective_primary hp }
  -- The middle vertical `θ₃ = Vi.ladderThetaAPos` is definitionally
  -- `thetaGeTwoPrimaryMap A C … i …`, so the five lemma closes the goal.
  exact hlad.middle_bijective

/-- **Algebraic bijectivity of the restricted map `θᵢ(p)`, `i ≥ 2`** (`dual-5-2-2`,
blueprint Step 3).  The underlying map `thetaGeTwoPrimaryMap` is bijective: the
five-lemma over the (Pontryagin-dualised) unbounded Tate sequence of the free
resolution `0→R→F→A→0`, with the swapped profinite pairing
`cor:profinite-cup-pairing-swapped` transporting the `i ≤ 0` `p`-primary iso to
`i ≥ 2` through the graded-commutativity sign, and the divisible cup–δ compatibilities
`prop:profinite-cup-compat` (v'-α)/(v'-β) under `N_U C` divisible (`hdiv`) and `C`
`p`-divisible (`hCp`).  This is the sole mathematical content deferred by the
`dual-5-2` assembly.

The hypothesis `hC : IsLevelCompact C` is a **faithfulness restoration**: the
blueprint `dual:abstract-hypotheses` assumes `C` is a *level-compact* formation
module, and the five-lemma proof genuinely needs it (the upper row is the
level-compact Tate LES `dualLevelCompactSES` of `Hom(-,C)`, which requires
level-compactness of `Hom(F,C)`/`Hom(R,C)`; the δ-square `ladderSquare2Pos` also
takes it).  It was dropped by the `dual-5-2` scaffold and is re-added here; the
only consumer `thetaGeTwoPrimary_topological_iso` threads it, and no other in-repo
caller exists yet, so the restoration is signature-local. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (algebraic θᵢ(p) bijective, i ≥ 2)
-- Length (rule 6, just over 40 lines, mostly comments): the body is the `i = 2` / `i ≥ 3` split,
-- the reduction to `A ⧸ T_{p'}` and the choice of a presentation; the `i ≥ 3` five lemma is
-- extracted as `thetaGeTwoPrimaryMap_bijective_geThree_of_resolution`.  Not circular.
theorem thetaGeTwoPrimaryMap_bijective (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C)
    (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) := by
  -- The five-lemma ladder machinery of `dual-5-2-2-1/2/3`
  -- (`GeneralBijectivityPosPrimary*.lean`) is stated only for `3 ≤ i` (the raised
  -- `R`-corner lives at degree `3-i ≤ 0`, and the `(i-1)` bundle needs `2 ≤ i-1`).
  -- The `i = 2` boundary uses different degenerate-corner machinery; it is
  -- decomposed into the `dual-5-2-2-5-1/2/3` defs/rows/squares subtree and
  -- assembled by `dual-5-2-2-5-4`.
  rcases (show i = 2 ∨ 3 ≤ i by omega) with _hi2 | hi3
  · -- **`i = 2` boundary branch** (`dual-5-2-2-5-4`): the degenerate boundary
    -- five-lemma window (discrete degree-1 upper-left corners), assembled in
    -- `thetaGeTwoPrimaryMap_bijective_boundaryTwo`
    -- (`GeneralBijectivityPosBoundaryAssembly.lean`).
    subst _hi2
    exact thetaGeTwoPrimaryMap_bijective_boundaryTwo A C hA fmC hCd hC hdiv p hp hpG hCp
      hi hj eTgt hTgtπ
  · -- **`3 ≤ i` branch**: the compact-abelian five lemma on `Hom(-,C)` of a
    -- `ℤ`-free presentation of the `p`-power-torsion quotient `A ⧸ T_{p'}`.
    -- Opening move (blueprint `dual:ii-content` Step 3): reduce the general `A` to
    -- `A' = A ⧸ T_{p'}` (p-power torsion), whose dual sequence is short exact.
    set A' := quotientByPrimeToPTorsion p hp A
    have hA' : IsDiscrete A' := isDiscrete_quotientByPrimeToPTorsion p hp A hA
    refine thetaGeTwoPrimaryMap_bijective_of_quotient A C hA fmC hCd hC hdiv p hp hpG hCp
      i hi hj eTgt hTgtπ
      (tateProfiniteTransportGrp A' (2 - i) hj).addEquiv
      (tateProfiniteTransportGrp A' (2 - i) hj).π_apply ?_
    -- Step 1: a `ℤ`-free presentation `0 → R → F → A' → 0`, with its quotient map cast onto
    -- `A'` (mirror of the `i ≤ 0` assembly `thetaLeZeroCts_bijective`).
    obtain ⟨P⟩ := exists_profiniteFreePresentation A' hA'
    set πA : P.sa.X₂ ⟶ A' := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
    have hρπA : P.sa.f ≫ πA = 0 := by
      rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
    have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
      have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp)
          (by rw [eqToIso.hom]; simp [hπAdef])
      exact ShortComplex.shortExact_of_iso e P.hse
    exact thetaGeTwoPrimaryMap_bijective_geThree_of_resolution P.sa.f πA hρπA hSEA
      P.finR P.freeR P.finF P.freeF P.hAd P.hFd P.hRd P.U₀ P.hfixA P.hfixF P.hfixR
      C fmC hCd hC hdiv p hp hCp
      (primeToPTorsion_quotientByPrimeToPTorsion_eq_bot p hp A) i hi hi3 hj

/-- **Abstract duality theorem, part (ii), `i ≥ 2`** (`dual:abstract`(ii),
`dual:ii-content`).  For a prime `p` with `p^∞ ∣ #G` and `C` `p`-divisible, `θᵢ`
restricts to a **topological isomorphism**
`θᵢ(p) : Ĥⁱ(G,Hom(A,C))(p) ≃ₜ+ Ĥ²⁻ⁱ(G,A)(p)^∨` (regime discrete → discrete).  The
source `p`-part is the `p`-primary component of the discrete source
`TateDisc (homRep A C) i` (`dual-2-2`); the target `p`-part is the `p`-Sylow
closed subgroup `abelianProfinitePSylow p (…)` of the profinite incarnation of
`Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`, `dual-2-2`).  Induced by the pairing (compatibility
conjunct).

Assembled (`dual-5-2`) from the restricted map `thetaGeTwoPrimaryMap`, its algebraic
bijectivity (`thetaGeTwoPrimaryMap_bijective`, `dual-5-2-2`), the compactness of the
target `p`-Sylow comap subgroup (`compactSpace_tateProfinitePSylowComap`, `dual-5-2-1`)
which makes the dual target discrete, and the discrete → discrete packaging lemma
(`exists_continuousAddEquiv_of_bijective_discrete`, `dual-4-2`); the compatibility
conjunct is then definitional (`thetaGeTwoPrimaryMap_apply_apply`). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (θᵢ(p) topological iso, i ≥ 2)
theorem thetaGeTwoPrimary_topological_iso (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C)
    (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ∃ e : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p)
        ≃ₜ+ (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)
              →ₜ+ QModZd),
      ∀ (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p))
        (y : ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)),
        (e x) y = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ (↑x) (↑y) := by
  -- Source `p`-primary component is a subgroup of the discrete `TateDisc`, hence discrete.
  have : DiscreteTopology
      ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p) := inferInstance
  -- Target `p`-Sylow comap subgroup is compact (dual-5-2-1) ⇒ its ℚ/ℤ-dual is discrete.
  have : CompactSpace
      ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom) :=
    compactSpace_tateProfinitePSylowComap A p i hj eTgt hTgtπ
  have : DiscreteTopology
      (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)
        →ₜ+ QModZd) :=
    discreteTopology_continuousAddMonoidHom_qmodzd
  -- Package the algebraic bijection (dual-5-2-2) into a `≃ₜ+` (dual-4-2, discrete→discrete).
  obtain ⟨e, he⟩ := exists_continuousAddEquiv_of_bijective_discrete
    (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ)
    (thetaGeTwoPrimaryMap_bijective A C hA fmC hCd hC hdiv p hp hpG hCp i hi hj eTgt hTgtπ)
  refine ⟨e, fun x y => ?_⟩
  have hex : e x = thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ x := congrFun he x
  rw [hex, thetaGeTwoPrimaryMap_apply_apply]
end TateCohomology
