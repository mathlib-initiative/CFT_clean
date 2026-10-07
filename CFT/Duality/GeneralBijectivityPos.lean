/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityPosPrimary
import CFT.Duality.GeneralBijectivityPosPrimaryRows
import CFT.Duality.GeneralBijectivityPosPrimarySquares
import CFT.Duality.GeneralBijectivityPosPrimaryDeltaSquare
import CFT.Duality.GeneralBijectivityPosReduction
import CFT.Duality.GeneralBijectivityPosDualSES
import CFT.Duality.PosFunctorialitySquares
import CFT.Duality.PSylowDualExactRow
import CFT.Duality.PSylowDualFunctionExactRows
import CFT.ClassFormations.TateLESFiveLemmaPackage
import CFT.Duality.FreePresentation
import CFT.Duality.ProfiniteAssembly
import CFT.Duality.GeneralBijectivityLadder
import CFT.Duality.DualPreContinuity
import CFT.ProfiniteCup.UNSurjHypProvider
import CFT.ProfiniteCup.LayerDualColumn
import CFT.Duality.GeneralBijectivityPosBoundaryAssembly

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
`CFT/Duality/GeneralBijectivityPosPrimary*.lean` and `import CFT.Duality.Abstract`.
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
`CFT.ClassFormations.FiveLemmaLadder` over the `p`-primary Tate ladder of the
swapped profinite pairing.  The middle vertical `ladderThetaAPos` is definitionally
`thetaGeTwoPrimaryMap`, so `hlad.middle_bijective` transfers to the statement.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- BUMP: `rw [AddMonoidHom.comp_apply]`/`[AddMonoidHom.coe_comp]` inside the five-lemma ladder fields
-- no longer match: `TateDisc (homRep P.sa.X₂ C) (i - 1)` vs `↑(tateProfinite …)` carrier seam through
-- the `Vim1` bundle; BUMP.md A.1/5.
set_option backward.isDefEq.respectTransparency.types false in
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
    haveI : Fact p.Prime := ⟨hp⟩
    classical
    -- Opening move (blueprint `dual:ii-content` Step 3): reduce the general `A` to
    -- `A' = A ⧸ T_{p'}` (p-power torsion), whose dual sequence is short exact.
    set A' := quotientByPrimeToPTorsion p hp A with hA'def
    have hA' : IsDiscrete A' := isDiscrete_quotientByPrimeToPTorsion p hp A hA
    refine thetaGeTwoPrimaryMap_bijective_of_quotient A C hA fmC hCd hC hdiv p hp hpG hCp
      i hi hj eTgt hTgtπ
      (tateProfiniteTransportGrp A' (2 - i) hj).addEquiv
      (tateProfiniteTransportGrp A' (2 - i) hj).π_apply ?_
    -- Step 1: a `ℤ`-free presentation `0 → R → F → A' → 0` (mirror of the `i ≤ 0`
    -- assembly `thetaLeZeroCts_bijective`, `GeneralBijectivityNonpos.lean`).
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
    -- The casted presentation `SA : 0 → R → F → A' → 0` whose quotient is the
    -- statement's `A'` (defeq), as in the nonpos assembly.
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
    -- The `Rep`-coe finiteness `Module.Finite ℤ ↑SA.X₃` on the `hV2` diamond branch
    -- (needed by `dualSC_shortExact_of_pDivisible`'s cokernel argument), bridged
    -- from the quotient instance across `Subsingleton (Module ℤ ·)` as for `i1..i4`.
    haveI : @Module.Finite ℤ (↑SA.X₃) Int.instSemiring SA.X₃.hV1.toAddCommMonoid
        SA.X₃.hV2 :=
      moduleFinite_of_addGroupFG SA.X₃.hV2
        (addGroupFG_of_moduleFinite (instModuleFiniteQuotientByPrimeToPTorsion p hp A))
    -- **Global dual short exactness** (`dual-5-2-2-4-4`): `A'` is `p`-power torsion
    -- (`primeToPTorsion A' = ⊥`) and `C` is `p`-divisible, so `Ext¹_ℤ(A',C) = 0`
    -- and the contravariant dual sequence `Cup.dualSC SA C` is short exact.
    have hApp : primeToPTorsion p hp SA.X₃ = ⊥ :=
      primeToPTorsion_quotientByPrimeToPTorsion_eq_bot p hp A
    have hSD : (Cup.dualSC SA C).ShortExact :=
      dualSC_shortExact_of_pDivisible SA hSEA C p hp hCp hApp
    have hUN' := @CFT.ProfiniteCup.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
        i1 i2 i3 i4 ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv P.U₀
        (fun m g => P.hfixF m g.1 g.2) (fun m g => P.hfixR m g.1 g.2)
    have hSD' : Cup.DualLeftExact SA C := Cup.dualLeftExact_of_shortExact_source hSEA C
    -- **Upper row** (`cf:tate-les-lc`(iii)): the level-compact Tate LES of the dual
    -- sequence, bundled via `dualLevelCompactSES` (as in the nonpos assembly).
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
    -- Step 3: the two incarnation bundles `Vi` (degree `i`) and `Vim1` (degree
    -- `i-1`, needs `2 ≤ i-1`, i.e. `i ≥ 3`).  The `A'`-corner of `Vi` uses the
    -- statement's (reduction's) `eTgt'`/`hTgtπ'`, so the transfer is definitional.
    have hjm1 : (2 : ℤ) - (i - 1) ≤ 0 := by omega
    have him1 : (2 : ℤ) ≤ i - 1 := by omega
    let Vi : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A' P.sa.X₂ P.sa.X₁ :=
      { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
        ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
        eTgtA := (tateProfiniteTransportGrp A' (2 - i) hj).addEquiv
        hTgtπA := (tateProfiniteTransportGrp A' (2 - i) hj).π_apply
        eTgtF := (tateProfiniteTransportGrp P.sa.X₂ (2 - i) hj).addEquiv
        hTgtπF := (tateProfiniteTransportGrp P.sa.X₂ (2 - i) hj).π_apply
        eTgtR := (tateProfiniteTransportGrp P.sa.X₁ (2 - i) hj).addEquiv
        hTgtπR := (tateProfiniteTransportGrp P.sa.X₁ (2 - i) hj).π_apply }
    let Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) him1 hjm1 A' P.sa.X₂ P.sa.X₁ :=
      { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
        ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
        eTgtA := (tateProfiniteTransportGrp A' (2 - (i - 1)) hjm1).addEquiv
        hTgtπA := (tateProfiniteTransportGrp A' (2 - (i - 1)) hjm1).π_apply
        eTgtF := (tateProfiniteTransportGrp P.sa.X₂ (2 - (i - 1)) hjm1).addEquiv
        hTgtπF := (tateProfiniteTransportGrp P.sa.X₂ (2 - (i - 1)) hjm1).π_apply
        eTgtR := (tateProfiniteTransportGrp P.sa.X₁ (2 - (i - 1)) hjm1).addEquiv
        hTgtπR := (tateProfiniteTransportGrp P.sa.X₁ (2 - (i - 1)) hjm1).π_apply }
    have hab : (2 : ℤ) - (i - 1) = 3 - i := by ring
    -- **The five-lemma ladder** (`dual:abstract`(ii) Step 3): every field cited by
    -- NAME from the extracted budget-safe pos declarations (`dual-5-2-2-1/2/3` and
    -- the raised-degree transport `dual-5-2-2-4-2`).
    have hlad : CFT.ClassFormations.FiveLemmaLadder
        (ladderMapF1Pos hSES p i) (ladderMapF2Pos hSES p hSEdS i)
        (ladderMapF3Pos hSES p i) (ladderMapF4Pos hSES p i)
        (Vim1.ladderMapGrhoRaised hab)
        (Vi.ladderMapG2Pos hi3 P.U₀ P.hfixR P.hfixF P.hfixA
          (eTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR)
          (hTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR Vim1.hTgtπR))
        Vi.ladderMapGpiPos Vi.ladderMapGrhoPos
        ((dualRaisedHom P.sa.X₂ hab hjm1 p Vim1.eTgtF).comp Vim1.ladderThetaFPos)
        ((dualRaisedHom P.sa.X₁ hab hjm1 p Vim1.eTgtR).comp Vim1.ladderThetaRPos)
        Vi.ladderThetaAPos Vi.ladderThetaFPos Vi.ladderThetaRPos :=
      { exactU₂ := exactU₂Pos hSES hSEdS p i hi
        exactU₃ := exactU₃Pos hSES hSEdS p i hi
        exactU₄ := exactU₄Pos hSES hSEdS p i hi
        exactL₂ := exactL₂Pos Vi hp hi3 P.U₀ P.hfixR P.hfixF P.hfixA
          (eTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR)
          (hTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR Vim1.hTgtπR)
          (eTgtRaised P.sa.X₂ hab hjm1 Vim1.eTgtF)
          (hTgtRaised P.sa.X₂ hab hjm1 Vim1.eTgtF Vim1.hTgtπF)
        exactL₃ := exactL₃Pos Vi hp hi3 P.U₀ P.hfixR P.hfixF P.hfixA
          (eTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR)
          (hTgtRaised P.sa.X₁ hab hjm1 Vim1.eTgtR Vim1.hTgtπR)
        exactL₄ := exactL₄Pos Vi hp
        sq₁ := fun u => by
          rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
            Vim1.ladderMapGrhoRaised_dualRaisedHom hab]
          exact congrArg (dualRaisedHom P.sa.X₁ hab hjm1 p Vim1.eTgtR)
            (Vim1.ladderSquareJPos hSES rfl u)
        sq₂ := fun u => by
          rw [AddMonoidHom.comp_apply, dualRaisedHom_apply]
          exact ladderSquare2Pos SA hSEA C fmC hCd p i hi3 hSD
            P.freeR P.finR P.freeF P.finF inferInstance hC hdiv
            (homRepLevelCompact SA.X₃ C P.hAd hC)
            (homRepLevelCompact SA.X₂ C P.hFd hC)
            (homRepLevelCompact SA.X₁ C P.hRd hC)
            (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
            (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
            hUN' hSES hSEdS rfl rfl P.U₀ Vi Vim1 P.hfixR P.hfixF P.hfixA rfl u
        sq₃ := fun u => Vi.ladderSquareIotaPos hSES rfl u
        sq₄ := fun u => Vi.ladderSquareJPos hSES rfl u
        bij₁ := by
          rw [AddMonoidHom.coe_comp]
          exact (dualRaisedHom_bijective P.sa.X₂ hab hjm1 p Vim1.eTgtF).comp
            (Vim1.ladderThetaFPos_bijective_primary hp)
        bij₂ := by
          rw [AddMonoidHom.coe_comp]
          exact (dualRaisedHom_bijective P.sa.X₁ hab hjm1 p Vim1.eTgtR).comp
            (Vim1.ladderThetaRPos_bijective_primary hp)
        bij₄ := Vi.ladderThetaFPos_bijective_primary hp
        bij₅ := Vi.ladderThetaRPos_bijective_primary hp }
    -- The middle vertical `θ₃ = Vi.ladderThetaAPos` is definitionally
    -- `thetaGeTwoPrimaryMap A' C … eTgt' hTgtπ'`, so the five lemma closes the goal.
    exact hlad.middle_bijective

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
  haveI : DiscreteTopology
      ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p) := inferInstance
  -- Target `p`-Sylow comap subgroup is compact (dual-5-2-1) ⇒ its ℚ/ℤ-dual is discrete.
  haveI : CompactSpace
      ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom) :=
    compactSpace_tateProfinitePSylowComap A p i hj eTgt hTgtπ
  haveI : DiscreteTopology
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
end CFT.Duality
