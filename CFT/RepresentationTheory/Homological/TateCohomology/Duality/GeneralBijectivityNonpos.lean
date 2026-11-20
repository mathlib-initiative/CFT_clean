/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDeltaRung

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreContinuity

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityRows


/-!
# General branch, `i ≤ 0`: bijectivity of `θᵢ` (`dual:abstract` (i), Step 2)

Blueprint `\label{dual:abstract}` part (i), **general case** (blueprint Step 2).
This module states the **bijectivity** of the continuous adjoint pairing map
`thetaLeZeroCts` for an *arbitrary* finitely generated discrete `A : Rep ℤ G`
(no `ℤ`-freeness), in every degree `i ≤ 0`, under the load-bearing divisibility
hypothesis `LayerUniversalNormsDivisible C` (`dual:abstract-hypotheses`,
`dual-2-1`).  The `dual-4-2` packaging and `dual-4-5` final assembly consume it
to obtain the `ContinuousAddEquiv` of `dual:abstract`(i).

## The statement

For `A : Rep ℤ G` with `[Module.Finite ℤ A]` (discrete, `IsDiscrete A`) — **not
assumed `ℤ`-free** — and `C` a level-compact `FormationModule` (`IsDiscrete C`)
whose per-layer universal norms are divisible (`LayerUniversalNormsDivisible C`),
the continuous adjoint pairing map
```
  θᵢ = thetaLeZeroCts : Ĥⁱ(G,Hom(A,C)) → (Ĥ²⁻ⁱ(G,A) →ₜ+ ℚ/ℤ)
```
is a **bijection** for every `i ≤ 0`.

## Proof engine (blueprint Step 2, five lemma on `Hom(-,C)` of a free resolution)

- Take a presentation `0 → R → F → A → 0` with `R, F` finitely generated
  `ℤ`-free (`R = ker(F ↠ A)` is a subgroup of the free `F`, hence free).
- Apply the contravariant `Hom(-,C)`; because `C`'s per-layer universal norms are
  divisible, `N_U C` is `ℤ`-injective (`Ext¹_ℤ(A, N_U C) = 0`), so the resulting
  sequence on `Hom(-,C)` has **surjective** norm maps and stays short exact after
  taking universal norms.  This feeds the level-compact Tate long exact sequence
  `cf:tate-les-lc`(i) / `profinite-cohom:tate-les`.
- Run the **five lemma in the category of compact abelian groups** on the ladder
  comparing the `θ`-maps of `F, R` (bijective by the `ℤ`-free branch
  `thetaLeZeroCts_bijective_free`, `dual-4-3-1`) against `θ` of `A`.  The squares
  commute by `(v'-α)` `prop:profinite-cup-compat-divisible-neg`.

## Status

The statement is committed here so the part is statement-complete and the
`dual-4-2` / `dual-4-5` assembly can cite it.  The five-lemma proof is the
remaining obligation of `dual-4-4`; it consumes the level-compact Tate LES with
surjective norms (the `dual-abstract-htate-flexibility-reroute` subtree) and the
`Ext¹_ℤ(A, N_U C) = 0` vanishing, and reuses `thetaLeZeroCts_bijective_free` for
the `ℤ`-free corners.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Bijectivity of `θᵢ` for `i ≤ 0`, general `A`** (`dual:abstract`(i), Step 2,
general branch; blueprint five lemma on `Hom(-,C)` of a free resolution).  For an
arbitrary finitely generated discrete `A` (no `ℤ`-freeness) and a level-compact
`C` whose per-layer universal norms are divisible (`LayerUniversalNormsDivisible C`,
`dual:abstract-hypotheses`), the continuous adjoint pairing map `thetaLeZeroCts`
is a bijection for every `i ≤ 0`.  Consumed by the `dual-4-2` packaging and the
`dual-4-5` final assembly.

The divisibility hypothesis `hdiv` is load-bearing: it makes the `Hom(-,C)`
sequence of a free resolution `0 → R → F → A → 0` have surjective norm maps
(`Ext¹_ℤ(A, N_U C) = 0`), so the five-lemma comparison with the `ℤ`-free corners
`thetaLeZeroCts_bijective_free` closes.

The hypothesis `hC : IsLevelCompact C` is load-bearing for the *general* branch
(the source assumes `C` is a **level-compact** formation module,
`dual:abstract-hypotheses`): it supplies level-compactness of `Hom(F,C)` and
`Hom(R,C)` (`homRep_isLevelCompact`) for the `ℤ`-free corners and feeds the
δ-rung `thetaDeltaLadderRung`.  (The `ℤ`-free branch
`thetaLeZeroCts_bijective_free` does not need it because its Nakayama–Tate route
never forms the auxiliary `Hom(F,C)`/`Hom(R,C)` corners.)

`eSrc` is the canonical projection-compatible profinite incarnation equivalence of
the source (`dual-1-3-2`); `hSrcπ` records its cone-leg law. -/
-- blueprint.tex dual:abstract (i) general case (θᵢ bijective, i ≤ 0); five lemma on Hom(-,C)
theorem thetaLeZeroCts_bijective (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Bijective (thetaLeZeroCts A C fmC hCd i hi hlc eSrc) := by
  -- Length (~125 lines, ~85 of code): is it necessary? It is a pure assembly — every analytic
  -- input (the two exact rows, the four squares, the four corner bijectivities, the δ-rung)
  -- is already an extracted, named lemma of `GeneralBijectivityLadder`/`GeneralBijectivityRows`
  -- and is cited by name; what remains is data plumbing: the free presentation and its
  -- `ℤ`-module instance bridges, the `eqToHom`-cast short exact sequence `SA`, the upper-row
  -- bundle `hSES`, the two ten-field `ThetaResolutionVerticals` literals and the twenty-field
  -- `FiveLemmaLadder` literal.  Extraction attempt: the four `@Module.Finite/Free … hV2`
  -- bridges duplicated the instance `have`s and were deleted (the call site now uses
  -- `inferInstance`).  Extracting the bundle literals into definitions would only move the
  -- same field lists behind a signature taking the presentation and both level-compactness
  -- witnesses (no line saved, and the `let`-reduction of `Vi.eSrcA = eSrc` that the final step
  -- relies on would become a definitional unfolding of a new `def`).  Strategy: the
  -- blueprint's five lemma, not circular.
  classical
  -- Step 1: a `G`-equivariant f.g. `ℤ`-free presentation `0 → R → F → A → 0`
  -- (`R, F` f.g. `ℤ`-free, all discrete, common trivializing `U₀`).
  obtain ⟨P⟩ := exists_profiniteFreePresentation A hA
  -- Finiteness / freeness instances for the two `ℤ`-free corners `F = X₂`, `R = X₁`.
  -- Bridge the presentation's `.V`-pinned finiteness/freeness to the `Rep`-coe
  -- `Module ℤ`-instance the `dualSC` consumers use (the `ℤ`-module diamond;
  -- `Subsingleton (Module ℤ ·)`), matching the `TateLESDeltaRung` pattern.
  have : Module.Finite ℤ P.sa.X₂ := by
    convert P.finF using 2
  have : Module.Free ℤ P.sa.X₂ := by
    convert P.freeF using 2
  have : Module.Finite ℤ P.sa.X₁ := by
    convert P.finR using 2
  have : Module.Free ℤ P.sa.X₁ := by
    convert P.freeR using 2
  -- Step 2: level-compactness of `Hom(F,C)` and `Hom(R,C)` from `IsLevelCompact C`.
  obtain ⟨hlcF⟩ := homRep_isLevelCompact P.sa.X₂ C P.hFd hC fmC
  obtain ⟨hlcR⟩ := homRep_isLevelCompact P.sa.X₁ C P.hRd hC fmC
  -- The presentation's projection `F ↠ A`, cast along `P.hX₃ : P.sa.X₃ = A` so
  -- that the ladder's `A`-corner is the *statement's* `A` (its `X₃` is only
  -- propositionally `A` at a `ProfiniteFreePresentation` accessor, never defeq).
  set πA : P.sa.X₂ ⟶ A := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
  have hρπA : P.sa.f ≫ πA = 0 := by
    rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
  have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
    have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp) (by simp [hπAdef])
    exact ShortComplex.shortExact_of_iso e P.hse
  -- The casted presentation `SA : 0 → R → F → A → 0` whose quotient is the
  -- *statement's* `A` (defeq), so `(dualSC SA C).X₁ = homRep A C` and the middle
  -- ladder node agrees with the statement's `θ(A)` corner.
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk P.sa.f πA hρπA with hSAdef
  -- The `\UN`-surjectivity of `(dualSC SA C).g`, in `SA`-spelling.
  have hUN' := @ContinuousCohomology.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
      inferInstance inferInstance inferInstance inferInstance
      ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv P.U₀
      (fun m g => P.hfixF m g.val g.property) (fun m g => P.hfixR m g.val g.property)
  have hSD' : groupCohomology.DualLeftExact SA C :=
    groupCohomology.dualLeftExact_of_shortExact_source hSEA C
  -- **Upper row of the ladder** (`cf:tate-les-lc`(i)): the level-compact Tate LES
  -- of the contravariant dual sequence `groupCohomology.dualSC SA C`, bundled via the canonical
  -- `dualLevelCompactSES` constructor (dual-4-4-squares-1) so its connecting map
  -- `delta` is *definitionally* the `δ̂` of `thetaDeltaLadderRung`, making the
  -- δ-rung square `ladderSquare2` (`sq₂`) line up.  Continuity uses the canonical
  -- evaluation-induced layer topology `homRepLevelCompact`
  -- (dual-4-4-continuity-provider); the objects `tateProfinite (dualSC SA C).Xₖ i`
  -- are topology-independent, so this matches the statement's `hlc`-based verticals.
  -- `let` (not `have`) so `ladderMapF2 hSES` matches `sq₂`'s
  -- `ladderMapF2 (dualLevelCompactSES …)` definitionally.
  let hSES : ClassFieldTheory.LevelCompactSES
      (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ :=
    dualLevelCompactSES SA C hSD'
      (homRepLevelCompact SA.X₃ C P.hAd hC)
      (homRepLevelCompact SA.X₂ C P.hFd hC)
      (homRepLevelCompact SA.X₁ C P.hRd hC)
      (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
      (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
      hUN'
  -- Step 3: the incarnation data for the F/R corners at degrees `i` and `i-1`
  -- and the A-corner at `i-1` (the A-corner at `i` reuses the statement's
  -- `eSrc`/`hSrcπ`).  Assembled into the two `ThetaResolutionVerticals` bundles
  -- feeding the five-lemma ladder.  `let` so the structure projections
  -- (`Vi.ρ`, `Vi.eSrcA`, …) reduce definitionally in the field-type checks.
  have hi' : i - 1 ≤ 0 := by omega
  -- Degree-`i` verticals bundle: A-corner uses the statement's `hlc`/`eSrc`.
  let Vi : ThetaResolutionVerticals C fmC hCd i hi A P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := hlc, hlcF := hlcF, hlcR := hlcR
      eSrcA := eSrc, hSrcπA := hSrcπ
      eSrcF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF i hi).addEquiv
      hSrcπF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF i hi).π_apply
      eSrcR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR i hi).addEquiv
      hSrcπR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR i hi).π_apply }
  -- Degree-`(i-1)` verticals bundle: all three corners incarnated via transport.
  let Vim1 : ThetaResolutionVerticals C fmC hCd (i - 1) hi' A P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := hlc, hlcF := hlcF, hlcR := hlcR
      eSrcA := (homRepProfiniteTransportGrp A C hlc (i - 1) hi').addEquiv
      hSrcπA := (homRepProfiniteTransportGrp A C hlc (i - 1) hi').π_apply
      eSrcF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF (i - 1) hi').addEquiv
      hSrcπF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF (i - 1) hi').π_apply
      eSrcR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR (i - 1) hi').addEquiv
      hSrcπR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR (i - 1) hi').π_apply }
  -- **The five-lemma ladder** (`dual:abstract`(i) Step 2): assemble the two exact
  -- five-term rows (upper = level-compact Tate LES of `groupCohomology.dualSC SA C`; lower =
  -- `ℚ/ℤ`-dual of the A-side positive Tate LES of `0 → R → F → A → 0`), the five
  -- `θ`-verticals, the four commuting squares and the four `ℤ`-free outer-corner
  -- bijectivities — every field cited by NAME from the extracted budget-safe
  -- declarations (`GeneralBijectivityLadder`/`GeneralBijectivityRows`,
  -- `dual-4-4-ladder-defs`/`-rows`/`-squares`).
  have hlad : ClassFieldTheory.FiveLemmaLadder
      (ladderMapF1 hSES i) (ladderMapF2 hSES i hi)
      (ladderMapF3 hSES i) (ladderMapF4 hSES i)
      (ladderMapGrho Vi.ρ (2 - (i - 1)))
      (ladderMapG2 (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE Vi.hRd Vi.hFd Vi.hAd i hi)
      (ladderMapGpi Vi.π (2 - i)) (ladderMapGrho Vi.ρ (2 - i))
      (ladderThetaF Vim1) (ladderThetaR Vim1) (ladderThetaA Vi)
      (ladderThetaF Vi) (ladderThetaR Vi) :=
    { exactU₂ := exactU₂ hSES i hi
      exactU₃ := exactU₃ hSES i hi
      exactU₄ := exactU₄ hSES i hi
      exactL₂ := exactL₂ Vi
      exactL₃ := exactL₃ Vi
      exactL₄ := exactL₄ Vi
      sq₁ := fun u => ladderSquareJ Vim1 hSES rfl u
      sq₂ := fun u => ladderSquare2 SA hSEA hSD'
        P.freeR P.finR P.freeF P.finF hC hdiv
        (homRepLevelCompact SA.X₃ C P.hAd hC)
        (homRepLevelCompact SA.X₂ C P.hFd hC)
        (homRepLevelCompact SA.X₁ C P.hRd hC)
        (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
        (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
        hUN' P.U₀ P.hfixR P.hfixF P.hfixA P.hRd P.hFd P.hAd Vi Vim1 u
      sq₃ := fun u => ladderSquareIota Vi hSES rfl u
      sq₄ := fun u => ladderSquareJ Vi hSES rfl u
      bij₁ := ladderThetaF_bijective Vim1
      bij₂ := ladderThetaR_bijective Vim1
      bij₄ := ladderThetaF_bijective Vi
      bij₅ := ladderThetaR_bijective Vi }
  -- The five lemma: the middle vertical `θ₃ = ladderThetaA Vi` is a bijection.
  have hb := hlad.middle_bijective
  -- `ladderThetaA Vi = (thetaLeZeroCtsHom … hlc eSrc) ∘ eSrc.symm` definitionally
  -- (`Vi.hlcA = hlc`, `Vi.eSrcA = eSrc` by the `let` reduction), and
  -- `⇑(thetaLeZeroCtsHom …) = thetaLeZeroCts …`, so bijectivity transfers by
  -- cancelling the incarnation equivalence `eSrc.symm`.
  have hθA : (ladderThetaA Vi : _ → _)
      = thetaLeZeroCts A C fmC hCd i hi hlc eSrc ∘ ⇑eSrc.symm := by
    funext x; exact ladderThetaA_apply Vi x
  have hb' : Function.Bijective
      ((thetaLeZeroCts A C fmC hCd i hi hlc eSrc) ∘ ⇑eSrc.symm) := hθA ▸ hb
  exact (Function.Bijective.of_comp_iff
    (thetaLeZeroCts A C fmC hCd i hi hlc eSrc) eSrc.symm.bijective).mp hb'

end TateCohomology
