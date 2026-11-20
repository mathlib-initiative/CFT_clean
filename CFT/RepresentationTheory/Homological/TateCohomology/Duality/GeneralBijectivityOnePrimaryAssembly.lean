/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryExactRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimarySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryDeltaSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryLowerDiscExactRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOneReduction

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityOnePrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosDualSES

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider


/-!
# Seam branch, `i = 1`, `p`-primary: bijectivity of `θ₁(p)` (`dual:abstract` (ii), Step 3)

Blueprint `\label{dual:abstract}` part (ii) / `\label{dual:ii-content}`, **general
case**, `i = 1` (blueprint Step 3, the seam), `p`-primary component.  This module
houses the **algebraic bijectivity** `thetaOnePrimaryMap_bijective` of the restricted
`p`-primary adjoint pairing map `thetaOnePrimaryMap`, its `AddEquiv` + pairing
packaging `thetaOnePrimary_pairing_algEquiv` (`dual-5-3-1`), and the top-level
`i = 1` abstract-duality statement `thetaOnePrimary_algebraic_iso` (`dual-5-3`).

## Why here and not in `PrimaryComponentOneIso` / `Abstract`

The five-lemma proof of `thetaOnePrimaryMap_bijective` consumes every named seam
`p`-primary ladder piece (`ThetaResolutionVerticalsOne`, the seam ladder maps and
exact rows / squares in `GeneralBijectivityOnePrimary*.lean`), all of which
`import TateCohomology.PrimaryComponentOneIso` (they refer to `thetaOnePrimaryMap`).
Proving the theorem in `PrimaryComponentOneIso` — or packaging it in `Abstract`,
which the substrate also imports — would be a cyclic import.  This mirrors the
`i ≤ 0` architecture (`thetaLeZeroPrimaryMap_bijective` +
`thetaLeZeroPrimary_topological_iso` live in
`CFT/Duality/GeneralBijectivityNonposPrimaryAssembly.lean`, downstream of
`PrimaryComponentPackaging`) and the `i ≥ 2` architecture
(`thetaGeTwoPrimaryMap_bijective` in `CFT/Duality/GeneralBijectivityPos.lean`).
The definition `thetaOnePrimaryMap`, its value lemma `thetaOnePrimaryMap_apply_apply`,
and the two finiteness-criterion lemmas remain upstream in `PrimaryComponentOneIso`.

## Proof engine (blueprint Step 3, `i = 1` seam five-lemma over `A ⧸ T_{p'}`)

The opening move (blueprint `dual:ii-content` Step 3) reduces the general `A` to the
prime-to-`p`-torsion quotient `A' = A ⧸ T_{p'}` via
`thetaOnePrimaryMap_bijective_of_quotient` (`dual-5-3-1-1-5`), whose dual sequence
`0 → Hom(A',C) → Hom(F,C) → Hom(R,C) → 0` is short exact (`Ext¹_ℤ(A',C) = 0` from
`hCp`).  Over a `ℤ`-free presentation `0 → R → F → A' → 0`
(`exists_profiniteFreePresentation`) the compact-abelian five lemma
(`ClassFieldTheory.FiveLemmaLadder`) is run at the seam window `Ĥ⁰ → Ĥ¹`: the
upper row is the `p`-part level-compact Tate LES of the dual sequence (degrees `0, 1`;
`exactU₂/₃/₄One`), the lower row is the all-discrete Pontryagin-dual `A`-side row
(degrees `1, 2`; `exactL₂/₃/₄OneDisc`), and the rung squares are `ladderSquareJZeroOne`
(`sq₁`), `ladderSquare2One` (`sq₂`, the seam δ-rung from the divisible cup–δ
compatibility), `ladderSquareIotaOne` (`sq₃`), `ladderSquareJOne` (`sq₄`).  The
`ℤ`-free flanking corners are bijective by `thetaLeZeroPrimaryMap_bijective_free`
(degree 0) and `thetaOnePrimaryMap_bijective_free` (degree 1).  The middle vertical
`ladderThetaAOne` is definitionally `thetaOnePrimaryMap A' C fmC hCd p`, so
`middle_bijective` closes the reduced goal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- Bijectivity of a `θ`-vertical is invariant under a degree cast of its target (helper for
the degree-`0` corners of the `i = 1` seam ladder; the degree is a bound variable, so `subst`
discharges it). -/
theorem bijective_degCast {X : Rep ℤ G} {D : Type} [AddCommGroup D] {a b : ℤ} (h : a = b)
    (p : ℕ) (f : D →+ (↑(AddCommGroup.primaryComponent (TateDisc X a) p) →ₜ+ QModZd)) :
    Function.Bijective
        (h ▸ f : D →+ (↑(AddCommGroup.primaryComponent (TateDisc X b) p) →ₜ+ QModZd))
      ↔ Function.Bijective f := by
  subst h
  rfl

/-- **The `i = 1` seam five lemma over a `ℤ`-free resolution** (`dual-5-3-1-1`, blueprint
Step 3 after its opening move).  For a short exact `0 → R → F → A → 0` of discrete modules
fixed by one open normal subgroup `U₀`, with `R`, `F` finitely generated and `ℤ`-free and
`A` without prime-to-`p` torsion, the restricted map `θ₁(p)` of `A` is bijective: the
compact-abelian five lemma over the level-compact Tate LES of the (short exact) dual
sequence and the Pontryagin-dual discrete `A`-side row, at the seam window `Ĥ⁰ → Ĥ¹`. -/
-- Length (rule 6, > 100 lines): extracted from `thetaOnePrimaryMap_bijective` together with
-- `bijective_degCast`.  The body is one structure literal `FiveLemmaLadder` with fifteen
-- fields, each a named seam piece of `GeneralBijectivityOnePrimary*` (rows, squares, flanking
-- corners) applied to the shared local data `hSES`/`Vone` (the bundled dual SES and the
-- `θ`-vertical bundle, whose literal only threads the transport isomorphisms); the only
-- non-one-line fields are `sq₁`/`sq₂`, which reconcile the `(2 - 0) ↔ 2` degree of the cast
-- verticals, and `sq₂`'s instantiation of `ladderSquare2One_lc` (twenty explicit arguments).
-- The strategy is the blueprint's and is not circular; a smaller statement would need these
-- locals as parameters of every piece, i.e. the same text again.
theorem thetaOnePrimaryMap_bijective_of_resolution {A F R : Rep ℤ G} [Module.Finite ℤ A]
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
    (hApp : primeToPTorsion p hp A = ⊥) :
    Function.Bijective (thetaOnePrimaryMap A C fmC hCd p) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk ρ πA hρπA with hSAdef
  have : Module.Finite ℤ SA.X₁.V := finR
  have : Module.Free ℤ SA.X₁.V := freeR
  have : Module.Finite ℤ SA.X₂.V := finF
  have : Module.Free ℤ SA.X₂.V := freeF
  have : Module.Finite ℤ SA.X₃.V :=
    moduleFinite_of_addGroupFG _ (addGroupFG_of_moduleFinite ‹Module.Finite ℤ A›)
  have i1 : @Module.Finite ℤ (↑R) Int.instSemiring R.hV1.toAddCommMonoid
      R.hV2 := by convert finR using 2
  have i2 : @Module.Free ℤ (↑R) Int.instSemiring R.hV1.toAddCommMonoid
      R.hV2 := by convert freeR using 2
  have i3 : @Module.Finite ℤ (↑F) Int.instSemiring F.hV1.toAddCommMonoid
      F.hV2 := by convert finF using 2
  have i4 : @Module.Free ℤ (↑F) Int.instSemiring F.hV1.toAddCommMonoid
      F.hV2 := by convert freeF using 2
  -- **Global dual short exactness** (`dual:ii-content`, seam): from `hCp` + `hApp`.
  have hSD : (groupCohomology.dualSC SA C).ShortExact :=
    dualSC_shortExact_of_pDivisible SA hSEA C p hp hCp hApp
  have hUN' := @ContinuousCohomology.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
      i1 i2 i3 i4 ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv U₀
      (fun m g => hfixF m g.val g.property) (fun m g => hfixR m g.val g.property)
  have hSD' : groupCohomology.DualLeftExact SA C :=
    groupCohomology.dualLeftExact_of_shortExact_source hSEA C
  -- **Upper row** (`cf:tate-les-lc`(iii)): the level-compact Tate LES of the dual
  -- sequence, bundled via `dualLevelCompactSES`.
  let hSES : ClassFieldTheory.LevelCompactSES
      (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ :=
    dualLevelCompactSES SA C hSD'
      (homRepLevelCompact SA.X₃ C hAd hC)
      (homRepLevelCompact SA.X₂ C hFd hC)
      (homRepLevelCompact SA.X₁ C hRd hC)
      (isContinuousFixedMap_dualSC_f SA C hFd hAd hC)
      (isContinuousFixedMap_dualSC_g SA C hRd hFd hC)
      hUN'
  have hSEdS : (ShortComplex.mk hSES.i hSES.j hSES.hij).ShortExact := hSD
  -- The degree-1 `θ`-vertical bundle `Vone`, built from the presentation data.
  -- Its `A`-corner middle vertical `ladderThetaAOne` is definitionally
  -- `thetaOnePrimaryMap A C fmC hCd p`, the reduced goal.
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
  -- The discrete lower row `exactL*OneDisc` and the connecting rung
  -- `ladderMapG2OneDisc` are stated at the integer degree literal `2`, whereas the
  -- `θ ≤ 0` seam verticals `ladderThetaFZero/RZero` (and hence `sq₁ =
  -- ladderSquareJZeroOne`) carry the target degree literal `2 - 0`.  These are
  -- propositionally but not definitionally equal, so the two degree-`0` neighbour
  -- verticals `θ₁`, `θ₂` are cast from `2 - 0` to `2` (the safe rewrite direction
  -- — `2` is not a subterm of `2 - 0`); the whole lower row then sits at the
  -- integer literal `2` and needs no further casts.
  have hDeg : (2 - 0 : ℤ) = 2 := by norm_num
  let θ₁' := hDeg ▸ Vone.ladderThetaFZero
  let θ₂' := hDeg ▸ Vone.ladderThetaRZero
  -- **The `i = 1` seam five-lemma ladder.**  Every field is a named seam piece
  -- except `sq₂`, the seam δ-rung square.  `sq₂` needs the *UD-free* seam
  -- `(v'-β)` δ-rung engine `ladderSquare2One_lc` at target degree `m = 0`, whose
  -- substrate is delivered by the still-open leaves `dual-5-3-1-1-6-1/-2/-3`
  -- (the `complete`-by-decomposition parent `dual-5-3-1-1-6`).  The UD-requiring
  -- `ladderSquare2One` is unusable here (`IsFixedBy` of the infinite discrete dual
  -- module `homRep A C` is unsatisfiable for a general level-compact `C`).  Every
  -- other rung/row/corner is machine-checked, isolating the sole remaining
  -- obligation to `sq₂`.
  have hlad : ClassFieldTheory.FiveLemmaLadder
      (ladderMapF1One hSES p Vone.eSrc0F Vone.eSrc0R)
      (ladderMapF2One hSES p hSEdS Vone.eSrc0R)
      (ladderMapF3One hSES p) (ladderMapF4One hSES p)
      (ladderMapGrhoOnePrimaryDisc Vone.ρ 2 p)
      (ladderMapG2OneDisc SA hSEA U₀ hfixR hfixF hfixA p)
      (ladderMapGpiOnePrimaryDisc Vone.π 1 p)
      (ladderMapGrhoOnePrimaryDisc Vone.ρ 1 p)
      θ₁' θ₂' (thetaOnePrimaryMap A C fmC hCd p)
      (thetaOnePrimaryMap F C fmC hCd p) (thetaOnePrimaryMap R C fmC hCd p) :=
    { exactU₂ := exactU₂One hSES hSEdS p Vone.eSrc0F Vone.eSrc0R
      exactU₃ := exactU₃One hSES hSEdS p Vone.eSrc0R
      exactU₄ := exactU₄One hSES hSEdS p
      exactL₂ := OnePrimaryLowerDisc.exactL₂OneDisc ρ πA hρπA hSEA
        hRd hFd hAd U₀ hfixR hfixF hfixA p hp
      exactL₃ := OnePrimaryLowerDisc.exactL₃OneDisc ρ πA hρπA hSEA
        hRd hFd hAd U₀ hfixR hfixF hfixA p hp
      exactL₄ := OnePrimaryLowerDisc.exactL₄OneDisc ρ πA hρπA hSEA
        hRd hFd hAd p hp
      sq₁ := by
        intro u
        have h := Vone.ladderSquareJZeroOne hSES rfl u
        change ladderMapGrhoOnePrimaryDisc Vone.ρ 2 p ((hDeg ▸ Vone.ladderThetaFZero) u)
          = (hDeg ▸ Vone.ladderThetaRZero) (ladderMapF1One hSES p Vone.eSrc0F Vone.eSrc0R u)
        convert h using 2 <;> rfl
      sq₂ := by
        -- The seam δ-rung square via the *UD-free* level-compact engine
        -- `ladderSquare2One_lc` (`dual-5-3-1-1-6-3`), instantiated exactly as the
        -- pos boundary instantiates `ladderSquare2Boundary` and as certified by
        -- `ladderSquare2One_example`.  The only reconciliation is the `(2 - 0) ↔ 2`
        -- degree cast on the `R`-corner vertical `θ₂' = hDeg ▸ ladderThetaRZero`
        -- (the `_lc` conclusion states its LHS against the uncast
        -- `thetaLeZeroPrimaryMap … 0 …`, which is `ladderThetaRZero` on the nose).
        intro x
        have h := ladderSquare2One_lc SA hSEA C fmC hCd p hSD
          freeR finR freeF finF inferInstance hC hdiv
          U₀ hfixR hfixF hfixA
          (homRepLevelCompact SA.X₃ C hAd hC)
          (homRepLevelCompact SA.X₂ C hFd hC)
          (homRepLevelCompact SA.X₁ C hRd hC)
          (isContinuousFixedMap_dualSC_f SA C hFd hAd hC)
          (isContinuousFixedMap_dualSC_g SA C hRd hFd hC)
          hUN' Vone.hlcR Vone.eSrc0R
          (congrArg (tateProfinite C) (by norm_num : (((0 + 1) + (2 - (0 + 1))) : ℤ) = 2))
          (congrArg (tateProfinite C) (by norm_num : ((0 + (2 - 0)) : ℤ) = 2))
          (congrArg (tateProfinite SA.X₁) (by norm_num : (((2 - (0 + 1)) + 1) : ℤ) = 2 - 0))
          hSES hSEdS rfl rfl x
        convert h using 2 <;> rfl
      sq₃ := fun x => Vone.ladderSquareIotaOne hSES rfl x
      sq₄ := fun u => Vone.ladderSquareJOne hSES rfl u
      bij₁ := (bijective_degCast hDeg p _).2
        (thetaLeZeroPrimaryMap_bijective_free F C hFd fmC hCd p hp 0
          (le_refl 0) Vone.hlcF Vone.eSrc0F Vone.hSrc0πF)
      bij₂ := (bijective_degCast hDeg p _).2
        (thetaLeZeroPrimaryMap_bijective_free R C hRd fmC hCd p hp 0
          (le_refl 0) Vone.hlcR Vone.eSrc0R Vone.hSrc0πR)
      bij₄ := thetaOnePrimaryMap_bijective_free F C hFd fmC hCd p hp
      bij₅ := thetaOnePrimaryMap_bijective_free R C hRd fmC hCd p hp }
  -- The middle vertical `θ₃ = Vone.ladderThetaAOne` is definitionally
  -- `thetaOnePrimaryMap A C fmC hCd p`, so the five lemma closes the reduced goal.
  exact hlad.middle_bijective

/-- **Algebraic bijectivity of the restricted map `θ₁(p)`, `i = 1`** (`dual-5-3-1-1`,
blueprint Step 3).  The underlying map `thetaOnePrimaryMap` is bijective: the
p-primary five-lemma over the (Pontryagin-dualised) unbounded Tate sequence of the
free resolution `0→R→F→A→0`.  Because `C` is `p`-divisible (`hCp`) the global dual
sequence `0→Hom(A,C)→Hom(F,C)→Hom(R,C)→0` is short exact so the connecting maps
extend across the seam `Ĥ⁰ → Ĥ¹`; the divisible cup–δ compatibilities
`prop:profinite-cup-compat` (v'-α)
`ContinuousCohomology.Compat.profiniteCup_compat_evalDelta_divisible_neg` and (v'-β)
`..._divisiblePos` (under `N_U C` divisible, `hdiv`) make `θ_•(p)` a morphism of the two
LES commuting with the differentials up to sign; `N_U C` divisible supplies the
level-compact surjectivity reaching `Ĥ⁰`.  This is the sole mathematical content
deferred by the `dual-5-3-1` reduction. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (algebraic θ₁(p) bijective, i = 1)
theorem thetaOnePrimaryMap_bijective (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p) :
    Function.Bijective (thetaOnePrimaryMap A C fmC hCd p) := by
  -- Opening move (blueprint Step 3): reduce the general `A` to `A' = A ⧸ T_{p'}`
  -- (`p`-power torsion), whose dual sequence is short exact (`Ext¹_ℤ(A',C) = 0`).
  set A' := quotientByPrimeToPTorsion p hp A
  have hA' : IsDiscrete A' := isDiscrete_quotientByPrimeToPTorsion p hp A hA
  refine thetaOnePrimaryMap_bijective_of_quotient A C hA fmC hCd hdiv p hp hpG hCp ?_
  -- Goal: `Bijective (thetaOnePrimaryMap A' C fmC hCd p)`; the seam five-lemma
  -- over `A'` is now sound.  A `ℤ`-free presentation `0 → R → F → A' → 0`, with its
  -- quotient map cast onto `A'`:
  obtain ⟨P⟩ := exists_profiniteFreePresentation A' hA'
  set πA : P.sa.X₂ ⟶ A' := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
  have hρπA : P.sa.f ≫ πA = 0 := by
    rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
  have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
    have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp)
        (by rw [eqToIso.hom]; simp [hπAdef])
    exact ShortComplex.shortExact_of_iso e P.hse
  exact thetaOnePrimaryMap_bijective_of_resolution P.sa.f πA hρπA hSEA
    P.finR P.freeR P.finF P.freeF P.hAd P.hFd P.hRd P.U₀ P.hfixA P.hfixF P.hfixR
    C fmC hCd hC hdiv p hp hpG hCp (primeToPTorsion_quotientByPrimeToPTorsion_eq_bot p hp A)

/-- **Algebraic isomorphism + pairing compatibility for `θ₁(p)`** (`dual:abstract`(ii)
/ `dual:ii-content`, degree `i = 1`; `dual-5-3-1`).  For a prime `p` with `p^∞ ∣ #G`
and `C` `p`-divisible, the continuous adjoint pairing map `θ₁ = thetaOneCts`
restricts to an **algebraic isomorphism** `Ĥ¹(G,Hom(A,C))(p) ≃+ Ĥ¹(G,A)(p)^∨` on
the `p`-primary components, which *induces the pairing*: `(e x) y` agrees with
`thetaOneCts … (↑x) (↑y)`.  This is the `p`-primary five-lemma re-run of blueprint
Step 3 (the divisible cup-compat inputs (v'-α)/(v'-β) upgrade the dual sequence to
short exact, extending the connecting maps across the seam).  Assembled (`dual-5-3-1`)
from the restricted algebraic map `thetaOnePrimaryMap` (pairing compatibility
definitional, `thetaOnePrimaryMap_apply_apply`) packaged via `AddEquiv.ofBijective`
with its algebraic bijectivity `thetaOnePrimaryMap_bijective` (`dual-5-3-1-1`). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (θ₁(p) algebraic iso + pairing compat, i = 1)
theorem thetaOnePrimary_pairing_algEquiv (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p) :
    ∃ e : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd),
      ∀ (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p))
        (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)),
        (e x) y = thetaOneCts A C fmC hCd (↑x) (↑y) := by
  -- Machine-checked reduction (dual-5-3-1): package the restricted algebraic
  -- pairing map `thetaOnePrimaryMap` (built in full below, with the pairing
  -- compatibility holding definitionally) into an `AddEquiv` via its algebraic
  -- bijectivity `thetaOnePrimaryMap_bijective`.  The bijectivity is the p-primary
  -- five-lemma re-run of blueprint Step 3, the sole mathematical content, deferred
  -- to the strictly-smaller obligation `dual-5-3-1-1`.
  refine ⟨AddEquiv.ofBijective (thetaOnePrimaryMap A C fmC hCd p)
      (thetaOnePrimaryMap_bijective A C hA fmC hCd hC hdiv p hp hpG hCp), fun x y => ?_⟩
  rw [AddEquiv.ofBijective_apply]
  exact thetaOnePrimaryMap_apply_apply A C fmC hCd p x y

/-- **Abstract duality theorem, part (ii), `i = 1`** (`dual:abstract`(ii),
`dual:ii-content`).  For a prime `p` with `p^∞ ∣ #G` and `C` `p`-divisible, `θ₁`
restricts to an **algebraic isomorphism**
`θ₁(p) : Ĥ¹(G,Hom(A,C))(p) ≃+ Ĥ¹(G,A)(p)^∨` from a discrete group onto a
profinite group (both `p`-parts are `p`-primary components of discrete Tate
groups; the target dual `Ĥ¹(G,A)(p)^∨` is profinite).  The map is *induced by the
pairing* (first conjunct).  It is a **topological** isomorphism — i.e. underlies a
`ContinuousAddEquiv` with the same function — **iff** `Ĥ¹(G,A)(p)` is finite
(second conjunct); this is the genuinely topological `i = 1` subtlety of
`dual:ii-content`.  Proof deferred to `dual-5`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (θ₁(p): alg iso; top iff Ĥ¹(G,A)(p) finite)
theorem thetaOnePrimary_algebraic_iso (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p) :
    ∃ e : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd),
      (∀ (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p))
          (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)),
          (e x) y = thetaOneCts A C fmC hCd (↑x) (↑y))
      ∧ ((∃ et : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
            ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd),
              ⇑et = ⇑e)
          ↔ Finite ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) := by
  -- Machine-checked reduction (dual-5-3): split the `i = 1` p-primary iso into its
  -- two conjuncts.  The algebraic iso + pairing compatibility is the p-primary
  -- five-lemma re-run (`dual-5-3-1`); the finiteness criterion is the genuinely
  -- topological `i = 1` subtlety, whose reverse direction
  -- (`thetaOnePrimary_topological_of_finite`) is fully proved and whose forward
  -- direction is `dual-5-3-2`.
  obtain ⟨e, hcompat⟩ :=
    thetaOnePrimary_pairing_algEquiv A C hA fmC hCd hC hdiv p hp hpG hCp
  refine ⟨e, hcompat, ?_, ?_⟩
  · intro h
    exact thetaOnePrimary_finite_of_topological A C p e h
  · intro hfin
    exact thetaOnePrimary_topological_of_finite A C p e hfin

end TateCohomology
