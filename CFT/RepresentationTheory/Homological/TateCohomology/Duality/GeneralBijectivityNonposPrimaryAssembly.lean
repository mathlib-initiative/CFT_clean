/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimarySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESMapContinuityLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryContinuity


/-!
# General branch, `i ≤ 0`, `p`-primary: bijectivity of `θᵢ(p)` (`dual:abstract` (ii), Step 3)

Blueprint `\label{dual:abstract}` part (ii) / `\label{dual:ii-content}`, **general
case**, `i ≤ 0` (blueprint Step 3), `p`-primary component.  This module houses the
**algebraic bijectivity** `thetaLeZeroPrimaryMap_bijective` of the restricted
`p`-primary adjoint pairing map `thetaLeZeroPrimaryMap` (task `dual-5-1-3-5`), the
capstone of the `dual-5-1-3` subtree.

## Mirrors

This is the `i ≤ 0` `p`-primary mirror of two neighbouring capstones:

* the pos-primary capstone `thetaGeTwoPrimaryMap_bijective`
  (`CFT/Duality/GeneralBijectivityPos.lean`, `dual-5-2-2`); and
* the `i ≤ 0` **non-primary** assembly `thetaLeZeroCts_bijective`
  (`CFT/Duality/GeneralBijectivityNonpos.lean`).

## Proof engine (blueprint Step 3, five lemma on `Hom(-,C)` of a free resolution,
restricted to `p`-parts)

Unlike the pos-primary branch (which first passes to the `p`-power-torsion quotient
`A' = A ⧸ T_{p'}` for the *contravariant* dual short exactness), the `i ≤ 0` branch
runs the five lemma over `A`'s own `ℤ`-free presentation `0 → R → F → A → 0`
(`exists_profiniteFreePresentation`) — exactly as the non-primary `i ≤ 0` assembly
`thetaLeZeroCts_bijective` — because the upper row uses only the *left*-exactness
`groupCohomology.DualLeftExact` of `Hom(-,C)` together with the `\UN`-surjectivity from `hdiv`
(`unSurjHyp_dualSC_of_divisible`), never full short exactness.  Every ladder piece
is the `p`-Sylow-comap / `p`-primary restriction of the corresponding non-primary
piece and is imported by NAME from the extracted budget-safe declarations of
`dual-5-1-3-1/2/3/4` (`GeneralBijectivityNonposPrimary*.lean`), so this module never
`whnf`-unfolds the map/ladder stack in one shot (`ELABORATION.md`).

The middle vertical `Vi.ladderThetaANonposPrimary` is *definitionally*
`thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc` (the bundle `Vi` sets
`hlcA := hlc`, `eSrcA := eSrc`), so the compact-abelian five lemma's
`middle_bijective` closes the goal directly.

The base hypotheses `hC : IsLevelCompact C`, `hdiv : LayerUniversalNormsDivisible C`,
`hp : p.Prime`, `hpG : PInftyDvdCard G p`, `hCp : IsPDivisible C p` are the part-(ii)
`dual:abstract-hypotheses` set, carried unchanged from the pos-primary mirror
`thetaGeTwoPrimaryMap_bijective`.  `hC` and `hdiv` are load-bearing here (the
level-compact Tate upper row and the `\UN`-surjectivity / δ-rung square consume
them); `hpG`/`hCp` are part of the part-(ii) hypothesis set but the `i ≤ 0`
five-lemma engine does not consume them (in contrast to the pos-primary branch,
which needs `hCp` for the contravariant dual short exactness of `Hom(-,C)`).
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Continuity of the recast upper connecting map** (`cf:tate-les-lc`(i) "with
continuous maps").  For a level-compact short exact sequence `S` and `i ≤ 0`, the
connecting map `S.delta (i-1)` recast along `(i-1)+1 = i` is continuous for the
level-compact Tate topologies of the outer corners: `tateδLES_continuous` composed with
the degree-recast `continuous_tateProfinite_eqToHom`.  Extracted from
`thetaLeZeroPrimaryMap_bijective` (its `exactU₃` continuity datum). -/
-- blueprint.tex cf:tate-les-lc (i) (continuity of the connecting map)
theorem continuous_levelCompactSES_delta_recast {A' A A'' : Rep ℤ G}
    (S : ClassFieldTheory.LevelCompactSES A' A A'') (i : ℤ) (hi : i ≤ 0)
    (hd : i - 1 ≤ -1) :
    @Continuous _ _ (tateProfiniteTopologyLC A'' S.hA'' (i - 1) (hd.trans (by norm_num)))
      (tateProfiniteTopologyLC A' S.hA' i hi)
      ⇑((S.delta (i - 1) hd ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom) := by
  have hδ0 := tateδLES_continuous A' A A'' S.i S.j S.hij S.hexact S.hmono
    S.hA' S.hA S.hA'' S.hi S.hj S.hUN (i - 1) hd
  have hcast := continuous_tateProfinite_eqToHom A' S.hA' ((i - 1) + 1) i (by omega) hi
    (by ring)
    (show tateProfinite A' ((i - 1) + 1) = tateProfinite A' i from by
      rw [show (i - 1) + 1 = i from by ring])
  exact @Continuous.comp _ _ _
    (tateProfiniteTopologyLC A'' S.hA'' (i - 1) (hd.trans (by norm_num)))
    (tateProfiniteTopologyLC A' S.hA' ((i - 1) + 1) (by omega))
    (tateProfiniteTopologyLC A' S.hA' i hi)
    _ _ hcast hδ0

open ThetaResolutionVerticalsNonposPrimary in
/-- **Algebraic bijectivity of the restricted map `θᵢ(p)`, `i ≤ 0`** (`dual-5-1-3-5`,
blueprint `dual:abstract` (ii) Step 3).  The underlying map `thetaLeZeroPrimaryMap`
is bijective: the compact-abelian five lemma over the `p`-primary restriction of the
(level-compact) Tate ladder of the `Hom(-,C)`-sequence of a `ℤ`-free presentation
`0 → R → F → A → 0`, with the `ℤ`-free outer corners bijective by the `p`-part
restriction bridge `thetaLeZeroPrimaryMap_bijective_free` and the δ-rung square from
the divisible cup–δ compatibility `prop:profinite-cup-compat` (v'-α) under `N_U C`
divisible (`hdiv`).  This is the sole mathematical content deferred by the
`dual-5-1` glue (`thetaLeZeroPrimary_topological_iso`).

`eSrc` is the canonical projection-compatible profinite incarnation equivalence of
the source (`dual-1-3-2`); `hSrcπ` records its cone-leg law (needed for the
`p`-Sylow-comap upper-row exactness, whose incarnation transport requires the
cone-leg continuity — mirror of the pos-primary `hTgtπ`). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (i≤0 p-primary five-lemma assembly)
theorem thetaLeZeroPrimaryMap_bijective (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    -- **Topology-canonicity datum** (`cf:tate-les-lc`(i) "with continuous maps"):
    -- the upper-row LES-map continuity data are only available for the *canonical*
    -- `homRepLayerTopology` (`isContinuousFixedMap_dualSC_*`, `tateδLES_continuous`),
    -- and `IsLevelCompact.topology` is genuine data, so a free `hlc` is too general.
    -- `hlctop` pins `hlc`'s layer topology to the canonical one; since every other
    -- `IsLevelCompact` field is a `Prop`, this forces `hlc = homRepLevelCompact A C
    -- hA hC` (see the `hlceq` step), making the continuity data supplyable.
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) := by
  -- Length (~155 lines).  Necessary: this is the five-lemma *assembly*; every ladder
  -- field is already cited by name from the extracted `dual-5-1-3-*` lemmas, and the
  -- bulk is data plumbing — the presentation `0 → R → F → A → 0` with its finiteness
  -- instances, the upper-row `LevelCompactSES`, and the two 14-field incarnation
  -- bundles `Vi`/`Vim1`.  Extracted: the `exactU₃` continuity datum
  -- (`continuous_levelCompactSES_delta_recast`, above).  The next extraction would be
  -- a `ThetaResolutionVerticalsNonposPrimary` constructor from a presentation, a new
  -- construction rather than a lemma; not done in the port.  Strategy direct, not
  -- circular.
  classical
  -- `hpG`, `hCp` are part of the statement but unused by this proof (TechDebt.md §21:
  -- an unused hypothesis is silenced by a use, not renamed).
  have _ := hpG
  have _ := hCp
  -- Pin the free `hlc` to the canonical `homRepLevelCompact` structure: only the
  -- `topology` field of `IsLevelCompact` is data; all other fields are `Prop`s, so
  -- proof-irrelevant once the topology is fixed by `hlctop`.
  have hlceq : hlc = homRepLevelCompact A C hA hC := by
    have ht : hlc.topology = homRepLayerTopology A C hA hC := funext hlctop
    cases hlc with
    | mk d t cs t2 tg csm => cases ht; rfl
  subst hlceq
  -- Step 1: a `G`-equivariant f.g. `ℤ`-free presentation `0 → R → F → A → 0`.
  obtain ⟨P⟩ := exists_profiniteFreePresentation A hA
  -- Finiteness / freeness instances for the two `ℤ`-free corners `F = X₂`, `R = X₁`.
  have : Module.Finite ℤ P.sa.X₂ := by
    convert P.finF using 2
  have : Module.Free ℤ P.sa.X₂ := by
    convert P.freeF using 2
  have : Module.Finite ℤ P.sa.X₁ := by
    convert P.finR using 2
  have : Module.Free ℤ P.sa.X₁ := by
    convert P.freeR using 2
  -- Step 2: level-compactness of `Hom(F,C)` and `Hom(R,C)` from `IsLevelCompact C`.
  -- Use the *canonical* `homRepLevelCompact` structures for the `ℤ`-free corners
  -- (not an opaque `homRep_isLevelCompact` witness), so their layer topologies are the
  -- canonical `homRepLayerTopology` by `rfl`; this is what makes the upper-row LES-map
  -- continuity data (`isContinuousFixedMap_dualSC_*`, `tateδLES_continuous`) supplyable.
  let hlcF : IsLevelCompact (homRep P.sa.X₂ C) := homRepLevelCompact P.sa.X₂ C P.hFd hC
  let hlcR : IsLevelCompact (homRep P.sa.X₁ C) := homRepLevelCompact P.sa.X₁ C P.hRd hC
  -- The `ProfiniteFreePresentation` finiteness/freeness fields typed against the
  -- `Rep` module instance `hV2`, bridged across the `Subsingleton (Module ℤ ·)`.
  have i1 : @Module.Finite ℤ (↑P.sa.X₁) Int.instSemiring P.sa.X₁.hV1.toAddCommMonoid
      P.sa.X₁.hV2 := by convert P.finR using 2
  have i2 : @Module.Free ℤ (↑P.sa.X₁) Int.instSemiring P.sa.X₁.hV1.toAddCommMonoid
      P.sa.X₁.hV2 := by convert P.freeR using 2
  have i3 : @Module.Finite ℤ (↑P.sa.X₂) Int.instSemiring P.sa.X₂.hV1.toAddCommMonoid
      P.sa.X₂.hV2 := by convert P.finF using 2
  have i4 : @Module.Free ℤ (↑P.sa.X₂) Int.instSemiring P.sa.X₂.hV1.toAddCommMonoid
      P.sa.X₂.hV2 := by convert P.freeF using 2
  -- The presentation's projection `F ↠ A`, cast along `P.hX₃ : P.sa.X₃ = A`.
  set πA : P.sa.X₂ ⟶ A := P.sa.g ≫ eqToHom P.hX₃ with hπAdef
  have hρπA : P.sa.f ≫ πA = 0 := by
    rw [hπAdef, ← Category.assoc, P.sa.zero, Limits.zero_comp]
  have hSEA : (ShortComplex.mk P.sa.f πA hρπA).ShortExact := by
    have e : P.sa ≅ ShortComplex.mk P.sa.f πA hρπA :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃) (by simp) (by simp [hπAdef])
    exact ShortComplex.shortExact_of_iso e P.hse
  -- The casted presentation `SA : 0 → R → F → A → 0` whose quotient is the
  -- *statement's* `A` (defeq), so the middle ladder node agrees with `θ(A)(p)`.
  set SA : ShortComplex (Rep ℤ G) := ShortComplex.mk P.sa.f πA hρπA with hSAdef
  have : Module.Finite ℤ SA.X₁ := ‹Module.Finite ℤ P.sa.X₁›
  have : Module.Finite ℤ SA.X₂ := ‹Module.Finite ℤ P.sa.X₂›
  have : Module.Free ℤ SA.X₂ := ‹Module.Free ℤ P.sa.X₂›
  have : Module.Finite ℤ SA.X₃ := (inferInstance : Module.Finite ℤ A)
  have : Module.Free ℤ SA.X₁ := ‹Module.Free ℤ P.sa.X₁›
  -- The `\UN`-surjectivity of `(dualSC SA C).g`, in `SA`-spelling.
  have hUN' := @ContinuousCohomology.unSurjHyp_dualSC_of_divisible G _ _ _ _ SA C
      i1 i2 i3 i4
      ((Rep.mono_iff_injective _).1 hSEA.mono_f) hdiv P.U₀
      (fun m g => P.hfixF m g.val g.property) (fun m g => P.hfixR m g.val g.property)
  have hSD' : groupCohomology.DualLeftExact SA C :=
    groupCohomology.dualLeftExact_of_shortExact_source hSEA C
  -- **Upper row of the ladder** (`cf:tate-les-lc`(i)): the level-compact Tate LES
  -- of the contravariant dual sequence `groupCohomology.dualSC SA C`, bundled via the canonical
  -- `dualLevelCompactSES` constructor (`let` so the δ-rung square lines up
  -- definitionally with `sq₂`'s `dualLevelCompactSES …`).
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
  -- Step 3: the two `p`-primary incarnation bundles `Vi` (degree `i`, `A`-corner uses
  -- the statement's `hlc`/`eSrc`) and `Vim1` (degree `i-1`, all corners transported).
  have hi' : i - 1 ≤ 0 := by omega
  have hd : i - 1 ≤ -1 := by omega
  let Vi : ThetaResolutionVerticalsNonposPrimary C fmC hCd p i hi A P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := homRepLevelCompact A C hA hC, hlcF := hlcF, hlcR := hlcR
      eSrcA := eSrc, hSrcπA := hSrcπ
      eSrcF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF i hi).addEquiv
      hSrcπF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF i hi).π_apply
      eSrcR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR i hi).addEquiv
      hSrcπR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR i hi).π_apply }
  let Vim1 : ThetaResolutionVerticalsNonposPrimary C fmC hCd p (i - 1) hi' A P.sa.X₂ P.sa.X₁ :=
    { hAd := P.hAd, hFd := P.hFd, hRd := P.hRd
      ρ := P.sa.f, π := πA, hρπ := hρπA, hSE := hSEA
      hlcA := homRepLevelCompact A C hA hC, hlcF := hlcF, hlcR := hlcR
      eSrcA := (homRepProfiniteTransportGrp A C (homRepLevelCompact A C hA hC) (i - 1) hi').addEquiv
      hSrcπA := (homRepProfiniteTransportGrp A C (homRepLevelCompact A C hA hC) (i - 1) hi').π_apply
      eSrcF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF (i - 1) hi').addEquiv
      hSrcπF := (homRepProfiniteTransportGrp P.sa.X₂ C hlcF (i - 1) hi').π_apply
      eSrcR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR (i - 1) hi').addEquiv
      hSrcπR := (homRepProfiniteTransportGrp P.sa.X₁ C hlcR (i - 1) hi').π_apply }
  -- **The five-lemma ladder** (`dual:abstract`(ii) Step 3): every field cited by
  -- NAME from the extracted budget-safe `p`-primary declarations
  -- (`dual-5-1-3-1/2/3/4`).
  have hlad : ClassFieldTheory.FiveLemmaLadder
      (ladderMapF1NonposPrimary hSES p i hi' Vim1.hlcF Vim1.hlcR Vim1.eSrcF Vim1.eSrcR)
      (ladderMapF2NonposPrimary hSES p i hi hi' hd Vim1.hlcR Vi.hlcA Vim1.eSrcR Vi.eSrcA)
      (ladderMapF3NonposPrimary hSES p i hi Vi.hlcA Vi.hlcF Vi.eSrcA Vi.eSrcF)
      (ladderMapF4NonposPrimary hSES p i hi Vi.hlcF Vi.hlcR Vi.eSrcF Vi.eSrcR)
      (ladderMapGrhoNonposPrimary Vi.ρ (2 - (i - 1)) p)
      (ladderMapG2NonposPrimary (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE Vi.hRd Vi.hFd Vi.hAd
        p i hi)
      (ladderMapGpiNonposPrimary Vi.π (2 - i) p)
      (ladderMapGrhoNonposPrimary Vi.ρ (2 - i) p)
      (Vim1.ladderThetaFNonposPrimary) (Vim1.ladderThetaRNonposPrimary)
      (Vi.ladderThetaANonposPrimary) (Vi.ladderThetaFNonposPrimary)
      (Vi.ladderThetaRNonposPrimary) :=
    { exactU₂ := exactU₂NonposPrimary hSES p hp i hi hi' hd Vim1.hlcF Vim1.hlcR Vi.hlcA
        Vim1.eSrcF Vim1.hSrcπF Vim1.eSrcR Vim1.hSrcπR Vi.eSrcA Vi.hSrcπA
        -- j-map continuity datum: `hSES.j = (dualSC SA C).g`, canonical corners.
        (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
      exactU₃ := exactU₃NonposPrimary hSES p hp i hi hi' hd Vim1.hlcR Vi.hlcA Vi.hlcF
        Vim1.eSrcR Vim1.hSrcπR Vi.eSrcA Vi.hSrcπA Vi.eSrcF Vi.hSrcπF
        -- δ-map continuity datum: `tateδLES_continuous` (using `hSES`'s fields the
        -- connecting map was built from) composed with `continuous_tateProfinite_eqToHom`
        -- for the `(i-1)+1 = i` recast.  The corner topologies match by `rfl` / proof
        -- irrelevance because `Vi.hlcA = homRepLevelCompact A C hA hC = hSES.hA'` and
        -- `Vim1.hlcR = homRepLevelCompact P.sa.X₁ C P.hRd hC = hSES.hA''`.
        (continuous_levelCompactSES_delta_recast hSES i hi hd)
      exactU₄ := exactU₄NonposPrimary hSES p hp i hi Vi.hlcA Vi.hlcF Vi.hlcR
        Vi.eSrcA Vi.hSrcπA Vi.eSrcF Vi.hSrcπF Vi.eSrcR Vi.hSrcπR
        -- ι-map continuity datum: `hSES.i = (dualSC SA C).f`, canonical corners.
        (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
      exactL₂ := Vi.exactL₂NonposPrimary hp
      exactL₃ := Vi.exactL₃NonposPrimary hp
      exactL₄ := Vi.exactL₄NonposPrimary hp
      sq₁ := fun u => by
        rw [ladderMapF1NonposPrimary_eq_ladderMapF4NonposPrimary hSES p i hi' Vim1.hlcF Vim1.hlcR
          Vim1.eSrcF Vim1.eSrcR]
        exact Vim1.ladderSquareJNonposPrimary hSES rfl u
      sq₂ := fun u => ladderSquare2NonposPrimary SA hSEA hSD'
        P.freeR P.finR P.freeF P.finF hC hdiv
        (homRepLevelCompact SA.X₃ C P.hAd hC)
        (homRepLevelCompact SA.X₂ C P.hFd hC)
        (homRepLevelCompact SA.X₁ C P.hRd hC)
        (isContinuousFixedMap_dualSC_f SA C P.hFd P.hAd hC)
        (isContinuousFixedMap_dualSC_g SA C P.hRd P.hFd hC)
        hUN' P.U₀ P.hfixR P.hfixF P.hfixA P.hRd P.hFd P.hAd Vi Vim1 hi' hd u
      sq₃ := fun u => Vi.ladderSquareIotaNonposPrimary hSES rfl u
      sq₄ := fun u => Vi.ladderSquareJNonposPrimary hSES rfl u
      bij₁ := Vim1.ladderThetaFNonposPrimary_bijective hp
      bij₂ := Vim1.ladderThetaRNonposPrimary_bijective hp
      bij₄ := Vi.ladderThetaFNonposPrimary_bijective hp
      bij₅ := Vi.ladderThetaRNonposPrimary_bijective hp }
  -- The middle vertical `θ₃ = Vi.ladderThetaANonposPrimary` is definitionally
  -- `thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc` (`Vi.hlcA = hlc`,
  -- `Vi.eSrcA = eSrc` by the `let` reduction), so the five lemma closes the goal.
  have hmid := hlad.middle_bijective
  rw [ThetaResolutionVerticalsNonposPrimary.ladderThetaANonposPrimary] at hmid
  exact hmid

/-- **Abstract duality theorem, part (ii), `i ≤ 0`** (`dual:abstract`(ii),
`dual:ii-content`).  For a prime `p` with `p^∞ ∣ #G` and `C` `p`-divisible, the
pairing map `θᵢ = thetaLeZeroCts` restricts to a **topological isomorphism**
`θᵢ(p) : Ĥⁱ(G,Hom(A,C))(p) ≃ₜ+ Ĥ²⁻ⁱ(G,A)(p)^∨` on the `p`-primary components
(regime compact → compact).  The source `p`-part is the `p`-Sylow closed subgroup
`tateHomRepPSylow A C p i` of the profinite incarnation of `Ĥⁱ(G,Hom(A,C))`
(`dual-2-2`); the target `p`-part is the `p`-primary component
`AddCommGroup.primaryComponent (TateDisc A (2-i)) p` of the discrete `A`-side Tate
group (`dual-2-2`).  The iso is *induced by the pairing*: `θᵢ(p) x` agrees with
`θᵢ x` on the `p`-primary characters (the compatibility conjunct).

**Relocated here from `CFT/Duality/Abstract.lean`** (task `dual-5-1`), mirroring the
`i ≥ 2` relocation of `thetaGeTwoPrimary_topological_iso` to
`CFT/Duality/GeneralBijectivityPos.lean` (`dual-5-2-2-4`): proving it in `Abstract`
would be a ladder-import cycle, since its bijectivity input
`thetaLeZeroPrimaryMap_bijective` (above, `dual-5-1-3-5`) consumes the nonpos
`p`-primary rows, which transitively `import TateCohomology.Abstract`.

Assembly (`dual-5-1`): the forward continuity of `θᵢ` (`thetaLeZero_continuous`,
`dual-1-3-1`, needs `hC`+`hlctop`) and the `p`-primary five-lemma bijectivity
(`thetaLeZeroPrimaryMap_bijective`, above, needs `hC`+`hdiv`) are fed into the
compact → compact packaging lemma `thetaLeZeroPrimary_iso_of_bijective`
(`dual-5-1-1`), which produces the `≃ₜ+` and discharges the compatibility
conjunct by `rfl`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (θᵢ(p) topological iso, i ≤ 0)
theorem thetaLeZeroPrimary_topological_iso (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    -- `hC` (`IsLevelCompact C`) and `hlctop` are the part-(i) base hypotheses carried
    -- unchanged into part (ii) (`dual:abstract`, "base hypotheses of part (i)"): the
    -- bijectivity `thetaLeZeroPrimaryMap_bijective` (dual-5-1-3-5) needs `hC`, and
    -- forward continuity `thetaLeZero_continuous` (dual-1-3-1) needs `hC`+`hlctop`.
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    -- `eSrc` must be the canonical projection-compatible incarnation equiv (dual-1-3-2):
    -- the topological iso only holds for the continuous incarnation, not a bare `≃+`.
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    ∃ e : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom)
        ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd),
      ∀ (x : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom))
        (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)),
        (e x) y = thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) (↑y) :=
  thetaLeZeroPrimary_iso_of_bijective A C fmC hCd p i hi hlc eSrc
    (thetaLeZero_continuous A C fmC hCd hA hC i hi hlc hlctop eSrc hSrcπ)
    (thetaLeZeroPrimaryMap_bijective A C hA fmC hCd hC hdiv p hp hpG hCp i hi hlc hlctop eSrc
      hSrcπ)

end TateCohomology
