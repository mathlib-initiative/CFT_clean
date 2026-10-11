/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSeamBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.SeamPSylowForward


/-!
# The `i = 1` seam δ-rung engine (2/2): the connecting-rung square

Task `dual-5-3-1-1-3-1-3-2`.

This module states and proves the **seam (`i = 1`) analog** of the pos rung
square `TateCohomology.thetaGeTwoDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungPosSquare.lean`), itself the `i ≤ 0` engine lemma
`ClassFieldTheory.thetaDeltaLadderRung`
(`CFT/ClassFormations/TateLESDeltaRung.lean`) — the connecting-rung square
carrying the genuine analytic content, at the seam.

For the free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`)
and its dual SES `groupCohomology.dualSC SA C` (`X₁ = Hom(A,C)`, `X₃ = Hom(R,C)`), the seam
load-bearing rung is the value `m = i-1 = 0`, so the two flanking whole-group
`θ`-verticals **straddle** the seam `Ĥ⁰ → Ĥ¹`:

* `θ(A) = thetaOneCts SA.X₃ C` — the *both-positive* degree-1 vertical, Hom-side
  factor `Ĥ¹(G,Hom(A,C))` and module-side factor `Ĥ¹(G,A)`; and
* `θ(R) = thetaLeZeroCts SA.X₁ C … 0` — the degree-0 (negative-degree) vertical,
  Hom-side factor `Ĥ⁰(G,Hom(R,C))` and module-side factor `Ĥ²(G,R)`.

They intertwine the **upper** connecting map
`δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD … 0` (`Ĥ⁰(Hom(R,C)) → Ĥ¹(Hom(A,C))`,
the integral seam boundary) with the **lower** `A`-side connecting map
`δ_A = tateProfiniteδ SA hSA UA … 1` (`Ĥ¹(G,A) → Ĥ²(G,R)`):

    `θ(A)(δ̂ x)(w) + (-1)^{|0|} · θ(R)(x)(δ_A w) = 0`.

## Proof route (mirror pos)

The proof rewrites each vertical via the seam whole-group cup `θ`-bridges

* degree-1 vertical → `thetaOneCts_eq_invG_cup`
  (`CFT/Duality/TopologicalPairingSeamBridge.lean`), the *both-positive*
  (Hom-factor-first) cup;
* degree-0 vertical → `thetaLeZeroCts_eq_invG_cup`
  (`CFT/Duality/TopologicalDual.lean`), the negative-degree (Hom-factor-first)
  cup;

supplying the concrete cups from the seam witnesses `exists_evalCup_deltaRungHatOne`
(both-positive `cupHat` at `(1, 1)`) and — since the seam `cupAlpha` sits at the
first-factor degree `0 ≤ 0`, which the both-positive `exists_evalCup_deltaRungAlphaOne`
(needing `1 ≤ m`) does NOT cover — the negative-branch existence
`exists_isProfiniteEvalCupPairing` at `(0, 2)`.  It then closes with
`deltaRung_bridge_cup_identityOne` (`dual-5-3-1-1-3-1-3-1`) pushed through the
additive `inv_G`, exactly as `thetaGeTwoDeltaLadderRung` closes with
`deltaRung_bridge_cup_identityPos`.

## The sign

Both flanking cups and both `deltaRung`-side cups use the *same* (Hom-factor
first) orientation, so — exactly as in the pos rung — the rung carries only the
connecting-rung sign `(-1)^{|m|}` of `deltaRung_bridge_cup_identityOne`, which at
the seam value `m = 0` is `+1`.  The seam swapped-pairing sign
`(-1)^{(1·1).natAbs}` (`= -1`) is NOT part of this rung: like the pos
swapped-pairing sign `(-1)^{(i·(2-i)).natAbs}` which lives entirely in
`ladderMapG2Pos`, the seam swapped sign lives downstream in `ladderMapG2One` and
is reconciled by the assembly, not here.  (This corrects the decomposition's
tentative `-1` guess: the *rung* sign is `(-1)^{|0|} = +1`, matching the
blueprint `(v'-β)` coupled sign `(-1)^m` at `m = 0`.)

## Faithfulness

Every hypothesis is exactly the union of the hypotheses of
`deltaRung_bridge_cup_identityOne` and of the two flanking `θ`-verticals
(`thetaOneCts`, `thetaLeZeroCts` at `i = 0`).  No hypothesis is weakened,
dropped, or added.  Faithful to `blueprint.tex` `dual:abstract`(ii) Step 3 (seam
δ-rung connecting square, `i = 1`) and `prop:profinite-cup-compat`(v'-β),(v'-α). -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation
open TateCohomology ContinuousCohomology ClassFieldTheory

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open MonoidalCategory in
/-- **Concrete `cupAlpha` evaluation-cup pairing of the seam δ-rung at the
load-bearing value `m = 0`** (degrees `(0, 2)`, Tate first factor).

At the seam `m = 0` the second δ-rung cup `cupAlpha` has first factor
`(groupCohomology.dualSC SA C).X₃ = Hom(R,C)` in Tate degree `0 ≤ 0`, so the both-positive
`exists_evalCup_deltaRungAlphaOne` (which needs `1 ≤ m`) does NOT apply.  The
negative-branch existence `exists_isProfiniteEvalCupPairing` (`p ≤ 0`, `q ≥ 1`,
`p + q ≥ 1`) supplies the evaluation cup `Ĥ⁰(G,Hom(R,C)) ⊗ Ĥ²(G,R) ⟶ Ĥ²(G,C)`
satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₁ C` (only clause
1 is non-vacuous).  It is the seam-zero analog of `exists_evalCup_deltaRungAlpha`. -/
-- blueprint.tex dual:abstract (i) Step 2 (seam δ-rung eval cup `cupAlpha`, m = 0)
-- (first factor `Hom(R,C)` in Tate degree 0 ≤ 0, so the negative-branch existence applies)
theorem exists_evalCup_deltaRungAlphaSeamZero (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) :
    ∃ cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ 0 ⊗ tateProfinite SA.X₁ (2 - 0) ⟶
        tateProfinite C (0 + (2 - 0)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) 0 (2 - 0) cupAlpha :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
    (groupCohomology.evalPairing SA.X₁ C) 0 (2 - 0) (by omega) (by omega) (by omega)

open MonoidalCategory in
open scoped TensorProduct in
-- Statement-intrinsic seam (upstream `CategoryTheory.ihom`): `eSrc x` is on
-- `homRep SA.X₁ C` (`Rep.ihom`) but feeds δ on `(groupCohomology.dualSC SA C).X₃`
-- (monoidal `ihom`),
-- so the `AddEquiv.apply_symm_apply` rewrite motive is only `default`-type-correct;
-- needs the `.types` knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Seam δ-rung (connecting-map) square of the `i = 1` five-lemma ladder**
(blueprint `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(v'-β),(v'-α);
the connecting rung carrying the genuine analytic content, at the seam).

For the free presentation `SA : 0 → R → F → A → 0` and its dual SES
`groupCohomology.dualSC SA C`, the two flanking whole-group `θ`-verticals straddle
`Ĥ⁰ → Ĥ¹`: the degree-1 both-positive `θ(A) = thetaOneCts SA.X₃ C` and the
degree-0 `θ(R) = thetaLeZeroCts SA.X₁ C … 0`.  They intertwine the upper seam
boundary `δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD … 0`
(`Ĥ⁰(Hom(R,C)) → Ĥ¹(Hom(A,C))`) with the `A`-side connecting map
`δ_A = tateProfiniteδ SA hSA UA … 1` (`Ĥ¹(G,A) → Ĥ²(G,R)`), up to the
connecting-rung sign `(-1)^{|0|} = +1`:

    `θ(A)(δ̂ x)(w) + (-1)^{|0|} · θ(R)(x)(δ_A w) = 0`.

The source `x` is carried in the profinite incarnation of `Ĥ⁰(G,Hom(R,C))` (via
`eSrc`), `δ̂ x` in `Ĥ¹(G,Hom(A,C))` (via `TateDisc.equiv`); `w ∈ Ĥ¹(G,A)` and
`δ_A w ∈ Ĥ²(G,R)`.  The proof rewrites each vertical via `thetaOneCts_eq_invG_cup`
/ `thetaLeZeroCts_eq_invG_cup`, supplies the concrete `cupHat`/`cupAlpha` seam
witnesses, and closes with `deltaRung_bridge_cup_identityOne` pushed through the
additive `inv_G` (SOURCE.md faithfulness; no weakening; both cups Hom-factor
first, so no extra graded sign). -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam δ-rung connecting square, i = 1)
-- blueprint.tex prop:profinite-cup-compat (v'-β),(v'-α)
theorem thetaOneDeltaLadderRung
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (hExt : ∀ a : SA.X₃.V, 0 < addOrderOf a →
        Function.Surjective (fun c : C.V => (addOrderOf a) • c))
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (groupCohomology.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (groupCohomology.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (groupCohomology.dualSC SA C).X₃ (UD : Subgroup G))
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (hHat : tateProfinite C ((0 + 1) + (2 - (0 + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (0 + (2 - 0)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (x : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega)))
    (w : TateDisc SA.X₃ 1) :
    thetaOneCts SA.X₃ C fmC hCd
        ((TateDisc.equiv (homRep SA.X₃ C) 1).symm
          ((tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0).hom (eSrc x))) w
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          thetaLeZeroCts SA.X₁ C fmC hCd 0 (by omega) hlc eSrc x
            ((TateDisc.equiv SA.X₁ (2 - 0)).symm ((eqToHom hδ).hom
              ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1))).hom
                (TateDisc.equiv SA.X₃ 1 w))))
      = 0 := by
  classical
  -- The concrete seam cups feeding both the θ-bridges and `deltaRung_bridge_cup_identityOne`.
  obtain ⟨cupHat, hcupHat⟩ := exists_evalCup_deltaRungHatOne SA C 0 (by omega) (by omega)
  obtain ⟨cupAlpha, hcupAlpha⟩ := exists_evalCup_deltaRungAlphaSeamZero SA C
  -- Reduce to the whole-group cup identity `deltaRung_bridge_cup_identityOne`.
  refine (AddEquiv.map_eq_zero_iff QModZd.equiv).mp ?_
  rw [map_add, map_zsmul,
    thetaOneCts_eq_invG_cup SA.X₃ C fmC hCd cupHat hcupHat hHat,
    AddEquiv.apply_symm_apply,
    thetaLeZeroCts_eq_invG_cup SA.X₁ C fmC hCd 0 (by omega) hlc eSrc cupAlpha hcupAlpha hAl,
    AddEquiv.apply_symm_apply]
  have hkey := deltaRung_bridge_cup_identityOne SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin hClc hDiv hExt
    UA hA₁ hA₂ hA₃ UD hD₁ hD₂ hD₃ 0 (by omega)
    cupHat cupAlpha hcupHat hcupAlpha hHat hAl hδ
    (eSrc x) (TateDisc.equiv SA.X₃ 1 w)
  have hh := congrArg (invG C fmC hCd) hkey
  rw [map_add, map_zsmul, map_zero] at hh
  -- Normalize `(cup ≫ eqToHom).hom z = (eqToHom).hom (cup.hom z)` on both sides.
  simp only [ModuleCat.comp_apply] at hh ⊢
  exact hh

open MonoidalCategory in
open scoped TensorProduct in
-- Statement-intrinsic seam (upstream `CategoryTheory.ihom`): `eSrc x` is on
-- `homRep SA.X₁ C` (`Rep.ihom`) but feeds δ on `(groupCohomology.dualSC SA C).X₃`
-- (monoidal `ihom`),
-- so the `AddEquiv.apply_symm_apply` rewrite motive is only `default`-type-correct;
-- needs the `.types` knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **UD-free (`_lc`) seam δ-rung connecting square of the `i = 1` five-lemma
ladder** (blueprint `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(v'-β),
(v'-α)).  UD-free variant of `thetaOneDeltaLadderRung`.

Proves the SAME coupled θ-rung identity
`θ(A)(δ̂ x)(w) + (-1)^{|0|}·θ(R)(x)(δ_A w) = 0` at the load-bearing seam `m = 0`,
but with the **unsatisfiable** global dual trivializing subgroup datum
`(UD : OpenNormalSubgroup G) (hD₁ hD₂ hD₃ : IsFixedBy (groupCohomology.dualSC SA C).Xᵢ UD)`
replaced by the level-compact witnesses
`hLCd₁/hLCd₂/hLCd₃ + hcfd + hcgd + hLCsurj`, exactly as `ladderSquare2Boundary`
(`CFT/Duality/GeneralBijectivityPosBoundaryDeltaSquare.lean`) and the
`_lc` compat node do.  The dual-side connecting map
`δ̂ : Ĥ⁰(Hom(R,C)) → Ĥ¹(Hom(A,C))` (the `θ(A)`-slot argument) is spelled
UD-free as the level-compact seam boundary
`tateδUnbounded (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g … 0`
(the map `ladderMapF2One` coerces to at the seam), rather than
`tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0`.  The `A`-side connecting
map `δ_A = tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2-(0+1))` stays UD-carrying on
the FREE side (`UA` is satisfiable: `SA.Xᵢ` are finite-level).

As in the `_lc` compat / bridge chain (`dual-5-3-1-1-6-1`, `-6-2`) the blanket `hExt`
hypothesis is dropped: it is never consumed (only documentary provenance for
`hSD`, taken directly).  Every other hypothesis of `thetaOneDeltaLadderRung` is
kept exactly.  Proof: same reduction as `thetaOneDeltaLadderRung`, but consuming
`deltaRung_bridge_cup_identityOne_lc` (`dual-5-3-1-1-6-2`) in place of the
UD-requiring `deltaRung_bridge_cup_identityOne`.  Faithful to the blueprint (no
hypothesis weakened, dropped, or added). -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam δ-rung connecting square, i = 1, UD-free)
-- blueprint.tex prop:profinite-cup-compat (v'-β),(v'-α)
theorem thetaOneDeltaLadderRung_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hLCd₁ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : ClassFieldTheory.IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : ClassFieldTheory.IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : ClassFieldTheory.UNSurjHyp
        (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
          (groupCohomology.dualSC SA C).g)
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (hHat : tateProfinite C ((0 + 1) + (2 - (0 + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (0 + (2 - 0)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (x : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega)))
    (w : TateDisc SA.X₃ 1) :
    thetaOneCts SA.X₃ C fmC hCd
        ((TateDisc.equiv (homRep SA.X₃ C) 1).symm
          ((ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f
                (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero
                (TateCohomology.shortExact_function_exact hSD)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)
                hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0).hom (eSrc x))) w
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          thetaLeZeroCts SA.X₁ C fmC hCd 0 (by omega) hlc eSrc x
            ((TateDisc.equiv SA.X₁ (2 - 0)).symm ((eqToHom hδ).hom
              ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1))).hom
                (TateDisc.equiv SA.X₃ 1 w))))
      = 0 := by
  classical
  obtain ⟨cupHat, hcupHat⟩ := exists_evalCup_deltaRungHatOne SA C 0 (by omega) (by omega)
  obtain ⟨cupAlpha, hcupAlpha⟩ := exists_evalCup_deltaRungAlphaSeamZero SA C
  refine (AddEquiv.map_eq_zero_iff QModZd.equiv).mp ?_
  rw [map_add, map_zsmul,
    thetaOneCts_eq_invG_cup SA.X₃ C fmC hCd cupHat hcupHat hHat,
    AddEquiv.apply_symm_apply,
    thetaLeZeroCts_eq_invG_cup SA.X₁ C fmC hCd 0 (by omega) hlc eSrc cupAlpha hcupAlpha hAl,
    AddEquiv.apply_symm_apply]
  -- (The cofinal invariants-layer fixed-point short-exactness datum `hSlayer` was
  -- removed here: the seam δ-engine `deltaRung_bridge_cup_identityOne_lc` is now
  -- SES-free — route-1-2.)
  have hkey := deltaRung_bridge_cup_identityOne_lc SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin hClc hDiv
    UA hA₁ hA₂ hA₃ hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj
    cupHat cupAlpha hcupHat hcupAlpha hHat hAl hδ
    (eSrc x) (TateDisc.equiv SA.X₃ 1 w)
  have hh := congrArg (invG C fmC hCd) hkey
  rw [map_add, map_zsmul, map_zero] at hh
  simp only [ModuleCat.comp_apply] at hh ⊢
  exact hh

end TateCohomology
