/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungPos


/-!
# The pos (`i ≥ 2`) δ-rung engine (2/2): the connecting-rung square

Task `dual-5-2-2-3-1-3-2`.

This module states and proves the **pos analog** of the `i ≤ 0` engine lemma
`ClassFieldTheory.thetaDeltaLadderRung`
(`CFT/ClassFormations/TateLESDeltaRung.lean`) — the connecting-rung square
carrying the genuine analytic content, in the pos regime.

For the free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`)
and its dual SES `groupCohomology.dualSC SA C` (`X₁ = Hom(A,C)`, `X₃ = Hom(R,C)`), the two
whole-group `θ`-verticals

* `θ(A) = thetaGeTwoCts SA.X₃ C … (m+1)` at degree `m+1 = i ≥ 3` (target
  `Ĥ²⁻ⁱ(G,A)`, `2-i ≤ 0`), and
* `θ(R) = thetaGeTwoCts SA.X₁ C … m` at degree `m = i-1 ≥ 2` (target
  `Ĥ³⁻ⁱ(G,R)`, `2-m = 3-i ≤ 0`),

intertwine the **upper** connecting map `δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) … m`
(`Ĥⁱ⁻¹(Hom(R,C)) → Ĥⁱ(Hom(A,C))`) with the **lower** `A`-side connecting map
`δ_A = tateProfiniteδ SA … (2-(m+1))` (`Ĥ²⁻ⁱ(G,A) → Ĥ³⁻ⁱ(G,R)`), up to the fixed
blueprint sign `(-1)^{|m|}`:

    `θ(A)(δ̂ x)(w) + (-1)^{|m|} · θ(R)(x)(δ_A w) = 0`.

The proof rewrites each vertical via the whole-group pos swapped-cup bridge
`thetaGeTwoCts_eq_invG_swappedCup`
(`CFT/Duality/TopologicalPairingSwappedBridge.lean`) into `inv_G(swapped cup)` and
closes with the bridge-degree pos cup–δ identity `deltaRung_bridge_cup_identityPos`
(`dual-5-2-2-3-1-3-1`) pushed through the additive `inv_G`.  Because the pos
swapped cup and the `deltaRung`-side cups share the same (Hom-factor first)
orientation, the bridge identity carries NO extra graded sign here; the
swapped-pairing sign `(-1)^{(i·(2-i)).natAbs}` lives entirely in `ladderMapG2Pos`
and is reconciled by the downstream five-lemma square `ladderSquare2Pos`
(`dual-5-2-2-3-3`), exactly as neg `ladderSquare2` reduces to `thetaDeltaLadderRung`.

## Regime

The `R`-corner vertical `θ(R)` runs at degree `m = i-1`, requiring `2 ≤ m`
(i.e. `i ≥ 3`) for `thetaGeTwoCts`; the boundary `i = 2` (target degree
`3-i = 1`, a discrete corner) is a different corner shape handled separately by
the assembly (`ladderMapG2Pos` doc).

## Faithfulness

Every hypothesis is exactly the union of the hypotheses of
`deltaRung_bridge_cup_identityPos` and of the two `thetaGeTwoCts` verticals.  No
hypothesis is weakened, dropped, or added.  Faithful to `blueprint.tex`
`dual:abstract`(ii) / `dual:ii-content` Step 3 and `prop:profinite-cup-compat`(v'-β). -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation
open TateCohomology ContinuousCohomology ClassFieldTheory

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open MonoidalCategory in
open scoped TensorProduct in
-- BUMP (A.1): the `AddEquiv.apply_symm_apply` rewrite motive carries the swapped cup at
-- `(m + 1)`/`(2 - (m + 1))` degrees, `default`-defeq only; needs the `.types` knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Pos δ-rung (connecting-map) square of the `i ≥ 2` five-lemma ladder**
(blueprint `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(v'-β); the
connecting rung carrying the genuine analytic content, pos regime).

For the free presentation `SA : 0 → R → F → A → 0` and its dual SES
`groupCohomology.dualSC SA C`, the two whole-group `θ`-verticals intertwine the upper
universal-norm snake connecting map `δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) … m`
(`Hom(-,C)`-side, degree `m = i-1 ≥ 2`, `Ĥⁱ⁻¹(Hom(R,C)) → Ĥⁱ(Hom(A,C))`) with the
`A`-side connecting map `δ_A = tateProfiniteδ SA … (2-(m+1))`
(`Ĥ²⁻ⁱ(G,A) → Ĥ³⁻ⁱ(G,R)`, degree `2-i ≤ 0`), up to the fixed blueprint sign
`(-1)^{|m|}`:

    `θ(A)(δ̂ x)(w) + (-1)^{|m|} · θ(R)(x)(δ_A w) = 0`.

`θ(A)` runs at degree `m+1` and `θ(R)` at degree `m`.  The `A`-side element `w` is
carried at the profinite incarnation of the target `Ĥ²⁻ⁱ(G,A)` via `eTgtA`; its
`δ_A`-image is carried at the profinite incarnation of `Ĥ³⁻ⁱ(G,R)` via `eTgtR3`.
The proof rewrites each vertical via `thetaGeTwoCts_eq_invG_swappedCup` and closes
with `deltaRung_bridge_cup_identityPos` pushed through the additive `inv_G`
(SOURCE.md faithfulness; no weakening). -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos δ-rung connecting square)
-- blueprint.tex prop:profinite-cup-compat (v'-β)
theorem thetaGeTwoDeltaLadderRung
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (hLCd₁ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : ClassFieldTheory.IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : ClassFieldTheory.IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : ClassFieldTheory.UNSurjHyp
        (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m : ℤ) (hm : 2 ≤ m)
    (hjA : (2 : ℤ) - (m + 1) ≤ 0) (hjR : (2 : ℤ) - m ≤ 0)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - (m + 1)) hjA)
        ≃+ ↥(tateProfinite SA.X₃ (2 - (m + 1))))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - (m + 1)) hjA)),
        (tateProfiniteπ SA.X₃ (2 - (m + 1)) hjA U) (eTgtA (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram SA.X₃ (2 - (m + 1)) hjA ⋙ forget₂ FiniteGrp ProfiniteGrp)
                U a)
    (eTgtR3 : Additive ↥(tateProfiniteProfiniteGrp SA.X₁ (2 - m) hjR)
        ≃+ ↥(tateProfinite SA.X₁ (2 - m)))
    (hTgtπR3 : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp SA.X₁ (2 - m) hjR)),
        (tateProfiniteπ SA.X₁ (2 - m) hjR U) (eTgtR3 (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram SA.X₁ (2 - m) hjR ⋙ forget₂ FiniteGrp ProfiniteGrp)
                U a)
    (hHat : tateProfinite C ((m + 1) + (2 - (m + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (m + (2 - m)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (m + 1)) + 1) = tateProfinite SA.X₁ (2 - m))
    (x : TateDisc (homRep SA.X₁ C) m)
    (w : Additive ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - (m + 1)) hjA)) :
    thetaGeTwoCts SA.X₃ C fmC hCd (m + 1) (by omega) hjA eTgtA hTgtπA
        ((TateDisc.equiv (homRep SA.X₃ C) (m + 1)).symm
          ((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
              hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete m (by omega)).hom
            (TateDisc.equiv (homRep SA.X₁ C) m x))) w
      + ((-1 : ℤ) ^ m.natAbs) •
          thetaGeTwoCts SA.X₁ C fmC hCd m (by omega) hjR eTgtR3 hTgtπR3 x
            (eTgtR3.symm ((eqToHom hδ).hom
              ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (m + 1))).hom (eTgtA w))))
      = 0 := by
  classical
  -- The two hardcoded whole-group swapped cups (Hom-factor first orientation) the
  -- pos θ-bridge `thetaGeTwoCts_eq_invG_swappedCup` produces on each vertical.
  set cupHat := ContinuousCohomology.profiniteCupSwapped (homRep SA.X₃ C) SA.X₃ C
    (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) (by omega) hjA
    (by omega) with hcupHatdef
  set cupAlpha := ContinuousCohomology.profiniteCupSwapped (homRep SA.X₁ C) SA.X₁ C
    (groupCohomology.evalPairing SA.X₁ C) m (2 - m) (by omega) hjR (by omega) with hcupAlphadef
  -- Their `IsProfiniteEvalCupPairing` witnesses (only clause 2 is non-vacuous, by `rfl`).
  have hcupHat : ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁
      SA.X₃ C
      (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat := by
    rw [hcupHatdef]
    refine ⟨fun hp' _ _ => absurd hp' (by omega), fun _ _ _ => rfl,
      fun _ hq' _ => absurd hq' (by omega)⟩
  have hcupAlpha : ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃
      SA.X₁ C
      (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha := by
    rw [hcupAlphadef]
    refine ⟨fun hp' _ _ => absurd hp' (by omega), fun _ _ _ => rfl,
      fun _ hq' _ => absurd hq' (by omega)⟩
  -- Reduce to the whole-group cup identity `deltaRung_bridge_cup_identityPos`.
  apply QModZd.equiv.injective
  rw [map_add, map_zsmul, map_zero,
    thetaGeTwoCts_eq_invG_swappedCup SA.X₃ C fmC hCd (m + 1) (by omega) hjA eTgtA hTgtπA hHat,
    AddEquiv.apply_symm_apply,
    thetaGeTwoCts_eq_invG_swappedCup SA.X₁ C fmC hCd m (by omega) hjR eTgtR3 hTgtπR3 hAl,
    AddEquiv.apply_symm_apply]
  have hkey := deltaRung_bridge_cup_identityPos SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin hClc hDiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj
    UA hA₁ hA₂ hA₃ m
    (by omega) cupHat cupAlpha hcupHat hcupAlpha hHat hAl hδ
    (TateDisc.equiv (homRep SA.X₁ C) m x) (eTgtA w)
  have hh := congrArg (invG C fmC hCd) hkey
  rw [map_add, map_zsmul, map_zero] at hh
  -- Normalize `(cup ≫ eqToHom).hom z = (eqToHom).hom (cup.hom z)` on both sides.
  simp only [ModuleCat.comp_apply] at hh ⊢
  exact hh

end TateCohomology
