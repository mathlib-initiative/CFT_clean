/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungPosSquare

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# The pos δ-rung `sq₂` upper-snake bridge `f₂ = δ̂` (`dual-5-2-2-3-3-1`)

This module provides the **RHS identification** for the pos, `p`-primary δ-rung
connecting square `ladderSquare2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquare.lean`): the value of the upper
θ-vertical `ladderThetaAPos` on the upper connecting rung `ladderMapF2Pos u`,
evaluated at an `A`-corner point `w`, equals the first (`TA`) summand consumed by the
δ-rung engine `thetaGeTwoDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungPosSquare.lean`).

## The connecting-map identification `f₂ = δ̂`

The upper connecting rung `ladderMapF2Pos` is the `p`-primary restriction of the
abstractly-packaged unbounded Tate connecting map `tateδUnbounded dS.i dS.j …`
(over the abstract level-compact SES bundle `dS`), reindexed across `(i-1)+1 = i`.
The engine instead consumes the level-compact Tate LES connecting map
`tateProfiniteδ (groupCohomology.dualSC SA C) …` of the *concrete* internal-Hom dual SES.  The
core content of this file is the two-step reconciliation of those connecting maps:

* `tateδUnbounded_pos_eq_tateProfiniteδ` — the *positive-range* unbounded connecting
  map agrees with `tateProfiniteδ` on the short complex built from the SES data.
  This is a general (`dS`-independent) fact: the positive branch of `tateδUnbounded`
  is `tateδPosGen` (`tateδUnbounded_pos`), which is definitionally the discrete
  presentation `tateProfiniteδPosDisc`, reconciled with the finality presentation
  `tateProfiniteδPos` by `tateProfiniteδPosDisc_eq_δPos` and thence to
  `tateProfiniteδ` by `tateProfiniteδ_pos`.
* transport `dS ↝ groupCohomology.dualSC SA C` across the map equalities `hdSi`, `hdSj` (the
  short complexes are equal by `ShortComplex` η once the maps are substituted).

## Main statement

* `ladderThetaAPos_ladderMapF2Pos_apply` — `θ₃(f₂ u)(w) = engine TA summand`.
  Stated for `hi2 : 2 ≤ i` (the body only needs `2 ≤ i`, `2 - i ≤ 0`, `1 ≤ i-1`),
  so it doubles as the `i = 2` boundary δ-square RHS bridge (`dual-5-2-2-5-3-2`).

Blueprint `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(v'-α).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Transport of `tateProfiniteδ` across an equality of short complexes.**  Two
propositionally-equal short complexes (with defeq objects, so the source and target
Tate groups agree) have heterogeneously-equal connecting maps; the `IsFixedBy`
witnesses are proof-irrelevant, so any choice on either side works. -/
-- blueprint.tex cf:tate-les-lc (ii) (δ transport along a ShortComplex equality)
private lemma tateProfiniteδ_congr {S T : ShortComplex (Rep ℤ G)} (hST : S = T)
    (hS : S.ShortExact) (hT : T.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (h₁' : IsFixedBy T.X₁ (U₀ : Subgroup G)) (h₂' : IsFixedBy T.X₂ (U₀ : Subgroup G))
    (h₃' : IsFixedBy T.X₃ (U₀ : Subgroup G)) (n : ℤ) :
    HEq (tateProfiniteδ S hS U₀ h₁ h₂ h₃ n) (tateProfiniteδ T hT U₀ h₁' h₂' h₃' n) := by
  subst hST; rfl

/-- **Transport of `tateProfiniteδPosDisc` across an equality of short complexes.**
UD-free analog of `tateProfiniteδ_congr`: two propositionally-equal short complexes
(with defeq objects) have heterogeneously-equal UD-free positive-degree discrete
connecting maps; the `IsDiscrete` witnesses are proof-irrelevant. -/
-- blueprint.tex cf:tate-les-lc (ii) (δPosDisc transport along a ShortComplex equality)
private lemma tateProfiniteδPosDisc_congr {S T : ShortComplex (Rep ℤ G)} (hST : S = T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (hd₁' : IsDiscrete T.X₁) (hd₂' : IsDiscrete T.X₂) (hd₃' : IsDiscrete T.X₃)
    (n : ℤ) (hn : 1 ≤ n) :
    HEq (tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ n hn)
      (tateProfiniteδPosDisc T hT hd₁' hd₂' hd₃' n hn) := by
  subst hST; rfl

/-- **The positive-range unbounded connecting map is the level-compact Tate LES
connecting map.**  For `n ≥ 1`, the abstractly-packaged unbounded connecting map
`tateδUnbounded` of a level-compact SES bundle `S` agrees with `tateProfiniteδ` on
the short complex `ShortComplex.mk S.i S.j S.hij`.  Both are the same colimit
connecting homomorphism presented differently: `tateδUnbounded_pos` reduces the
left side to `tateδPosGen` (definitionally the discrete presentation
`tateProfiniteδPosDisc`), and `tateProfiniteδPosDisc_eq_δPos` together with
`tateProfiniteδ_pos` identify the right side with `tateProfiniteδPos`. -/
-- blueprint.tex cf:tate-les-lc (ii) (positive connecting map = level-compact δ)
theorem tateδUnbounded_pos_eq_tateProfiniteδ
    {A' A A'' : Rep ℤ G} (S : LevelCompactSES A' A A'')
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy A' (U₀ : Subgroup G)) (h₂ : IsFixedBy A (U₀ : Subgroup G))
    (h₃ : IsFixedBy A'' (U₀ : Subgroup G))
    (n : ℤ) (hn : 1 ≤ n) :
    tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE n
      = tateProfiniteδ (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ n := by
  rw [tateProfiniteδ_pos (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ n hn,
    ← ContinuousCohomology.tateProfiniteδPosDisc_eq_δPos (ShortComplex.mk S.i S.j S.hij) hSE
        S.hA'.isDiscrete S.hA.isDiscrete S.hA''.isDiscrete U₀ h₁ h₂ h₃ n hn,
    tateδUnbounded_pos S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE n hn]
  rfl

/-- **The positive-range unbounded connecting map is the UD-free discrete Tate LES
connecting map.**  UD-free analog of `tateδUnbounded_pos_eq_tateProfiniteδ`: for
`n ≥ 1`, the abstractly-packaged unbounded connecting map `tateδUnbounded` of a
level-compact SES bundle `S` agrees with the whole-module-free discrete
connecting map `tateProfiniteδPosDisc` on the short complex
`ShortComplex.mk S.i S.j S.hij`.  This needs NO trivializing subgroup `U₀`: the
positive branch of `tateδUnbounded` is `tateδPosGen` (`tateδUnbounded_pos`), which
is *definitionally* the discrete presentation `tateProfiniteδPosDisc` (the
discreteness witnesses are proof-irrelevant).  This is exactly the reconciliation
the pos δ-rung engine consumes now that it is stated UD-free. -/
-- blueprint.tex cf:tate-les-lc (ii) (positive connecting map = UD-free discrete δ)
theorem tateδUnbounded_pos_eq_tateProfiniteδPosDisc
    {A' A A'' : Rep ℤ G} (S : LevelCompactSES A' A A'')
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (hd₁ : IsDiscrete A') (hd₂ : IsDiscrete A) (hd₃ : IsDiscrete A'')
    (n : ℤ) (hn : 1 ≤ n) :
    tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE n
      = tateProfiniteδPosDisc (ShortComplex.mk S.i S.j S.hij) hSE hd₁ hd₂ hd₃ n hn := by
  rw [tateδUnbounded_pos S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE n hn]
  rfl

-- BUMP: the binder `u : ↑(primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p)` and the
-- `ladderMapF2Pos` domain `↑(primaryComponent ↑(tateProfinite …) p)` agree only through the
-- `def` `TateDisc`; under `.types := true` the `simp only [ladderMapF2Pos, …]` unfolding and the
-- `rw [thetaGeTwoPrimaryMap_apply_apply]` motive no longer unify (BUMP.md A.1/5).
/-- **Upper-snake RHS bridge for the pos δ-rung square `ladderSquare2Pos`**
(`dual-5-2-2-3-3-1`).  For an `A`-corner point `w` (in the `p`-Sylow comap
subgroup), the value of the upper θ-vertical `ladderThetaAPos` on the upper
connecting rung `ladderMapF2Pos u` equals the first (`TA`) summand of the δ-rung
engine `thetaGeTwoDeltaLadderRung`:

`θ₃(f₂ u)(w) = θ₃((δ̂ u) recast to degree i)(w)`.

The core content is the connecting-map identification `f₂ = δ̂`: the `p`-primary
restriction of `ladderMapF2Pos` — built from the abstract bundle `dS` via
`tateδUnbounded dS.i dS.j …` reindexed across `(i-1)+1 = i` — agrees, on underlying
elements, with the level-compact Tate LES connecting map
`tateProfiniteδ (groupCohomology.dualSC SA C) …` of the concrete internal-Hom dual SES.  The
`(i-1)+1 = i` degree reindexing is carried by the `eqToHom hdeg` cast (analog of the
`ladderMapF2`/`ladderThetaA_deltaDegreeBridge` casts of the `i ≤ 0` mirror). -/
-- blueprint.tex dual:abstract (ii) Step 3 / prop:profinite-cup-compat (v'-α)
theorem ladderThetaAPos_ladderMapF2Pos_apply
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃]
    (p : ℕ) (i : ℤ) (hi2 : 2 ≤ i)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (Vi : ThetaResolutionVerticalsPos C fmC hCd p i (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p))
    (w : ↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
        Vi.eTgtA.toAddMonoidHom)) :
    Vi.ladderThetaAPos (ladderMapF2Pos dS p hSEdS i u) w
      = thetaGeTwoCts SA.X₃ C fmC hCd i (by omega) (by omega) Vi.eTgtA Vi.hTgtπA
          ((TateDisc.equiv (homRep SA.X₃ C) i).symm
            ((eqToHom (show tateProfinite (homRep SA.X₃ C) ((i - 1) + 1)
                  = tateProfinite (homRep SA.X₃ C) i from by
                rw [show (i - 1) + 1 = i from by ring])).hom
              ((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
                  hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete (i - 1) (by omega)).hom
                (TateDisc.equiv (homRep SA.X₁ C) (i - 1) u.val)))) w.val := by
  have hdeg : tateProfinite (homRep SA.X₃ C) ((i - 1) + 1)
      = tateProfinite (homRep SA.X₃ C) i := by rw [show (i - 1) + 1 = i from by ring]
  -- Coercion of `ladderMapF2Pos` through `primaryComponentMap`: unfold to the
  -- underlying reindexed unbounded connecting map applied to `u`.
  have hcoe : (↑(ladderMapF2Pos dS p hSEdS i u) : tateProfinite (homRep SA.X₃ C) i)
      = (eqToHom hdeg).hom
          ((tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
              dS.hi dS.hj dS.hUN hSEdS (i - 1)).hom u.val) := by
    simp only [ladderMapF2Pos, primaryComponentMap, AddMonoidHom.codRestrict_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      LinearMap.toAddMonoidHom_coe, ModuleCat.hom_comp, LinearMap.coe_comp]
  -- The abstract bundle's short complex is the concrete internal-Hom dual SES.
  have hΔeq : ShortComplex.mk dS.i dS.j dS.hij = groupCohomology.dualSC SA C := by
    cases dS with
    | mk i j hij => simp only at hdSi hdSj; subst hdSi hdSj; rfl
  -- Transport the UD-free discrete connecting map across `mk dS.i dS.j dS.hij = dualSC`.
  have heqδ : tateProfiniteδPosDisc (ShortComplex.mk dS.i dS.j dS.hij) hSEdS
        dS.hA'.isDiscrete dS.hA.isDiscrete dS.hA''.isDiscrete (i - 1) (by omega)
      = tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
        hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete (i - 1) (by omega) :=
    eq_of_heq (tateProfiniteδPosDisc_congr hΔeq hSEdS hSD
      dS.hA'.isDiscrete dS.hA.isDiscrete dS.hA''.isDiscrete
      hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete (i - 1) (by omega))
  -- `f₂ = δ̂`: the reindexed unbounded connecting map is the UD-free discrete
  -- connecting map `tateProfiniteδPosDisc (dualSC)` (no trivializing subgroup).
  have hbridge : (tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
          dS.hi dS.hj dS.hUN hSEdS (i - 1)).hom u.val
      = (tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
          hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete (i - 1) (by omega)).hom u.val := by
    rw [tateδUnbounded_pos_eq_tateProfiniteδPosDisc dS hSEdS
      dS.hA'.isDiscrete dS.hA.isDiscrete dS.hA''.isDiscrete (i - 1) (by omega)]
    exact congrArg (fun m => (ModuleCat.Hom.hom m) u.val) heqδ
  -- Unfold the θ-vertical to `thetaGeTwoCts`, rewrite the source argument, and
  -- collapse the identity incarnation equivs (`TateDisc.equiv = refl`).
  rw [ThetaResolutionVerticalsPos.ladderThetaAPos, thetaGeTwoPrimaryMap_apply_apply,
    hcoe, hbridge]
  rfl

end TateCohomology
