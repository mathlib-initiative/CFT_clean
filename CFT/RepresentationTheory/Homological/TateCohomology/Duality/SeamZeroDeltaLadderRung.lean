/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamZeroPSylowComapCtsMap

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungPos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSeamBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSwappedBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile


/-!
# The `i = 2` boundary seam δ-rung engine (`dual-5-2-2-5-3-2-2`)

Task `dual-5-2-2-5-3-2-2`.  Substrate + the fully proved **seam
coupled cup–δ engine identity** `seamZeroDeltaLadderRung`, the seam analog of the
pos engine `TateCohomology.thetaGeTwoDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungPosSquare.lean`) specialized to the `i = 2`
boundary, where the second (`TR`) corner sits at the **discrete degree 1** and so
its θ-vertical is `thetaOneCts R` (NOT `thetaGeTwoCts R`, which is undefined at
degree `1 < 2`), and the `R`-side module δ is the **seam** connecting map
`δ⁰ : Ĥ⁰(G,A) → Ĥ¹(G,R)` of `0 → R → F → A → 0`.

## What this module lands (real, machine-checked)

Two **reconciliation** facts that the seam engine reduction genuinely needs — the
crux the task calls out: reconcile the seam module-side connecting map `δ⁰`
(`tateProfiniteSeamZeroDelta` / `seamZeroPSylowComapCtsMap`, `m = 0`) against the
compat node's `tateProfiniteδ SA … (2-(m+1))` at `m = 0` (i.e. degree `0`):

* `tateProfiniteSeamZeroDeltaHom_eq_tateProfiniteδ` — the seam boundary morphism
  `tateProfiniteSeamZeroDeltaHom` **is** the unified integral connecting map
  `tateProfiniteδ … 0`.  Both unfold to
  `tateProfiniteπ … U₀ ≫ tateProfiniteδPSeamFixedLayer` (definitionally, via
  `tateProfiniteδ_seam` / `tateProfiniteδSeam` / `tateProfiniteδPSeamFixedLayer`).
* `seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ` — the element-level corollary:
  the `p`-part seam value `↑(seamZeroPSylowComapCtsMap … w)` (a `TateDisc S.X₁ 1`
  class) equals `(tateProfiniteδ S hS U₀ … 0).hom (eTgtA w)`.  This is exactly the
  `α`-slot argument spelling of `deltaRung_bridge_cup_identityOne` at `m = 0`
  (`(eqToHom hδ).hom ((tateProfiniteδ SA … (2-(m+1))).hom α)` with `α = eTgtA w`,
  the `eqToHom hδ` an identity cast at `m = 0`).

## The engine identity `seamZeroDeltaLadderRung` (proved)

The theorem `seamZeroDeltaLadderRung` reduces, exactly as
`thetaGeTwoDeltaLadderRung` does but
at the seam boundary, to the **UD-free** mirror bridge
`TateCohomology.deltaRung_bridge_cup_identityPos`
instantiated at `m = 1` (so the `A`-corner sits at raised degree `m+1 = 2` and the
`R`-side module δ at the seam degree `2-(m+1) = 0`).  The two cup terms dualise
into the θ-vertical values through the whole-group cup θ-bridges:

* the degree-`2` `A` corner via `thetaGeTwoCts_eq_invG_swappedCup` (degree `2`),
  feeding the `cupHat` slot (Hom-factor-first swapped eval cup, `(2,0)`);
* the discrete degree-`1` `R` corner via `thetaOneCts_eq_invG_cup` (degree `1`),
  feeding the `cupAlpha` slot (Hom-factor-first eval cup, `(1,1)`; the same
  orientation `deltaRung_bridge_cup_identityPos` expects, so — unlike `cupHat` — no
  swap is needed);

and the seam δ reconciliation `seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ`
above matches the `TR`/`cupAlpha` `α`-slot.  The graded sign
`(-1)^{m.natAbs} = (-1)^1 = -1` from the compat node is exactly the stated
`(-1)^{(1:ℤ).natAbs}` ladder coefficient on `TR`.  The dual-side `δ̂` in the
statement is the UD-free discrete `tateProfiniteδPosDisc (groupCohomology.dualSC SA C) … 1`,
which is the *same* spelling `deltaRung_bridge_cup_identityPos` produces in its
`cupHat` slot — so no `hδrec` reconciliation through a global `UD` is needed
(this is exactly the un-instantiable-`UD` defect the pos bridge removed;
`dual-5-2-2-5-3-2-udfree`).

## Faithfulness

The reconciliation lemmas add no hypothesis and are proved outright.  The seam
value identity is faithful to `blueprint.tex` `dual:abstract`(ii) Step 3 (the
degree-`0` seam connecting map) and `profinite-cohom:tate-les` (seam `i = 0`). -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The integral degree-`0` seam boundary morphism is the unified connecting
map `δ` at degree `0`** (`profinite-cohom:tate-les`, seam `i = 0`).  Both
`tateProfiniteSeamZeroDeltaHom` and `tateProfiniteδ … 0` unfold to
`tateProfiniteπ … U₀ ≫ tateProfiniteδPSeamFixedLayer` (definitionally through
`tateProfiniteδ_seam`, `tateProfiniteδSeam`, `tateProfiniteδPSeamFixedLayer`), so
the two morphisms are equal.  This is the morphism-level reconciliation the seam
δ-rung engine (`dual-5-2-2-5-3-2-2`) needs against the compat node's
`tateProfiniteδ SA … (2-(m+1))` at `m = 0`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: δ⁰ = δ at degree 0)
-- blueprint.tex dual:abstract (ii) Step 3 (seam module-side connecting map reconciliation)
theorem tateProfiniteSeamZeroDeltaHom_eq_tateProfiniteδ (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃
      = tateProfiniteδ S hS U₀ h₁ h₂ h₃ 0 := by
  rw [tateProfiniteδ_seam, tateProfiniteδSeam, tateProfiniteSeamZeroDeltaHom,
    tateProfiniteδPSeamFixedLayer]

omit [TotallyDisconnectedSpace G] in
/-- **Element-level seam δ reconciliation for the `p`-part connecting map**
(`dual-5-2-2-5-3-2-2`, blueprint `dual:abstract`(ii) Step 3).  The `p`-part seam
value `↑(seamZeroPSylowComapCtsMap … w)`, coerced into the discrete degree-`1`
group `TateDisc S.X₁ 1`, equals the unified integral connecting map
`tateProfiniteδ S hS U₀ … 0` applied to `eTgtA w`.

This is exactly the `TR`/`cupAlpha` `α`-slot argument spelling of
`deltaRung_bridge_cup_identityOne` at `m = 0`
(`(eqToHom hδ).hom ((tateProfiniteδ SA … (2-(m+1))).hom α)`, `eqToHom hδ` an
identity cast, `α = eTgtA w`).  Proof: unfold the `p`-part seam value via
`seamZeroPSylowComapHom_coe` to `δfixed(π(eTgtA w))`, recognize this as
`tateProfiniteSeamZeroDeltaHom.hom (eTgtA w)`
(`tateProfiniteSeamZeroDeltaHom = π ≫ δfixed`, `ModuleCat.comp_apply`), then apply
the morphism reconciliation `tateProfiniteSeamZeroDeltaHom_eq_tateProfiniteδ`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-part seam value = δ … 0, element level)
theorem seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (w : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    ((seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA w : TateDisc S.X₁ 1))
      = ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ 0).hom
            (eTgtA (w : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))
          : TateDisc S.X₁ 1) := by
  -- The `ContinuousAddMonoidHom` value coincides with the underlying `AddMonoidHom` value.
  -- Seam value coerced into `TateDisc S.X₁ 1` = `δfixed(π(eTgtA w))`.
  rw [seamZeroPSylowComapCtsMap_apply,
    seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA w]
  -- `δfixed(π z) = (π ≫ δfixed) z = tateProfiniteSeamZeroDeltaHom.hom z`, then
  -- reconcile with `δ … 0`.
  have hcomp : (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom
        ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom (eTgtA w))
      = (tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃).hom (eTgtA w) := by
    rw [tateProfiniteSeamZeroDeltaHom, ModuleCat.hom_comp]; rfl
  -- BUMP (A.3): `rw` now closes the residual `rfl` goal itself.
  rw [hcomp, tateProfiniteSeamZeroDeltaHom_eq_tateProfiniteδ S hS U₀ h₁ h₂ h₃]

open MonoidalCategory in
open scoped TensorProduct in
/-- **The `i = 2` boundary seam δ-rung engine identity** (blueprint
`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat-divisible-pos`(v'-β), the
seam boundary specialization).  Seam analog of the pos engine
`TateCohomology.thetaGeTwoDeltaLadderRung`, specialized to the `i = 2` boundary: the
`A`-corner sits at degree `2` (θ-vertical `thetaGeTwoCts A`) and the second
(`TR`) corner at the **discrete degree `1`** (θ-vertical `thetaOneCts R`, since
`thetaGeTwoCts R` is undefined at degree `1 < 2`), coupled by the `R`-side seam
module connecting map `δ⁰ : Ĥ⁰(G,A) → Ĥ¹(G,R)` of `0 → R → F → A → 0` that
`seamZeroPSylowComapCtsMap` restricts:

    θ(A)(δ̂ x)(w) + (-1)^{|1|} · θ₁(R)(x)(δ⁰-seam w) = 0.

The proof mirrors `thetaGeTwoDeltaLadderRung` but reduces, at the seam boundary,
to the UD-free bridge `deltaRung_bridge_cup_identityPos` instantiated at `m = 1`
(its `1 ≤ m` hypothesis covers the seam call; so the `A` corner
sits at raised degree `m+1 = 2` and the `R`-side module δ at the seam degree
`2-(m+1) = 0`).  The degree-`2` `A` corner dualises through
`thetaGeTwoCts_eq_invG_swappedCup` (swapped `cupHat` slot at `(2,0)`), the
discrete degree-`1` `R` corner through `thetaOneCts_eq_invG_cup` (Hom-first eval
`cupAlpha` slot at `(1,1)`), and the seam δ⁰ value is reconciled against the
compat node's `tateProfiniteδ SA … 0` by
`seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ`.  The dual-side `δ̂` in the
statement (`tateProfiniteδPosDisc (groupCohomology.dualSC SA C) … 1`) is the *same* UD-free
spelling the pos bridge produces — no `UD`/`hδrec` reconciliation is needed, the
defect that motivated `dual-5-2-2-5-3-2-udfree`.  The graded sign
`(-1)^{m.natAbs} = (-1)^1 = -1` from the compat node is the stated
`(-1)^{(1:ℤ).natAbs}` ladder coefficient on `TR`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary seam δ-rung engine)
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β) (seam boundary, m = 1)
-- Length (~45 lines): necessary.  Four lines of degree-cast equalities forced by the
-- statement's `ℤ` degree arithmetic, the construction of the two cup pairings, and the
-- reduction to the extracted bridge `deltaRung_bridge_cup_identityPos` (at `m = 1`) and the
-- extracted seam reconciliation `seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ`.  It mirrors
-- `thetaGeTwoDeltaLadderRung` line for line; the shared core is already the bridge lemma, so
-- there is nothing further to extract, and the strategy is not circular.
theorem seamZeroDeltaLadderRung
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₂] [Module.Finite ℤ SA.X₃]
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
    (p : ℕ) (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp SA.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite SA.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp SA.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ SA.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram SA.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) 1) p))
    (w : ↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    thetaGeTwoCts SA.X₃ C fmC hCd 2 (by omega) (by omega) eTgtA hTgtπA
        ((TateDisc.equiv (homRep SA.X₃ C) 2).symm
          ((eqToHom (show tateProfinite (homRep SA.X₃ C) ((1 : ℤ) + 1)
                = tateProfinite (homRep SA.X₃ C) 2 from by
              rw [show (1 : ℤ) + 1 = 2 from by ring])).hom
            ((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
                hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete 1 (by omega)).hom
              (TateDisc.equiv (homRep SA.X₁ C) 1 x.val)))) w.val
      + ((-1 : ℤ) ^ (1 : ℤ).natAbs) •
          thetaOneCts SA.X₁ C fmC hCd (↑x)
            (↑(seamZeroPSylowComapCtsMap SA hSA UA hA₁ hA₂ hA₃ p hp eTgtA hTgtπA w))
      = 0 := by
  classical
  -- Degree-cast object equalities (all between definitionally-equal Tate groups).
  have hHat : tateProfinite C (2 + (2 - 2)) = tateProfinite C 2 := by
    rw [show (2 : ℤ) + (2 - 2) = 2 from by ring]
  have hAl : tateProfinite C (1 + (2 - 1)) = tateProfinite C 2 := by
    rw [show (1 : ℤ) + (2 - 1) = 2 from by ring]
  have hdeg : tateProfinite C (1 + 1) = tateProfinite C 2 := by
    rw [show (1 : ℤ) + 1 = 2 from by ring]
  have hδ : tateProfinite SA.X₁ ((2 - (1 + 1)) + 1) = tateProfinite SA.X₁ (2 - 1) := by
    rw [show (2 : ℤ) - (1 + 1) + 1 = 2 - 1 from by ring]
  -- The dual-side `δ̂` in both the statement and the UD-free pos bridge is spelled with the
  -- same discrete `tateProfiniteδPosDisc (groupCohomology.dualSC SA C) … 1`, so no reconciliation
  -- is needed (unlike the old `deltaRung_bridge_cup_identityOne` detour through `UD`).
  -- The two whole-group cups: the swapped `cupHat` at `(2,0)` (`thetaGeTwoCts` produces it),
  -- and a both-positive eval `cupAlpha` at `(1,1)` (fed to `thetaOneCts_eq_invG_cup` and the
  -- bridge alike — a both-positive eval cup is uniquely determined, so orientation is forced).
  set cupHat := ContinuousCohomology.profiniteCupSwapped (homRep SA.X₃ C) SA.X₃ C
    (groupCohomology.evalPairing SA.X₃ C) 2 (2 - 2) (by omega) (by omega) (by omega) with hcupHatdef
  obtain ⟨cupAlpha, hcupAlpha⟩ := exists_evalCup_ladderColumnOne SA.X₁ C
  have hcupHat : ContinuousCohomology.IsProfiniteEvalCupPairing
      (groupCohomology.dualSC SA C).X₁ SA.X₃ C
      (groupCohomology.evalPairing SA.X₃ C) 2 (2 - 2) cupHat := by
    rw [hcupHatdef]
    refine ⟨fun hp' _ _ => absurd hp' (by omega), fun _ _ _ => rfl,
      fun _ hq' _ => absurd hq' (by omega)⟩
  -- Reduce to the whole-group cup identities.  Rewrite the seam `δ⁰` value into the
  -- unified `tateProfiniteδ SA … 0` form, and the dual `δ̂` into `tateProfiniteδ (dualSC) …
  -- 1`.
  rw [seamZeroPSylowComapCtsMap_coe_eq_tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ p hp
      eTgtA hTgtπA w]
  apply QModZd.equiv.injective
  rw [map_add, map_zsmul, map_zero,
    thetaGeTwoCts_eq_invG_swappedCup SA.X₃ C fmC hCd 2 (by omega) (by omega) eTgtA hTgtπA hHat,
    AddEquiv.apply_symm_apply,
    thetaOneCts_eq_invG_cup SA.X₁ C fmC hCd cupAlpha hcupAlpha hdeg]
  -- The seam bridge coupled cup identity at `m = 1`.
  have hkey := deltaRung_bridge_cup_identityPos SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin hClc hDiv
    hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃ 1
    (by omega) cupHat cupAlpha hcupHat hcupAlpha hHat hAl hδ
    (TateDisc.equiv (homRep SA.X₁ C) 1 x.val) (eTgtA w.val)
  have hh := congrArg (invG C fmC hCd) hkey
  rw [map_add, map_zsmul, map_zero] at hh
  simp only [ModuleCat.comp_apply] at hh ⊢
  exact hh

end TateCohomology
