/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatEvalDeltaDivisiblePosLC

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSwappedBridge


/-!
# The pos (`i ≥ 2`) δ-rung engine (1/2): the bridge-degree coupled cup–δ identity

Task `dual-5-2-2-3-1-3-1`.

This module states and proves the **pos analog** of the `i ≤ 0` engine lemma
`ClassFieldTheory.deltaRung_bridge_cup_identity`
(`CFT/ClassFormations/TateLESDeltaRung.lean`) — the residual purely-computational
content that transports the divisible cup–δ compatibility conclusion into the
bridge spelling that the pos whole-group swapped-cup θ-bridge
`TateCohomology.thetaGeTwoCts_eq_invG_swappedCup`
(`CFT/Duality/TopologicalPairingSwappedBridge.lean`) consumes.

For the free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`)
and its dual SES `groupCohomology.dualSC SA C` (`X₁ = Hom(A,C)`, `X₃ = Hom(R,C)`), at the pos
regime degree `m` with `1 ≤ m` (the value the rung consumes is `m = i-1`,
`i ≥ 2`, so `m ≥ 1`), the coupled sum living in `Ĥ²(G,C) = tateProfinite C 2` is

    (eqToHom …).hom (cupHat.hom (δ̂(ahat) ⊗ₜ α))
      + (-1)^m.natAbs • (eqToHom …).hom (cupAlpha.hom (ahat ⊗ₜ δ_A(α)))
      = 0,

where the two cups sit at the SAME (Hom-factor first) orientation the pos swapped
cup uses:

* `cupHat` at `(m+1, 2-(m+1))` — first factor `dualSC.X₁ = Hom(A,C)` in Tate
  degree `m+1 = i ≥ 2`, second factor `SA.X₃ = A` in Tate degree
  `2-(m+1) = 2-i ≤ 0`;
* `cupAlpha` at `(m, 2-m)` — first factor `dualSC.X₃ = Hom(R,C)` in Tate degree
  `m = i-1 ≥ 1`, second factor `SA.X₁ = R` in Tate degree `2-m = 3-i`.

## Reduction

The engine content is `ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos`
(`(v'-β)`, the seam+positive branch, `0 ≤ m`, hence covering all `m ≥ 1`), whose
conclusion is exactly the coupled cup identity `(δα̂) ∪ α + (-1)^m · (α̂ ∪ δα) = 0`
in `H²(G,C)`.  Only the `(v'-β)` branch is needed: the pos rung has first-factor
degree `m+1 = i ≥ 2`, so `m = i-1 ≥ 1 ≥ 0` — the negative branch `(v'-α)`,
`m ≤ -1`, never fires for `i ≥ 2`.

We instantiate the UD-free compat node
`profiniteCup_compat_evalDelta_divisiblePos_lc` at `q := 2-m`, transporting the
`(q-1, q, m+q)` degree spelling into the bridge spelling `(2-(m+1), 2-m, 2)`.  The
two compat connecting maps have DIFFERENT spellings:

* the first-factor (dual-side) map is the **UD-free positive-degree discrete**
  connecting map `tateProfiniteδPosDisc (groupCohomology.dualSC SA C) … m` at the positive
  degree `m = i-1 ≥ 1` — needing only *discreteness* of the three dual objects
  `Hom(-,C)` (from their level-compactness `hLCd₁/₂/₃`), NO global trivializing
  subgroup `UD`.  This is the map the rung square consumes (via `ladderMapF2Pos`,
  which is `tateδUnbounded` = `tateProfiniteδPosDisc` at positive degree), so it
  is carried verbatim and the rung square (`dual-5-2-2-3-1-3-2`) reconciles it;
* the second-factor A-side map `tateProfiniteδ SA … (2-(m+1))` sits at the
  **nonpositive** degree `2-(m+1) = 2-i ≤ 0` (the seam `0` at `i = 2`, negative
  for `i ≥ 3`); it is already `tateProfiniteδ`, so no `tateProfiniteδPosDisc`
  reconciliation (used in the neg engine, where that degree was positive) is
  needed here — only a degree recast from the bridge degree `2-(m+1)` to the
  compat degree `(2-m)-1`.

Because the swapped pos cup and the compat cup share the same (Hom-factor first)
orientation, the bridge identity carries NO graded sign; the swapped-pairing sign
`(-1)^((i*(2-i)).natAbs)` lives entirely in `ladderMapG2Pos` and is handled by the
rung square, NOT here.

## Faithfulness

The sign is the coupled `(δα̂)∪α + (-1)^m·α̂∪(δα) = 0` of `(v'-β)`; every
hypothesis of the UD-free compat node — the global dual short-exactness `hSD` (the
concrete content of `Ext¹_ℤ(A'',C)=0`), the free-resolution finiteness of the
mapped terms `F,R` and finiteness of `A`, `C` level-compact / `N_U C` divisible,
the DUAL-side level-compact bundle `hLCd₁/₂/₃`/`hcfd`/`hcgd`/`hLCsurj`, and the
`A`-side trivializing subgroup `UA` — is carried exactly.  No hypothesis is
weakened, dropped, or added beyond the compat node's.  In particular there is NO
global dual trivializing subgroup `UD` (unsatisfiable for a general level-compact
`C`) and NO blanket `hExt` (never consumed by the compat node).

Faithful to `blueprint.tex` `prop:profinite-cup-compat`(v'-β) /
`dual:abstract`(ii) Step 3. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation
open TateCohomology ContinuousCohomology ClassFieldTheory

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Combine two nested `eqToHom` element-applications into a single one
(`ModuleCat ℤ` proof-irrelevance transport helper). -/
private lemma eqToHom_hom_trans' {X Y Z : ModuleCat ℤ} (h₁ : Y = Z) (h₂ : X = Y) (z : X) :
    (eqToHom h₁).hom ((eqToHom h₂).hom z) = (eqToHom (h₂.trans h₁)).hom z := by
  subst h₁; subst h₂; simp

open MonoidalCategory in
/-- **Cup-degree transport of `IsProfiniteEvalCupPairing` on the second factor.**
For `q = q'`, transporting an evaluation-cup pairing across the propositional
(`by ring`) degree identity `q = q'` on the positive/Tate second factor yields an
evaluation-cup pairing at `q'`.  Recasts the `(v'-β)` compat cup `cupHat` from the
bridge degree `2-(m+1)` into the compat degree `(2-m)-1`. -/
private lemma isProfiniteEvalCupPairing_deg_cast_snd
    {D M Cc : Rep ℤ G} (φ : D ⊗ M ⟶ Cc) (p q q' : ℤ) (hq : q = q')
    (pairing : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite Cc (p + q))
    (h : IsProfiniteEvalCupPairing D M Cc φ p q pairing) :
    IsProfiniteEvalCupPairing D M Cc φ p q'
      (MonoidalCategory.tensorHom (𝟙 (tateProfinite D p))
          (eqToHom (show tateProfinite M q' = tateProfinite M q from by rw [hq]))
        ≫ pairing ≫
        eqToHom (show tateProfinite Cc (p + q) = tateProfinite Cc (p + q') from by rw [hq])) := by
  subst hq
  simpa using h

omit [TotallyDisconnectedSpace G] in
/-- **Degree recast of the unified integral connecting map `tateProfiniteδ`.**
For `a = b` with `a + 1 = t = b + 1`, the connecting map at `b`, precomposed with
the degree cast `A''ᵃ = A''ᵇ` and postcomposed with `A'ᵇ⁺¹ = A'ᵗ`, agrees with
the connecting map at `a` postcomposed with `A'ᵃ⁺¹ = A'ᵗ`.  Reconciles the
compat's second-factor connecting map from the bridge degree `2-(m+1)` to the
compat degree `(2-m)-1`; unlike the neg engine, both are the same map
`tateProfiniteδ` (no `tateProfiniteδPosDisc` conversion). -/
private lemma tateProfiniteδ_deg_cast
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (a b t : ℤ) (hab : a = b) (hat : a + 1 = t) (hbt : b + 1 = t)
    (x : tateProfinite S.X₃ a) :
    (eqToHom (show tateProfinite S.X₁ (b + 1) = tateProfinite S.X₁ t from by rw [hbt])).hom
        ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ b).hom
          ((eqToHom (show tateProfinite S.X₃ a = tateProfinite S.X₃ b from by rw [hab])).hom x))
      = (eqToHom (show tateProfinite S.X₁ (a + 1) = tateProfinite S.X₁ t from by rw [hat])).hom
          ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ a).hom x) := by
  subst hab
  simp

-- Long proof (≈45 tactic lines), the three questions. Necessary? Yes: it is one application of
-- the compat node `profiniteCup_compat_evalDelta_divisiblePos_lc`; the length is the degree
-- bookkeeping that recasts the node's `(q-1, q)` spelling into the bridge's `(2-(m+1), 2-m)`
-- (two `set` casts, the cast pairing, the cast connecting map, one `simp` to cancel the
-- `eqToHom`s). A lemma to extract? Done: the three reusable degree-cast facts are already the
-- private lemmas above (`isProfiniteEvalCupPairing_deg_cast_snd`, `tateProfiniteδ_deg_cast`,
-- `eqToHom_hom_trans'`); what remains is specific to this one instantiation. Suboptimal or
-- circular? Neither: a direct instantiation followed by a cast cancellation.
open MonoidalCategory in
open scoped TensorProduct in
/-- **Bridge-degree form of the `(v'-β)` coupled cup identity** (pos analog of
`deltaRung_bridge_cup_identity`).

This is `ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos` transported
from its `(q-1, q, m+q)` degree spelling into the bridge-facing spelling
`(2-(m+1), 2-m, 2)`, with the compat's second-factor connecting map
`tateProfiniteδ SA … (q-1)` recast (via the degree recast `hδ`) from the compat
degree `(2-m)-1` to the bridge degree `2-(m+1)`.

The coupled sum lives directly in `Ĥ²(G,C) = tateProfinite C 2` (both cup outputs
recast by `eqToHom`), the form the whole-group swapped-cup `inv_G` bridge
`thetaGeTwoCts_eq_invG_swappedCup` consumes in the rung square.  Both cups sit at
the Hom-factor-first orientation, so no graded sign appears here.  All hypotheses
are those of the compat node.  This deliverable does NOT mention `ladderMapG2Pos`
or any θ-vertical — it is a pure cup/δ identity in `H²(G,C)`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β), bridge-degree recast
-- blueprint.tex dual:abstract (ii) Step 3 (pos δ-rung coupled cup identity)
theorem deltaRung_bridge_cup_identityPos
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    -- level-compactness / surjectivity data of the DUAL sequence (the exact bundle
    -- the nonpos engine threads): `hLCd₁/₂/₃` provide the discreteness the UD-free
    -- positive connecting map `tateProfiniteδPosDisc` needs.  No global `UD`.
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
    (m : ℤ) (hm : 1 ≤ m)
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
        tateProfinite SA.X₃ (2 - (m + 1)) ⟶
        tateProfinite C ((m + 1) + (2 - (m + 1))))
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ (2 - m) ⟶
        tateProfinite C (m + (2 - m)))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha)
    (hHat : tateProfinite C ((m + 1) + (2 - (m + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (m + (2 - m)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (m + 1)) + 1) = tateProfinite SA.X₁ (2 - m))
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ m)
    (α : tateProfinite SA.X₃ (2 - (m + 1))) :
    (eqToHom hHat).hom (cupHat.hom
        (((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
            hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete m hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) • (eqToHom hAl).hom (cupAlpha.hom
          (ahat ⊗ₜ[ℤ] (eqToHom hδ).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (m + 1))).hom α)))
      = 0 := by
  classical
  have he : (2 : ℤ) - (m + 1) = 2 - m - 1 := by ring
  -- Cast `α` from the bridge degree `2-(m+1)` into the compat degree `(2-m)-1`.
  set α' : tateProfinite SA.X₃ (2 - m - 1) :=
    (eqToHom (show tateProfinite SA.X₃ (2 - (m + 1)) = tateProfinite SA.X₃ (2 - m - 1)
        from by rw [he])).hom α with hα'def
  -- Cast `cupHat` into the compat degree spelling.
  set cupHat' : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
      tateProfinite SA.X₃ (2 - m - 1) ⟶
      tateProfinite C ((m + 1) + (2 - m - 1)) :=
    MonoidalCategory.tensorHom (𝟙 (tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1)))
        (eqToHom (show tateProfinite SA.X₃ (2 - m - 1) = tateProfinite SA.X₃ (2 - (m + 1))
          from by rw [he]))
      ≫ cupHat ≫
        eqToHom (show tateProfinite C ((m + 1) + (2 - (m + 1)))
          = tateProfinite C ((m + 1) + (2 - m - 1)) from by rw [he]) with hcupHat'def
  have hcupHat'prop : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
      (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - m - 1) cupHat' := by
    rw [hcupHat'def]
    exact isProfiniteEvalCupPairing_deg_cast_snd (groupCohomology.evalPairing SA.X₃ C)
      (m + 1) (2 - (m + 1)) (2 - m - 1) he cupHat hcupHat
  -- Instantiate the (v'-β) compat node at `q := 2 - m` (`0 ≤ m` from `1 ≤ m`).
  have hc := CompatEvalDeltaDivisiblePosLC.profiniteCup_compat_evalDelta_divisiblePos_lc
    SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin
    hClc hDiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃ m (2 - m) (by ring) hm
    cupHat' cupAlpha hcupHat'prop hcupAlpha ahat α'
  -- Connecting-map reconciliation on the second factor: compat's
  -- `tateProfiniteδ SA … (q-1) = tateProfiniteδ SA … (2-m-1)` ↔ the bridge's
  -- `tateProfiniteδ SA … (2-(m+1))` (same unified map, degree recast only).
  have hδeq :
      (eqToHom (show tateProfinite SA.X₁ (2 - m - 1 + 1) = tateProfinite SA.X₁ (2 - m)
          from by rw [show 2 - m - 1 + 1 = 2 - m from by ring])).hom
        ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - m - 1)).hom α')
        = (eqToHom hδ).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (m + 1))).hom α) := by
    rw [hα'def]
    exact tateProfiniteδ_deg_cast SA hSA UA hA₁ hA₂ hA₃ (2 - (m + 1)) (2 - m - 1) (2 - m)
      he (by ring) (by ring) α
  -- Push the whole coupled identity through `eqToHom hAl : C (m+(2-m)) = C 2`.
  have hh := congrArg (fun z => (eqToHom hAl).hom z) hc
  simp only [map_add, map_zsmul, map_zero] at hh
  rw [hδeq, hcupHat'def, hα'def] at hh
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, eqToHom_hom_trans', eqToHom_refl] at hh
  exact hh

end TateCohomology
