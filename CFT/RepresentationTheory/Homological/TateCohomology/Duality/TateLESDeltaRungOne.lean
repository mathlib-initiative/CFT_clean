/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatEvalDeltaDivisibleSeamLC


/-!
# The `i = 1` seam δ-rung engine (1/2): the bridge-degree coupled cup–δ identity

Task `dual-5-3-1-1-3-1-3-1`.

This module states and proves the **seam (`i = 1`) analog** of the pos engine
lemma `TateCohomology.deltaRung_bridge_cup_identityPos`
(`CFT/Duality/TateLESDeltaRungPos.lean`), itself the `i ≤ 0` engine lemma
`ClassFieldTheory.deltaRung_bridge_cup_identity`
(`CFT/ClassFormations/TateLESDeltaRung.lean`).  It is the residual
purely-computational content that transports the divisible cup–δ compatibility
conclusion into the bridge spelling that the seam whole-group cup θ-bridges
(`TateCohomology.thetaLeZeroCts_eq_invG_cup`, `TateCohomology.thetaOneCts_eq_invG_cup`)
consume.  It mentions NO θ-vertical and NO `ladderMapG2One` — it is a pure cup/δ
identity in `Ĥ²(G,C) = tateProfinite C 2`.

For the free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`)
and its dual SES `groupCohomology.dualSC SA C` (`X₁ = Hom(A,C)`, `X₃ = Hom(R,C)`), at the
**seam+positive** regime degree `m` with `0 ≤ m` (the value the seam rung
consumes is `m = i-1 = 0`, the load-bearing `Ĥ⁰ → Ĥ¹` connecting map), the
coupled sum living in `Ĥ²(G,C) = tateProfinite C 2` is

    (eqToHom …).hom (cupHat.hom (δ̂(ahat) ⊗ₜ α))
      + (-1)^m.natAbs • (eqToHom …).hom (cupAlpha.hom (ahat ⊗ₜ δ_A(α)))
      = 0,

where the two cups sit at the SAME (Hom-factor first) orientation the seam cup
uses:

* `cupHat` at `(m+1, 2-(m+1))` — first factor `dualSC.X₁ = Hom(A,C)` in Tate
  degree `m+1 = i ≥ 1`, second factor `SA.X₃ = A` in Tate degree
  `2-(m+1) = 2-i`;
* `cupAlpha` at `(m, 2-m)` — first factor `dualSC.X₃ = Hom(R,C)` in Tate degree
  `m = i-1 ≥ 0`, second factor `SA.X₁ = R` in Tate degree `2-m = 3-i`.

## The seam connecting-map spelling

Unlike the pos rung (`m = i-1 ≥ 1`), the load-bearing seam value is `m = 0`
(`i = 1`), the connecting map `δ̂ : Ĥ⁰(Hom(R,C)) → Ĥ¹(Hom(A,C))`.  The UD-free
pos node `profiniteCup_compat_evalDelta_divisiblePos_lc` spells `δ̂` as
`tateProfiniteδPosDisc`, which is only defined for source degree `1 ≤ n`; at the
seam `m = 0` that spelling is UNAVAILABLE.  We therefore consume the **full**
seam+positive compat node `profiniteCup_compat_evalDelta_divisiblePos`
(`CFT/ProfiniteCup/Compat.lean`, `(v'-β)`), whose first-factor connecting map is
the ordinary unified integral profinite Tate connecting map
`tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ m` (valid at every `m`,
including the seam `m = 0` where it is the integral seam boundary
`tateProfiniteδSeam`).  This is option (b) of the task recon: the global dual
trivializing subgroup `UD` and its fixed-point hypotheses `hD₁/₂/₃`, together with
the `Ext¹_ℤ(A'',C)=0` hypothesis `hExt`, are carried in the statement exactly as
the full node requires.  The seam rung square (`dual-5-3-1-1-3-1-3-2`) reconciles
this spelling against `ladderMapF2One` (`= tateδUnbounded … 0` recast) — that is
the sibling's task, not this pure cup/δ identity's.

## Reduction

We instantiate the full `(v'-β)` compat node
`profiniteCup_compat_evalDelta_divisiblePos` at `q := 2-m` (`0 ≤ m`, `m+q = 2`),
transporting its `(q-1, q, m+q)` degree spelling into the bridge spelling
`(2-(m+1), 2-m, 2)`.  The first-factor connecting map is carried verbatim — the
bridge and the compat node both use `tateProfiniteδ (groupCohomology.dualSC SA C) … m`, so no
first-factor reconciliation is needed (contrast the pos bridge, which had to
convert to `tateProfiniteδPosDisc`).  The second-factor A-side map
`tateProfiniteδ SA … (q-1)` is recast (via `tateProfiniteδ_deg_cast`) from the
compat degree `(2-m)-1` to the bridge degree `2-(m+1)`; both are the SAME unified
map `tateProfiniteδ`, so only a degree recast is needed.

Because the seam cup and the compat cup share the same (Hom-factor first)
orientation, the bridge identity carries NO graded sign; the swapped-pairing sign
lives entirely in `ladderMapG2One` and is handled by the rung square, NOT here.

## Faithfulness

The sign is the coupled `(δα̂)∪α + (-1)^m·α̂∪(δα) = 0` of `(v'-β)`; every
hypothesis of the full compat node — the global dual short-exactness `hSD` (the
concrete content of `Ext¹_ℤ(A'',C)=0`), the free-resolution finiteness of the
mapped terms `F,R` and finiteness of `A`, `C` level-compact / `N_U C` divisible,
the `Ext`-vanishing `hExt`, the `A`-side trivializing subgroup `UA`, and the
dual-side trivializing subgroup `UD` — is carried exactly.  No hypothesis is
weakened, dropped, or added beyond the compat node's.  The two `C`-branches
(`(v'-α)` / `(v'-β)`) are never merged (SOURCE.md faithfulness).

Faithful to `blueprint.tex` `prop:profinite-cup-compat`(v'-β) /
`dual:abstract`(ii) Step 3. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation
open TateCohomology ContinuousCohomology ContinuousCohomology.CompatEvalDeltaDivisibleSeamLC
  ClassFieldTheory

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
compat degree `(2-m)-1`; both are the same unified map `tateProfiniteδ`. -/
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

open MonoidalCategory in
open scoped TensorProduct in
/-- **Bridge-degree form of the `(v'-β)` coupled cup identity, seam `i = 1`**
(seam analog of `deltaRung_bridge_cup_identityPos`).

This is `ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos` transported
from its `(q-1, q, m+q)` degree spelling into the bridge-facing spelling
`(2-(m+1), 2-m, 2)`, with the compat's second-factor connecting map
`tateProfiniteδ SA … (q-1)` recast (via the degree recast `hδ`) from the compat
degree `(2-m)-1` to the bridge degree `2-(m+1)`.

The first-factor connecting map `δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD … m`
is the unified integral profinite Tate connecting map of the globally
short-exact dual sequence — at the load-bearing seam `m = 0` it is the integral
seam boundary `tateProfiniteδSeam : Ĥ⁰ → Ĥ¹`; it is carried verbatim (the full
node uses exactly this map), so no first-factor reconciliation appears here.

The coupled sum lives directly in `Ĥ²(G,C) = tateProfinite C 2` (both cup outputs
recast by `eqToHom`), the form the whole-group cup `inv_G` seam bridges consume in
the rung square.  Both cups sit at the Hom-factor-first orientation, so no graded
sign appears here.  All hypotheses are those of the full compat node (including
the global dual trivializing subgroup `UD` and the `Ext`-vanishing `hExt`).  This
deliverable does NOT mention `ladderMapG2One` or any θ-vertical — it is a pure
cup/δ identity in `H²(G,C)`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β), bridge-degree recast (i = 1 seam)
-- blueprint.tex dual:abstract (ii) Step 3 (seam δ-rung coupled cup identity)
-- Proof length (45 lines): necessary — the content is one application of the compat node;
-- the rest is the bookkeeping of three degree recasts (`α`, `cupHat`, the A-side δ) between
-- the compat spelling `(2-m-1, 2-m, 2)` and the bridge spelling.  The reusable pieces are
-- already extracted (`isProfiniteEvalCupPairing_deg_cast_snd`, `tateProfiniteδ_deg_cast`,
-- `eqToHom_hom_trans'`); what remains is specific to these degrees.  The strategy is the
-- direct one (instantiate, recast, push through `eqToHom hAl`), not circular.
theorem deltaRung_bridge_cup_identityOne
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    -- `Ext¹_ℤ(A'',C)=0`, rendered as `C/n C = 0` for every torsion order `n` of A''
    (hExt : ∀ a : SA.X₃.V, 0 < addOrderOf a →
        Function.Surjective (fun c : C.V => (addOrderOf a) • c))
    -- A-side trivializing subgroup fixing `SA`
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    -- dual-side (global) trivializing subgroup fixing `groupCohomology.dualSC SA C`
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (groupCohomology.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (groupCohomology.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (groupCohomology.dualSC SA C).X₃ (UD : Subgroup G))
    (m : ℤ) (hm : 0 ≤ m)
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
        (((tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ m).hom ahat) ⊗ₜ[ℤ] α))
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
  -- Instantiate the full (v'-β) compat node at `q := 2 - m` (`0 ≤ m`).
  have hc := profiniteCup_compat_evalDelta_divisiblePos
    SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin
    hClc hDiv hExt UA hA₁ hA₂ hA₃ UD hD₁ hD₂ hD₃ m (2 - m) (by ring) hm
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

open MonoidalCategory in
open scoped TensorProduct in
/-- **UD-free (`_lc`) bridge-degree form of the `(v'-β)` coupled cup identity,
seam `i = 1`** (UD-free variant of `deltaRung_bridge_cup_identityOne`).

This is the UD-free seam analog of `deltaRung_bridge_cup_identityOne`, proving the
SAME coupled cup/δ identity in `Ĥ²(G,C) = tateProfinite C 2` at the load-bearing
seam `m = 0`, but with the **unsatisfiable** global dual trivializing subgroup
datum

    (UD : OpenNormalSubgroup G) (hD₁ hD₂ hD₃ : IsFixedBy (groupCohomology.dualSC SA C).Xᵢ UD)

replaced by the level-compact witnesses

    (hLCd₁ hLCd₂ hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).Xᵢ)
    (hcfd hcgd : IsContinuousFixedMap …)  (hLCsurj : UNSurjHyp …),

exactly as `ladderSquare2Boundary`
(`CFT/Duality/GeneralBijectivityPosBoundaryDeltaSquare.lean`) and the pos-lc
compat node do.  The dual-side connecting map `δ̂ : Ĥ⁰(Hom(R,C)) → Ĥ¹(Hom(A,C))`
(the LHS `cupHat`-slot argument) is spelled UD-free as the level-compact seam
boundary

    tateδUnbounded (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g … 0

(the map `ladderMapF2One` coerces to at the seam), rather than
`tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0`.  The `A`-side connecting
map `δ_A = tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2-(0+1))` stays UD-carrying on
the FREE side (`UA` is satisfiable: `SA.Xᵢ` are finite-level).

Every other hypothesis of `deltaRung_bridge_cup_identityOne` is kept exactly
(the `A`-side `UA/hA₁/hA₂/hA₃`, `hSA`, `hSD`, free/finite data, `hClc`/`hDiv`,
cup-pairing witnesses).  As in the pos-lc / seam-lc compat nodes, the blanket
`hExt` hypothesis is dropped: it is never consumed, only documentary provenance
for `hSD`, which is taken directly.

Both cups sit at the Hom-factor-first orientation, so no graded sign appears here
(the swapped-pairing sign lives in `ladderMapG2One`, handled by the rung square).
This is the variant the seam rung square (`dual-5-3-1-1-6-3`) consumes.

Faithful to `blueprint.tex` `prop:profinite-cup-compat`(v'-β) / `dual:abstract`(ii)
Step 3. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β), UD-free level-compact SEAM (i = 1)
-- blueprint.tex cf:tate-les-lc (ii) (UD-free level-compact seam connecting map, n = 0)
-- blueprint.tex dual:abstract (ii) Step 3 (seam δ-rung coupled cup identity, UD-free)
-- Proof length (62 lines): necessary — as for `deltaRung_bridge_cup_identityOne`, one
-- application of the UD-free seam compat node plus degree recasts, here four (`α`, `cupHat`,
-- `cupAlpha`, the A-side δ) because the node is stated at the literal seam degrees
-- `(2-1, 2, 0+2)`.  The recast lemmas are already extracted (see the sibling's comment); a
-- shared "recast the compat node" lemma would have to quantify over both compat nodes, whose
-- hypotheses differ (UD vs level-compact witnesses), so it would not shorten either proof.
-- The strategy is direct, not circular.
theorem deltaRung_bridge_cup_identityOne_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    -- A-side trivializing subgroup fixing `SA` (satisfiable: `SA.Xᵢ` finite-level)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    -- dual-side level-compact witnesses (in place of the unsatisfiable global `UD`)
    (hLCd₁ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : ClassFieldTheory.IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : ClassFieldTheory.IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : ClassFieldTheory.UNSurjHyp
        (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g)
    -- (`hSlayer`, the cofinal invariants-layer fixed-point short-exactness for the
    -- dual `S`, was removed here: the seam δ-engine is now SES-free — route-1-2.)
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (0 + 1) ⊗
        tateProfinite SA.X₃ (2 - (0 + 1)) ⟶
        tateProfinite C ((0 + 1) + (2 - (0 + 1))))
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ 0 ⊗ tateProfinite SA.X₁ (2 - 0) ⟶
        tateProfinite C (0 + (2 - 0)))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (0 + 1) (2 - (0 + 1)) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) 0 (2 - 0) cupAlpha)
    (hHat : tateProfinite C ((0 + 1) + (2 - (0 + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (0 + (2 - 0)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ 0)
    (α : tateProfinite SA.X₃ (2 - (0 + 1))) :
    (eqToHom hHat).hom (cupHat.hom
        (((ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f
              (groupCohomology.dualSC SA C).g
              (groupCohomology.dualSC SA C).zero
              (TateCohomology.shortExact_function_exact hSD)
              ((Rep.mono_iff_injective _).1 hSD.mono_f)
              hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) • (eqToHom hAl).hom (cupAlpha.hom
          (ahat ⊗ₜ[ℤ] (eqToHom hδ).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1))).hom α)))
      = 0 := by
  classical
  have he : (2 : ℤ) - (0 + 1) = 2 - 1 := by norm_num
  have he2 : (2 : ℤ) - 0 = 2 := by norm_num
  -- Cast `α` from the bridge degree `2-(0+1)` into the seam node degree `2-1`.
  set α' : tateProfinite SA.X₃ (2 - 1) :=
    (eqToHom (show tateProfinite SA.X₃ (2 - (0 + 1)) = tateProfinite SA.X₃ (2 - 1)
        from by rw [he])).hom α with hα'def
  -- Cast `cupHat` into the seam node degree spelling.
  set cupHat' : tateProfinite (groupCohomology.dualSC SA C).X₁ (0 + 1) ⊗
      tateProfinite SA.X₃ (2 - 1) ⟶
      tateProfinite C ((0 + 1) + (2 - 1)) :=
    MonoidalCategory.tensorHom (𝟙 (tateProfinite (groupCohomology.dualSC SA C).X₁ (0 + 1)))
        (eqToHom (show tateProfinite SA.X₃ (2 - 1) = tateProfinite SA.X₃ (2 - (0 + 1))
          from by rw [he]))
      ≫ cupHat ≫
        eqToHom (show tateProfinite C ((0 + 1) + (2 - (0 + 1)))
          = tateProfinite C ((0 + 1) + (2 - 1)) from by rw [he]) with hcupHat'def
  have hcupHat'prop : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
      (groupCohomology.evalPairing SA.X₃ C) (0 + 1) (2 - 1) cupHat' := by
    rw [hcupHat'def]
    exact isProfiniteEvalCupPairing_deg_cast_snd (groupCohomology.evalPairing SA.X₃ C)
      (0 + 1) (2 - (0 + 1)) (2 - 1) he cupHat hcupHat
  -- Cast `cupAlpha` into the seam node degree spelling.
  set cupAlpha' : tateProfinite (groupCohomology.dualSC SA C).X₃ 0 ⊗ tateProfinite SA.X₁ 2 ⟶
      tateProfinite C (0 + 2) :=
    MonoidalCategory.tensorHom (𝟙 (tateProfinite (groupCohomology.dualSC SA C).X₃ 0))
        (eqToHom (show tateProfinite SA.X₁ 2 = tateProfinite SA.X₁ (2 - 0)
          from by rw [he2]))
      ≫ cupAlpha ≫
        eqToHom (show tateProfinite C (0 + (2 - 0)) = tateProfinite C (0 + 2)
          from by rw [he2]) with hcupAlpha'def
  have hcupAlpha'prop : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
      (groupCohomology.evalPairing SA.X₁ C) 0 2 cupAlpha' := by
    rw [hcupAlpha'def]
    exact isProfiniteEvalCupPairing_deg_cast_snd (groupCohomology.evalPairing SA.X₁ C)
      0 (2 - 0) 2 he2 cupAlpha hcupAlpha
  -- Instantiate the UD-free seam LC compat node (`dual-5-3-1-1-6-1`) at the seam degrees.
  have hc := profiniteCup_compat_evalDelta_divisibleSeamLC SA hSA C hSD
    hX₁free hX₁fin hX₂free hX₂fin hX₃fin hClc hDiv
    hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃
    cupHat' cupAlpha' hcupHat'prop hcupAlpha'prop ahat α'
  -- Second-factor reconciliation: the seam node's `tateProfiniteδ SA … (2-1)` (cast to
  -- degree `2`) equals the bridge's `tateProfiniteδ SA … (2-(0+1))` (cast to `2`), same
  -- unified map, degree recast only.  (The first factor is IDENTICAL — both use
  -- `tateδUnbounded (groupCohomology.dualSC SA C).f … 0` — so no first-factor reconciliation.)
  have hδeq :
      (eqToHom (show tateProfinite SA.X₁ ((2 - 1) + 1) = tateProfinite SA.X₁ 2
          from by rw [show (2 : ℤ) - 1 + 1 = 2 from by norm_num])).hom
        ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - 1)).hom α')
        = (eqToHom (show tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ 2
            from by rw [show (2 : ℤ) - (0 + 1) + 1 = 2 from by norm_num])).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1))).hom α) := by
    rw [hα'def]
    exact tateProfiniteδ_deg_cast SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1)) (2 - 1) 2
      he (by norm_num) (by norm_num) α
  -- Push the whole coupled identity through `eqToHom : C (0+2) = C 2`.
  have hh := congrArg (fun z => (eqToHom (show tateProfinite C (0 + 2) = tateProfinite C 2
      from by norm_num)).hom z) hc
  simp only [map_add, map_zsmul, map_zero] at hh
  rw [hδeq, hcupHat'def, hcupAlpha'def, hα'def] at hh
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, eqToHom_refl] at hh
  exact hh

end TateCohomology
