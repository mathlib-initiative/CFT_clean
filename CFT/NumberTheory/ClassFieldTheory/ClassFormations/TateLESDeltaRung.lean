/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact


/-!
# The connecting (δ) rung of the dual-4-4 five-lemma ladder

Task `dual-4-4-les-packaging-1-2-3`.

This module states and proves the **connecting-map rung** of the five-lemma
ladder of `dual:abstract`(i) Step 2 — the square carrying the genuine analytic
content of clause `(v'-α)` of `prop:profinite-cup-compat`.

For a free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₂ = F`,
`SA.X₃ = A`) and its dual short exact sequence `groupCohomology.dualSC SA C : 0 → Hom(A,C) →
Hom(F,C) → Hom(R,C) → 0` (`(dualSC).X₁ = Hom(A,C)`, `(dualSC).X₃ = Hom(R,C)`),
the vertical duality maps `θ` intertwine

* the **upper** connecting map `δ̂` — the level-compact universal-norm snake map
  `ClassFieldTheory.tateδLES` of `groupCohomology.dualSC SA C` at degree `m ≤ -1`, carrying
  `Ĥᵐ(G,Hom(R,C)) → Ĥᵐ⁺¹(G,Hom(A,C))`;
* the **lower** connecting map `tateDual(δ_A)` — the `ℚ/ℤ`-dual of the A-side
  ordinary connecting map `δ_A = tateProfiniteδPosDisc SA … (2-(m+1))`
  (`Ĥ²⁻⁽ᵐ⁺¹⁾(G,A) → Ĥ²⁻ᵐ(G,R)`, the same connecting map the ladder's lower row
  `aSidePositiveTateLES_dual_functionExact_rows` uses),

up to the fixed blueprint sign of `(v'-α)`:

  `θ(δ̂ x)(α) + (-1)^{|m|} · tateDual(δ_A)(θ x)(α) = 0`.

## Reduction

The whole content is the landed node
`ContinuousCohomology.profiniteCup_compat_evalDelta_divisible_neg` (`(v'-α)`,
`prop:profinite-cup-compat-divisible-neg`), whose conclusion is the coupled cup
identity `(δα̂) ∪ α + (-1)^{|m|} · (α̂ ∪ (δα)) = 0` in `H²(G,C)`.  Applying the
whole-group `θ ↔ inv_G ∘ cup` bridge `TateCohomology.thetaLeZeroCts_eq_invG_cup`
(`dual-4-4-les-packaging-1-2-1`) to each vertical, together with `tateDual_apply`
and the additivity of `inv_G`, turns that cup identity into the signed commuting
square.  The upper vertical `θ(A)` runs at degree `m+1 ≤ 0` and the lower vertical
`θ(R)` at degree `m ≤ 0` — two **different** `θ`-degrees, so the square is stated
standalone (not through a single-degree `ThetaResolutionVerticals` bundle).

The residual purely-computational content — transporting the `(v'-α)` conclusion
from its `(q-1, q)` degree spelling into the bridge's `(2-(m+1), 2-m)` spelling
and reconciling the compat connecting map `tateProfiniteδ` with the ladder's
`tateProfiniteδPosDisc` (via `tateProfiniteδPosDisc_eq_δPos`) — is isolated as the
bridge-degree cup identity `deltaRung_bridge_cup_identity` and deferred to a
proof child.  The genuine `θ`/`inv_G`/`tateDual`/sign assembly is discharged here
and machine-checked.

## Faithfulness

The sign is the coupled `(δα̂)∪α + (-1)^{|m|}·α̂∪(δα) = 0` of `(v'-α)`; every
hypothesis of the compat node — `IsLevelCompact`/`LayerUniversalNormsDivisible C`,
the dual level-compactness / continuity / `UNSurjHyp` data, the free-resolution
finiteness of the mapped terms, and the connecting-map trivializing subgroup — is
carried exactly.  No hypothesis is weakened, dropped, or added beyond the compat
node's (plus the discreteness of `SA` used by the ladder's `tateProfiniteδPosDisc`
and the θ-corner incarnation data). -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation
open TateCohomology ContinuousCohomology ClassFieldTheory

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Combine two nested `eqToHom` element-applications into a single one
(`ModuleCat ℤ` proof-irrelevance transport helper). -/
private lemma eqToHom_hom_trans' {X Y Z : ModuleCat ℤ} (h₁ : Y = Z) (h₂ : X = Y) (z : X) :
    (eqToHom h₁).hom ((eqToHom h₂).hom z) = (eqToHom (h₂.trans h₁)).hom z := by
  subst h₁; subst h₂; simp

/-- A round-trip pair of `eqToHom` element-applications cancels. -/
private lemma eqToHom_hom_cancel {X Y : ModuleCat ℤ} (h₁ : Y = X) (h₂ : X = Y) (z : X) :
    (eqToHom h₁).hom ((eqToHom h₂).hom z) = z := by
  subst h₂; simp

open MonoidalCategory in
/-- **Cup-degree transport of `IsProfiniteEvalCupPairing` on the second factor.**
For `q = q'`, transporting an evaluation-cup pairing across the propositional
(`by ring`) degree identity `q = q'` on the positive/Tate second factor yields an
evaluation-cup pairing at `q'`.  Used to recast the `(v'-α)` compat cup `cupHat`
from the bridge degree `2-(m+1)` into the compat degree `(2-m)-1`. -/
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
/-- **Degree recast of the positive integral connecting map `tateProfiniteδPos`.**
For `a = b` (both `≥ 1`) with `a + 1 = t = b + 1`, the connecting map at `b`,
precomposed with the degree cast `A''ᵃ = A''ᵇ` and postcomposed with `A'ᵇ⁺¹ = A'ᵗ`,
agrees with the connecting map at `a` postcomposed with `A'ᵃ⁺¹ = A'ᵗ`. -/
private lemma tateProfiniteδPos_deg_cast
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (a b t : ℤ) (hab : b = a) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hat : a + 1 = t) (hbt : b + 1 = t)
    (x : tateProfinite S.X₃ a) :
    (eqToHom (show tateProfinite S.X₁ (b + 1) = tateProfinite S.X₁ t from by rw [hbt])).hom
        ((tateProfiniteδPos S hS U₀ h₁ h₂ h₃ b hb).hom
          ((eqToHom (show tateProfinite S.X₃ a = tateProfinite S.X₃ b from by rw [hab])).hom x))
      = (eqToHom (show tateProfinite S.X₁ (a + 1) = tateProfinite S.X₁ t from by rw [hat])).hom
          ((tateProfiniteδPos S hS U₀ h₁ h₂ h₃ a ha).hom x) := by
  subst hab
  simp

open MonoidalCategory in
/-- **Concrete `cupHat` evaluation-cup pairing of the δ-rung** at degrees
`(m+1, 2-(m+1))`, `m ≤ -1`.

The first factor `(groupCohomology.dualSC SA C).X₁ = Hom(A,C)` sits in Tate degree
`m + 1 ≤ 0`, so the `p ≤ 0` wrapper `exists_isProfiniteEvalCupPairing` supplies the
evaluation cup satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₃ C`
at the degree pair `(m+1, 2-(m+1))`.  This discharges the `hcupHat` hypothesis of
`deltaRung_bridge_cup_identity` / `thetaDeltaLadderRung`. -/
-- blueprint.tex dual:abstract (i) Step 2 (δ-rung eval cup `cupHat`; prop:profinite-cup-compat)
theorem exists_evalCup_deltaRungHat (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hm : m ≤ -1) :
    ∃ cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
        tateProfinite SA.X₃ (2 - (m + 1)) ⟶
        tateProfinite C ((m + 1) + (2 - (m + 1))),
      IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
    (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) (by omega) (by omega) (by omega)

open MonoidalCategory in
/-- **Concrete `cupAlpha` evaluation-cup pairing of the δ-rung** at degrees
`(m, 2-m)`, `m ≤ -1`.

The first factor `(groupCohomology.dualSC SA C).X₃ = Hom(R,C)` sits in Tate degree `m ≤ 0`, so
the `p ≤ 0` wrapper `exists_isProfiniteEvalCupPairing` supplies the evaluation cup
satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₁ C` at the degree
pair `(m, 2-m)`.  This discharges the `hcupAlpha` hypothesis of
`deltaRung_bridge_cup_identity` / `thetaDeltaLadderRung`. -/
-- blueprint.tex dual:abstract (i) Step 2 (δ-rung eval cup `cupAlpha`; prop:profinite-cup-compat)
theorem exists_evalCup_deltaRungAlpha (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hm : m ≤ -1) :
    ∃ cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ (2 - m) ⟶
        tateProfinite C (m + (2 - m)),
      IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
    (groupCohomology.evalPairing SA.X₁ C) m (2 - m) (by omega) (by omega) (by omega)

/-- **Connecting-map reconciliation of the δ-rung.** Across the second-factor degree
recast `α' = α` (`2-(m+1) = (2-m)-1`), the compat connecting map
`tateProfiniteδ … ((2-m)-1)` agrees with the ladder's discrete positive-degree connecting
map `tateProfiniteδPosDisc … (2-(m+1))`, both landing in `tateProfinite SA.X₁ (2-m)`. -/
private lemma deltaRung_δ_recast
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hd₁ : IsDiscrete SA.X₁) (hd₂ : IsDiscrete SA.X₂) (hd₃ : IsDiscrete SA.X₃)
    (m : ℤ) (hm : m ≤ -1) (he : (2 : ℤ) - (m + 1) = 2 - m - 1)
    (hδ : tateProfinite SA.X₁ ((2 - (m + 1)) + 1) = tateProfinite SA.X₁ (2 - m))
    (α : tateProfinite SA.X₃ (2 - (m + 1))) (α' : tateProfinite SA.X₃ (2 - m - 1))
    (hα' : α' = (eqToHom (show tateProfinite SA.X₃ (2 - (m + 1)) = tateProfinite SA.X₃ (2 - m - 1)
        from by rw [he])).hom α) :
    (eqToHom (show tateProfinite SA.X₁ (2 - m - 1 + 1) = tateProfinite SA.X₁ (2 - m)
        from by rw [show 2 - m - 1 + 1 = 2 - m from by ring])).hom
      ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - m - 1)).hom α')
      = (eqToHom hδ).hom
          ((tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - (m + 1)) (by omega)).hom α) := by
  rw [tateProfiniteδ_pos SA hSA UA hA₁ hA₂ hA₃ (2 - m - 1) (by omega),
    tateProfiniteδPosDisc_eq_δPos SA hSA hd₁ hd₂ hd₃ UA hA₁ hA₂ hA₃ (2 - (m + 1)) (by omega), hα']
  exact tateProfiniteδPos_deg_cast SA hSA UA hA₁ hA₂ hA₃ (2 - (m + 1)) (2 - m - 1) (2 - m)
    he.symm (by omega) (by omega) (by ring) (by ring) α

open MonoidalCategory in
open scoped TensorProduct in
/-- **Bridge-degree form of the `(v'-α)` coupled cup identity.**

This is `ContinuousCohomology.profiniteCup_compat_evalDelta_divisible_neg` transported
from its `(q-1, q, m+q)` degree spelling into the bridge-facing spelling
`(2-(m+1), 2-m, 2)`, with the compat connecting map `tateProfiniteδ` on the second
factor reconciled to the ladder's discrete positive-degree connecting map
`tateProfiniteδPosDisc` (via `ContinuousCohomology.tateProfiniteδPosDisc_eq_δPos`).

The coupled sum lives directly in `Ĥ²(G,C) = tateProfinite C 2` (both cup outputs
recast by `eqToHom`), which is exactly the form the whole-group `inv_G` bridge
`thetaLeZeroCts_eq_invG_cup` consumes in `thetaDeltaLadderRung`.  All hypotheses
are those of the compat node; the second-factor degree recast `hδ` transports
`δ_A α` from `((2-(m+1))+1)` to `(2-m)`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v'-α), bridge-degree recast
theorem deltaRung_bridge_cup_identity
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (hSD : groupCohomology.DualLeftExact SA C)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hCLC : ClassFieldTheory.IsLevelCompact C)
    (hCdiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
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
    (hd₁ : IsDiscrete SA.X₁) (hd₂ : IsDiscrete SA.X₂) (hd₃ : IsDiscrete SA.X₃)
    (m : ℤ) (hm : m ≤ -1)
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
        (((ClassFieldTheory.tateδLES (groupCohomology.dualSC SA C).X₁
                (groupCohomology.dualSC SA C).X₂
                (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
                (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero
                (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)
                hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj m hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) • (eqToHom hAl).hom (cupAlpha.hom
          (ahat ⊗ₜ[ℤ] (eqToHom hδ).hom
            ((tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - (m + 1)) (by omega)).hom α)))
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
  -- Instantiate the compat node at `q := 2 - m`.
  have hc := profiniteCup_compat_evalDelta_divisible_neg SA hSA C hSD
    (by convert hX₁free using 2)
    (by convert hX₁fin using 2)
    (by convert hX₂free using 2)
    (by convert hX₂fin using 2)
    hCLC hCdiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃ m (2 - m) (by ring) hm
    cupHat' cupAlpha hcupHat'prop hcupAlpha ahat α'
  -- Connecting-map reconciliation: compat's `tateProfiniteδ … (q-1)` ↔ the ladder's
  -- `tateProfiniteδPosDisc … (2-(m+1))`, across the second-factor degree recast.
  have hδeq := deltaRung_δ_recast SA hSA UA hA₁ hA₂ hA₃ hd₁ hd₂ hd₃ m hm he hδ α α' hα'def
  -- Push the whole coupled identity through `eqToHom hAl : C (m+(2-m)) = C 2`.
  have hh := congrArg (fun z => (eqToHom hAl).hom z) hc
  simp only [map_add, map_zsmul, map_zero] at hh
  rw [hδeq, hcupHat'def, hα'def] at hh
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, eqToHom_hom_trans', eqToHom_refl] at hh
  exact hh

-- The statement feeds `eSrcR x : tateProfinite (homRep SA.X₁ C) m` (`homRep = (Rep.ihom _).obj`)
-- to `tateδLES (groupCohomology.dualSC SA C) …`, whose source is
-- `tateProfinite ((ihom SA.X₁).obj C) m`: the
-- two agree only by unfolding Mathlib's `CategoryTheory.ihom` (upstream seam; `TateDisc` and
-- `groupCohomology.dualSC` are already `@[implicit_reducible]`).  Without the option the
-- `AddEquiv.apply_symm_apply` rewrite fails (`Did not find an occurrence of the pattern`).
set_option backward.isDefEq.respectTransparency.types false in
open MonoidalCategory in
open scoped TensorProduct in
/-- **δ-rung (connecting-map) square of the dual-4-4 five-lemma ladder**
(blueprint `dual:abstract`(i) Step 2 / `prop:profinite-cup-compat`(v'-α); the
connecting rung of the ladder, carrying the genuine analytic content).

For the free presentation `SA : 0 → R → F → A → 0` and its dual SES
`groupCohomology.dualSC SA C`, the vertical `θ`-maps intertwine the **upper** universal-norm
snake connecting map `δ̂ = tateδLES (dualSC SA C) … m hm` (`Hom(-,C)`-side, degree
`m ≤ -1`, `Ĥᵐ(Hom(R,C)) → Ĥᵐ⁺¹(Hom(A,C))`) with the **lower** `ℚ/ℤ`-dual
`tateDual(δ_A)` of the A-side ordinary connecting map
`δ_A = tateProfiniteδPosDisc SA … (2-(m+1))`, up to the fixed blueprint sign
`(-1)^{|m|}`:

    `θ(A)(δ̂ x)(α) + (-1)^{|m|} · tateDual(δ_A)(θ(R) x)(α) = 0`.

`θ(A)` runs at degree `m+1 ≤ 0` and `θ(R)` at degree `m ≤ 0`.  The proof rewrites
each vertical via the whole-group `θ ↔ inv_G ∘ cup` bridge
`thetaLeZeroCts_eq_invG_cup` (`dual-4-4-les-packaging-1-2-1`) and closes with the
bridge-degree form of `(v'-α)` (`deltaRung_bridge_cup_identity`) pushed through the
additive `inv_G`.  The eval cups of `SA.X₃` and `SA.X₁` are carried as hypotheses
exactly as in `prop:profinite-cup-compat`; the sign is the coupled `(v'-α)` sign
(SOURCE.md faithfulness; no weakening). -/
-- blueprint.tex dual:abstract (i) Step 2 (δ-rung connecting square)
-- blueprint.tex prop:profinite-cup-compat (v'-α)
theorem thetaDeltaLadderRung
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hSD : groupCohomology.DualLeftExact SA C)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hCLC : ClassFieldTheory.IsLevelCompact C)
    (hCdiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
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
    (hd₁ : IsDiscrete SA.X₁) (hd₂ : IsDiscrete SA.X₂) (hd₃ : IsDiscrete SA.X₃)
    (m : ℤ) (hm : m ≤ -1)
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
        tateProfinite SA.X₃ (2 - (m + 1)) ⟶
        tateProfinite C ((m + 1) + (2 - (m + 1))))
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ (2 - m) ⟶
        tateProfinite C (m + (2 - m)))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha)
    (hlcA : ClassFieldTheory.IsLevelCompact (homRep SA.X₃ C))
    (hlcR : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrcA : Additive ↥(homRepProfiniteGrp SA.X₃ C hlcA (m + 1) (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₃ C) (m + 1)))
    (eSrcR : Additive ↥(homRepProfiniteGrp SA.X₁ C hlcR m (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) m))
    (x : Additive ↥(homRepProfiniteGrp SA.X₁ C hlcR m (by omega)))
    (α : TateDisc SA.X₃ (2 - (m + 1))) :
    thetaLeZeroCts SA.X₃ C fmC hCd (m + 1) (by omega) hlcA eSrcA
        (eSrcA.symm ((ClassFieldTheory.tateδLES (groupCohomology.dualSC SA C).X₁
              (groupCohomology.dualSC SA C).X₂
              (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
              (groupCohomology.dualSC SA C).g
              (groupCohomology.dualSC SA C).zero
              (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f)
              hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj m hm).hom (eSrcR x))) α
      + ((-1 : ℤ) ^ m.natAbs) •
         tateDual (M := SA.X₃) (M' := SA.X₁) (j := 2 - (m + 1)) (j' := 2 - m)
          ((tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - (m + 1)) (by omega) ≫
            eqToHom (show tateProfinite SA.X₁ ((2 - (m + 1)) + 1)
                = tateProfinite SA.X₁ (2 - m) from by
              rw [show (2 - (m + 1)) + 1 = 2 - m from by ring])).hom.toAddMonoidHom)
          (thetaLeZeroCts SA.X₁ C fmC hCd m (by omega) hlcR eSrcR x) α = 0 := by
  classical
  have hHat : tateProfinite C ((m + 1) + (2 - (m + 1))) = tateProfinite C 2 := by
    rw [show (m + 1) + (2 - (m + 1)) = 2 from by ring]
  have hAl : tateProfinite C (m + (2 - m)) = tateProfinite C 2 := by
    rw [show m + (2 - m) = 2 from by ring]
  have hδ : tateProfinite SA.X₁ ((2 - (m + 1)) + 1) = tateProfinite SA.X₁ (2 - m) := by
    rw [show (2 - (m + 1)) + 1 = 2 - m from by ring]
  apply QModZd.equiv.injective
  rw [map_add, map_zsmul, map_zero, tateDual_apply,
    thetaLeZeroCts_eq_invG_cup SA.X₃ C fmC hCd (m + 1) (by omega) hlcA eSrcA cupHat hcupHat hHat,
    AddEquiv.apply_symm_apply,
    thetaLeZeroCts_eq_invG_cup SA.X₁ C fmC hCd m (by omega) hlcR eSrcR cupAlpha hcupAlpha hAl]
  have hkey := deltaRung_bridge_cup_identity SA hSA C hSD hX₁free hX₁fin hX₂free hX₂fin
    hCLC hCdiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃ hd₁ hd₂ hd₃ m hm
    cupHat cupAlpha hcupHat hcupAlpha hHat hAl hδ (eSrcR x) α
  have hh := congrArg (invG C fmC hCd) hkey
  rw [map_add, map_zsmul, map_zero] at hh
  exact hh

end ClassFieldTheory
