/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationCupProjectionGenuineDecoupledBase
import CFT.ClassFormations.DeflationCupProjectionNegOne
import CFT.ClassFormations.DeflationCupProjectionNegSucc
import CFT.Foundations.NormKernelChangeOfGroup

/-!
# Decoupled genuine deflation–cup projection: the full-range identity

For a surjection of finite groups `π : Γ' ↠ Γ` with `H := π.ker`, this module
supplies the **full-range** decoupled genuine deflation–cup projection identity
`DeflCupGenuineAt' π hπ p q` over the whole consumer range (`p ≤ 0`, `2 ≤ q`,
`2 ≤ p + q`), which the combinator (`…-2-3-4`) instantiates at each leaf
`(i, 2 - i)`, `i ≤ 0`, to discharge `nakayamaPairing_deflGenuine_eq`.

## Architecture decision: the DIRECT (cochain-level) route

This module records a **route change** decided in task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-3-1-2-3-3-3`.  The predicate is
established **directly**, at each fixed bidegree `(p, q)`, from the explicit
inflation / genuine-deflation / cup cochain formulas, keeping the target datum
`(D, Dbar, chiD)` **fixed** throughout — the compatible-pair transport
`tateCohomologyIsoOfCompatiblePair chiD`, the output inflation
`RelativeInflation.tateInflation π.ker D`, and the honest second-slot inflation
`tateSurjInflation π A` are all applied *pointwise* at the fixed target.  This is
exactly the method of the blueprint's own proof of `eq:finrec-infl-cup`
(`prop:finrec-inflation`), which is "proved above directly on cochains".  The
`(0, 2)` base slot `deflCupGenuine'_base`
(`DeflationCupProjectionGenuineDecoupledBase.lean`) is precisely this direct
argument at `p = 0`, `q = 2`; the full-range statement generalizes it to the
Tate-negative first slot and higher second slot.

### Why the earlier step-based double-induction was RETIRED

The predecessor architecture proved the range from the base `(0, 2)` by a
**dimension-shift double induction**: `deflCupGenuine'_step_left` (lower `p`, shift
the genuine first slot `B` down over `Γ'`) and `deflCupGenuine'_step_right` (raise
`q`, shift the inflated second slot `A` up over `Γ`).  Both steps are **unsound**,
for two independent structural reasons, so *no* dimension-shift induction can reach
the range from the base:

* **Any cup-input dimension shift moves the target.**  The Tate-cup δ-machinery
  (`shiftUpPairingRight A B C φ : A ⊗ shiftUp B ⟶ shiftUp C`,
  `shiftUpPairingLeft`, and the `shiftDown` mirrors) *necessarily* shifts the
  pairing **codomain** together with the shifted input factor — shifting a cup
  slot raises the output degree `p + q`, so the output coefficient must be carried
  by `tateδ` for a dimension-shift SES on the target.  That forces a **shifted
  genuine target companion** `chiD'`.

* **The shifted genuine companion cannot exist.**  Its middle identification
  `Rep.res e (Ind_Γ Dbar) ≅ Rep.quotientToInvariants (Ind_{Γ'} D) N` is FALSE:
  `(Ind_{Γ'} D)^N ≅ Ind_Γ D` (value space the FULL `D`), whereas
  `Ind_Γ Dbar ≅ Ind_Γ (D^N)`; these disagree whenever `N` acts non-trivially on
  `D` (the generic case), with an additional `H^1(N, D)` obstruction because
  `(-)^N` is only left exact.  Deflation does **not** commute with induction.  See
  `tasks/sources/RAISEQ-DEFL-IND-MIDDLE-REFUTATION.md`.  Symmetrically the
  genuine-slot DOWN shift `step_left` needs the invariants short-exactness `hSfix`
  of `shiftDownShortComplex B` under `(-)^N`, which is FALSE for general genuine
  `B` (same `H^1(N, ·) = Ĥ⁰(N, B)` obstruction).

Consequently the genuine companion can never be transported across a degree shift,
so the two step theorems and their companion-datum children were removed; the range
is instead established by the direct route above.

### Why not an honest reduction to `DeflCupAt`

The honest surjection-framework predicate `DeflCupAt` / `deflCupAt_all`
(`DeflationCupProjection.lean`) *does* admit sound dimension shifts (its
`deflCupAt_step_left/right` carry **no** genuine companion), but it **cannot**
produce this identity: `DeflCupAt`'s deflated slot is an *inflated* module
`Rep.res π Y`, whose `H`-invariants collapse (`(Rep.res π Y)^H = Y`), whereas the
genuine slot here is an arbitrary `Γ'`-module `B` (or `ihom(res π A, D)`) whose
`H`-invariants are a strict subobject (`≅ Bbar ⊊ B`).  A slot-braiding bridge does
not help: it only permutes the two cup inputs and cannot turn a genuine module into
an inflated one.  See the module header of `DeflationCupProjectionGenuine.lean`
("which the surjection-framework `DeflCupAt`/`deflCupAt_all` cannot produce").

## Main statement

* `deflCupGenuine'_at` — the full-range decoupled genuine deflation–cup identity
  `DeflCupGenuineAt' π hπ p q`, proved by a **machine-checked three-branch case
  split** on the deflated first slot `p ≤ 0` (mirroring the non-genuine
  `deflCupAt_leg`), dispatching to the first-slot degree strata:
    - `deflCupGenuine'_at_p0` — `p = 0`, general `q ≥ 2` (child `…-3-3-3-1-1`;
      the `(0, 2)` corner is `deflCupGenuine'_base`);
    - `deflCupGenuine'_at_negOne` — `p = -1`, `q ≥ 3` (child `…-3-3-3-1-2`;
      genuine analogue of `deflCupAt_negOne`);
    - `deflCupGenuine'_at_negSucc` — `p = Int.negSucc m` (`p ≤ -2`), `q ≥ m + 3`
      (child `…-3-3-3-1-3`; genuine analogue of `deflCupAt_negSucc`).
  Each stratum's direct cochain proof is genuinely distinct (invariant
  representative at `p = 0`; negative-degree Tate cochain representatives at
  `p < 0`), so the split is a real reduction, not a repackaging.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`
("proved above directly on cochains"), `foundations:dim-shift`,
`foundations:ind-acyclic` (Prop. 1.10)(iii), `tn:nakayama-tate` (dual form).
Refutation of the retired step route:
`tasks/sources/RAISEQ-DEFL-IND-MIDDLE-REFUTATION.md`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology CFT.Cup

namespace CFT.ClassFormations

-- Finite refactor (FACT-1): route every `Fintype` requirement through the single
-- canonical `Fintype.ofFinite` term so raw Tate references stay defeq to the
-- migrated upstream `[Finite G]` objects.
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
private noncomputable local instance instFintypeOfFiniteDeflationCupProjectionGenuineDecoupledRange
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## General-degree genuine-range helper lemmas

The base slot `deflCupGenuine'_base` reduces its `(0, 2)` cochain crux through two
degree-`2`-specialised bridges (`tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass`
and `deflGenuine_output_inflation_tateCocycleClass`).  The three first-slot strata
below (`p = 0` general `q`, `p = -1`, `p ≤ -2`) all land at an arbitrary output
Tate degree `q' = p + q ≥ 2`, so they need the **general-degree** analogues of
those two bridges.  Both generalizations are mechanical copies of the degree-`2`
proofs (the underlying comparison lemmas
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`,
`deflGenuine_output_inflation`, `tateInf_tateCocycleClass`,
`tateCocycleClass_fintype_transport` are all already general in `n`), collected here
for reuse by every stratum. -/

-- blueprint.tex foundations:conj (Prop. 1.18) — compatible-pair Tate iso cochain form, general
-- degree
/-- **General-degree cochain form of the compatible-pair Tate iso.**  The `n ≥ 1`
analogue of `tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass`
(`DeflationCupProjection.lean`, degree `2`): for a group isomorphism `e : H₁ ≃* H₂`,
a compatible coefficient iso `φ : Rep.res e B ≅ A`, and an inhomogeneous `n`-cocycle
`y`, the Tate iso sends the class of `y` to the class of the relabeled cochain
`CFT.Cup.pull e.toMonoidHom φ.hom n y`.  Proof identical to the degree-`2` case,
using the general-`n` comparison lemma
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`. -/
theorem tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass_gen
    {H₁ H₂ : Type} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep ℤ H₁} {B : Rep ℤ H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) [NeZero n]
    (y : (Fin n → H₂) → B) (hy : inhomogeneousCochains.d B n y = 0) :
    (Foundations.tateCohomologyIsoOfCompatiblePair e φ (n : ℤ)).hom
        (CFT.Cup.tateCocycleClass B n y hy)
      = CFT.Cup.tateCocycleClass A n
          (CFT.Cup.pull e.toMonoidHom φ.hom n y)
          (CFT.Cup.d_pull_eq_zero e.toMonoidHom φ.hom n y hy) := by
  have hcmp := Foundations.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    e φ n
  have happ := congrArg
    (fun m : tateCohomology B (n : ℤ) ⟶ _ =>
      m.hom (CFT.Cup.tateCocycleClass B n y hy)) hcmp
  simp only [ModuleCat.comp_apply, CFT.Cup.tateCocycleClass] at happ
  rw [Iso.inv_hom_id_apply, CFT.Cup.map_π_cocyclesMk] at happ
  have hgoal := congrArg
    (fun t => (Foundations.tateCohomologyIsoGroupCohomology A n).inv.hom t) happ
  simp only at hgoal
  rw [Iso.hom_inv_id_apply] at hgoal
  simp only [CFT.Cup.tateCocycleClass]
  exact hgoal

omit [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex foundations:inf (Def. 1.15) — output-inflation on a cocycle class, general degree
/-- **General-degree output-inflation bridge on a cocycle class.**  The general-`n`
analogue of `deflGenuine_output_inflation_tateCocycleClass`
(`DeflationCupProjectionGenuineDecoupledBase.lean`, degree `2`): the genuine-fine
relative Tate inflation `RelativeInflation.tateInflation π.ker M n` sends the
fixed-layer cocycle class `tateCocycleClass (Rep.quotientToInvariants M π.ker) n y hy` to the
inflated cocycle class `tateCocycleClass M n (infCochain M π.ker n y)`.  Combines
`deflGenuine_output_inflation` (dissolving the `Fintype (Γ' ⧸ π.ker)` diamond),
`tateCocycleClass_fintype_transport`, and `tateInf_tateCocycleClass`. -/
theorem deflGenuine_output_inflation_tateCocycleClass_gen
    (π : Γ' →* Γ) (hπ : Function.Surjective π) [Finite (Γ' ⧸ π.ker)]
    (M : Rep ℤ Γ') (n : ℕ) [NeZero n] (hn : 1 ≤ (n : ℤ))
    (y : (Fin n → Γ' ⧸ π.ker) → (Rep.quotientToInvariants M π.ker))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants M π.ker) n y = 0) :
    (RelativeInflation.tateInflation π.ker M n).hom
        (CFT.Cup.tateCocycleClass (Rep.quotientToInvariants M π.ker) n y hy)
      = CFT.Cup.tateCocycleClass M n (CFT.ProfiniteCup.infCochain M π.ker n y)
          (CFT.ProfiniteCup.infCochain_isCocycle M π.ker n y hy) := by
  rw [deflGenuine_output_inflation π hπ M n
    (CFT.Cup.tateCocycleClass (Rep.quotientToInvariants M π.ker) n y hy)]
  rw [tateCocycleClass_fintype_transport (Fintype.ofFinite _) (Fintype.ofFinite _)
    (Rep.quotientToInvariants M π.ker) n y hy]
  exact CFT.ProfiniteCup.tateInf_tateCocycleClass M π.ker n hn y hy

-- blueprint.tex tn:nakayama-tate (dual form) — genuine deflation on a negative Tate class (q ≤ -2)
/-- **Genuine deflation on an explicit negative Tate class (`p = Int.negSucc m`,
`p ≤ -2`).**  The genuine analogue of `deflation_tateH0Class` +
`deflGenuine_inner_factor` at the negative first slot: the generic genuine
deflation `genuineDeflation π hπ B Bbar χ (Int.negSucc m)` sends the explicit
complete-resolution class `tateNegClass B m x₀ hx₀` to a `tateNegClass Bbar m xbar
hxbar`.  Because `genuineDeflation = deflation B π.ker ≫ (isoOCP χ).inv`, the
deflation leg is the honest subgroup fibre-sum deflation over `π.ker`
(`deflation_tateNegClass_fiberwise'`, giving the `Rep.quotientToInvariants B π.ker`-valued `xbar₀`
with the `mk' π.ker`-fibre-sum `hX₀`), and the `.inv` leg is the compatible-pair
relabel along `(kerQuotEquiv π hπ, χ)`
(`tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass`, giving `xbar` with
`xbar tbar = χ.inv (xbar₀ (e.symm ∘ tbar))`, `e := kerQuotEquiv π hπ`).  Both value
characterizations are exposed for the downstream cochain crux. -/
theorem genuineDeflation_tateNegClass (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (B : Rep ℤ Γ') (Bbar : Rep ℤ Γ)
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    (m : ℕ) [NeZero m] (hp : (Int.negSucc m : ℤ) ≤ 0)
    (x₀ : Rep.EquivariantValueFun B (Fin (m + 1) → Γ'))
    (hx₀ : CFT.Foundations.IsCompleteResolutionCocycle B m x₀) :
    ∃ (xbar₀ : Rep.EquivariantValueFun (Rep.quotientToInvariants B π.ker) (Fin (m + 1)
        → Γ' ⧸ π.ker))
      (xbar : Rep.EquivariantValueFun Bbar (Fin (m + 1) → Γ))
      (hxbar : CFT.Foundations.IsCompleteResolutionCocycle Bbar m xbar),
      (genuineDeflation π hπ B Bbar χ (Int.negSucc m) hp).hom
          (CFT.Cup.tateNegClass B m x₀ hx₀)
        = CFT.Cup.tateNegClass Bbar m xbar hxbar
      ∧ (∀ sbar : Fin (m + 1) → Γ' ⧸ π.ker,
          ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → (Rep.quotientToInvariants B π.ker)) sbar : B)
            = ∑ τ : {τ : Fin (m + 1) → Γ' //
                  (fun i => QuotientGroup.mk' π.ker (τ i)) = sbar},
                ((x₀ : (Fin (m + 1) → Γ') → B) τ.1 : B))
      ∧ (∀ tbar : Fin (m + 1) → Γ,
          ((xbar : (Fin (m + 1) → Γ) → Bbar) tbar : Bbar)
            = χ.inv.hom ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → (Rep.quotientToInvariants B π.ker))
                (fun i => (kerQuotEquiv π hπ).symm (tbar i)))) := by
  -- Honest subgroup fibre-sum deflation over `π.ker`.
  obtain ⟨xbar₀, hxbar₀, hdefl₀, hX₀⟩ :=
    CFT.ProfiniteCup.deflation_tateNegClass_fiberwise' B π.ker m x₀ hx₀ hp
  -- Compatible-pair relabel `.inv` along `(kerQuotEquiv π hπ, χ)`.
  obtain ⟨xbar, hxbar, hrelabel, hval⟩ :=
    tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass
      (kerQuotEquiv π hπ) χ m xbar₀ hxbar₀
  refine ⟨xbar₀, xbar, hxbar, ?_, hX₀, hval⟩
  -- Unfold `genuineDeflation` and chain the two legs.
  rw [genuineDeflation]
  simp only [ModuleCat.comp_apply]
  rw [hdefl₀, hrelabel]

/-! ## The three first-slot degree strata

Exactly as the non-genuine full range `deflCupAt_leg`
(`DeflationCupProjectionLeg.lean`) dispatches its deflated (second) slot to the
three branch lemmas `deflCupAt_base_gen` / `deflCupAt_negOne` / `deflCupAt_negSucc`
according to the deflated degree, the decoupled genuine range is established by
splitting the deflated **first** slot `p ≤ 0` into the three strata `p = 0`,
`p = -1`, `p ≤ -2`, each of which is proved by a categorically different direct
cochain argument (a `Γ'`-invariant representative at `p = 0`; a genuine
negative-degree Tate cochain representative at `p < 0`, mirroring
`DeflationCupProjectionNegOne` / `DeflationCupProjectionNegSucc`).  The `p = 0`,
`q = 2` corner is exactly `deflCupGenuine'_base`.

The three stratum lemmas below are stated and their genuinely-distinct direct
cochain proofs are deferred to their own children (each strictly smaller than the
full range: one fixed first-slot degree stratum).  The full-range dispatch
`deflCupGenuine'_at` is a machine-checked case split that consumes them. -/

omit [DecidableEq Γ'] [DecidableEq Γ] in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex eq:finrec-infl-cup — decoupled genuine deflation–cup, first slot `p = 0`
/-- **First-slot stratum `p = 0`** of the decoupled genuine deflation–cup identity,
for every second-slot degree `q ≥ 2`.  Generalizes the `(0, 2)` corner
`deflCupGenuine'_base` (which fixes `q = 2`) to arbitrary `q ≥ 2`, keeping the
first-slot representative a `Γ'`-invariant of `B` (`exists_tateH0Class`,
`deflation_tateH0Class`, `deflGenuine_inner_factor`) and the second-slot
representative an inhomogeneous `q`-cocycle (`exists_tateCocycleClass A q`); the
native `(0, q)` Tate-cup formula `tateCup_explicit_p0` is already general in `q`,
as is the honest second-slot inflation `tateSurjInflation_tateCocycleClass_gen`.
The target datum `(D, Dbar, chiD)` stays FIXED. -/
-- Long proof (≈96 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: representatives, genuine deflation, two explicit `(0, n)`
--   cups, the fused degree cast, then the cochain reconciliation `hcochain`; ≈25 lines comments.
-- * Extract / fix a construction?  The cochain step mirrors `deflCupGenuine'_base_cochain_eq`;
--   the degree-cast fusing is `eqToHom_hom_eqToHom_hom`/`tateInflation_hom_eqToHom` (extracted).
-- * Suboptimal or circular?  No.
theorem deflCupGenuine'_at_p0 (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] (q : ℤ) (hq : 2 ≤ q) :
    DeflCupGenuineAt' π hπ 0 q (le_refl 0) hq (by omega) := by
  classical
  -- Reduce the integer second-slot degree `q ≥ 2` to a natural number `n ≥ 2`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) := ⟨q.toNat, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (0 + n) := ⟨by omega⟩
  intro B Bbar χ A _ _ D Dbar chiD phibar φ' hcompat x y
  -- Represent the degree-`0` genuine class `x` by a `Γ'`-invariant of `B` and the
  -- degree-`n` class `y` by an inhomogeneous `n`-cocycle on `Γ` (`A`-valued).
  obtain ⟨x₀, rfl⟩ := CFT.ProfiniteCup.exists_tateH0Class B x
  obtain ⟨yc, hyc, rfl⟩ := CFT.ProfiniteCup.exists_tateCocycleClass A n y
  -- Unfold the generic genuine deflation to the honest Tate deflation over `π.ker`
  -- transported through the compatible pair `(kerQuotEquiv, χ)`, and evaluate it on
  -- the degree-`0` genuine class via `deflation_tateH0Class`.
  simp only [genuineDeflation, ModuleCat.comp_apply]
  rw [CFT.ProfiniteCup.deflation_tateH0Class]
  -- Convert the LHS first factor to `tateH0Class Bbar xbar` for the χ-matched invariant.
  rw [deflGenuine_inner_factor π hπ χ
    (CFT.ProfiniteCohomology.invariantsInclToFixed B π.ker x₀)]
  -- RHS: push the honest degree-`n` inflation through the `A`-cocycle class, then make
  -- the `Γ'`-cup explicit at the native `(0, n)` orientation.
  rw [tateSurjInflation_tateCocycleClass_gen π A n (by omega) yc hyc]
  erw [CFT.Cup.tateCup_explicit_p0 B (Rep.res π A) D φ' x₀ n
    (CFT.Cup.pull π (𝟙 (Rep.res π A)) n yc)
    (CFT.Cup.d_pull_eq_zero π (𝟙 (Rep.res π A)) n yc hyc)]
  -- Make the LHS `Γ`-cup explicit at the native `(0, n)` orientation.
  set xbar := Classical.choose (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) χ
    (CFT.ProfiniteCohomology.invariantsInclToFixed B π.ker x₀)) with hxbar_def
  rw [CFT.Cup.tateCup_explicit_p0 Bbar A Dbar phibar xbar n yc hyc]
  -- Push the `chiD` compatible-pair transport onto the cochain.  Degrees are all
  -- `0 + n` here (the native output length of the `(0, n)`-cup), which is defeq to
  -- the predicate's `((0 : ℤ) + ↑n).toNat` but not to the literal `n`.
  erw [tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass_gen (kerQuotEquiv π hπ) chiD (0 + n)
    (fun g => phibar.hom (((CFT.Cup.cupCochain Bbar A 0 n) fun _ => (xbar : Bbar)) yc g))]
  -- Output-inflation reconciliation `tateInflation ⇝ tateInf` followed by
  -- `tateInf_tateCocycleClass`.
  erw [deflGenuine_output_inflation_tateCocycleClass_gen π hπ D (0 + n) (by omega) _ _]
  -- The pointwise cochain identity reconciling the downstairs transported pairing
  -- `chiD ∘ phibar` (inflated) with the upstairs pairing `φ'` — the genuinely-smaller
  -- mathematical crux, deferred to the child task.
  have hcochain_eq :
      CFT.ProfiniteCup.infCochain D π.ker (0 + n)
          (CFT.Cup.pull (kerQuotEquiv π hπ).toMonoidHom chiD.hom (0 + n) fun g =>
            phibar.hom (((CFT.Cup.cupCochain Bbar A 0 n) fun _ => (xbar : Bbar)) yc g))
        = fun g => φ'.hom (((CFT.Cup.cupCochain B (Rep.res π A) 0 n) fun _ => (x₀ : B))
            (CFT.Cup.pull π (𝟙 (Rep.res π A)) n yc) g) := by
    -- **Machine-checked cochain identity, general degree `(0, n)`.**  This is the
    -- verbatim general-degree analogue of the literal-degree-`2` cochain core proved
    -- in `deflCupGenuine'_base`: the cup-collapse lemmas `pairing_cupCochain_zero` /
    -- `leftCupHom_hom_apply` are degree-generic in `q`, so the entire argument goes
    -- through with `n` in place of `2`.  Reduce, pointwise, to the fixed-layer scalar
    -- pairing identity `quotientToInvariants_lift ∘ chiD ∘ phibar` on `xbar ⊗ w`
    -- equals `φ'` on `x₀ ⊗ w`, via `hcompat` + the χ-match.
    funext g
    simp only [CFT.ProfiniteCup.infCochain, CFT.Cup.pull]
    -- Relabel the quotient group elements `e [g i] = π (g i)`.
    have hg : (fun i => (kerQuotEquiv π hπ).toMonoidHom
          (QuotientGroup.mk' π.ker (g i))) = (fun i => π (g i)) := by
      funext i
      rw [QuotientGroup.mk'_apply]
      exact kerQuotEquiv_mk π hπ (g i)
    rw [hg]
    -- Collapse the `p = 0` cups through the pairings on both sides.
    rw [CFT.Cup.pairing_cupCochain_zero, CFT.Cup.leftCupHom_hom_apply,
      CFT.Cup.pairing_cupCochain_zero, CFT.Cup.leftCupHom_hom_apply, CFT.Cup.pull]
    -- The χ-match: the underlying vector of `χ.hom xbar` in `Rep.quotientToInvariants B π.ker` is
    -- `x₀`.
    have hspec := Classical.choose_spec (exists_invariant_of_compatiblePair
      (kerQuotEquiv π hπ) χ (CFT.ProfiniteCohomology.invariantsInclToFixed B π.ker x₀))
    rw [← hxbar_def] at hspec
    -- Fold the goal's LHS `chiD.hom (phibar t)` into the composite morphism.
    have hres : ∀ z : (Bbar ⊗ A : Rep ℤ Γ),
        ((Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar) z = phibar z :=
      fun _ => rfl
    simp only [Representation.IntertwiningMap.toLinearMap_apply]
    rw [← hres, ← Rep.comp_apply, ← hcompat]
    -- Pin every carrier's `Module ℤ` to its `hV2`/submodule instance to kill the diamond.
    let : Module ℤ ↑(Rep.quotientToInvariants B π.ker) := (Rep.quotientToInvariants B π.ker).hV2
    let : Module ℤ ↑(Rep.quotientToInvariants (Rep.res π A) π.ker) :=
        (Rep.quotientToInvariants (Rep.res π A) π.ker).hV2
    let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar) :=
      (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar).hV2
    let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom A) :=
      (Rep.res (kerQuotEquiv π hπ).toMonoidHom A).hV2
    let : Module ℤ ↑D := D.hV2
    let : Module ℤ ↥(Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)) :=
      (Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)).module
    erw [Rep.comp_apply]; rw [Rep.comp_apply]; erw [Representation.IntertwiningMap.tensor_apply]
    rw [← hspec]
    have hqf : ∀ Z : ↑(Rep.quotientToInvariants (B ⊗ Rep.res π A) π.ker),
        (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
            ((ConcreteCategory.hom (fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker)) Z)
          = (Rep.Hom.hom φ') (Z : ↑(B ⊗ Rep.res π A)) := fun _ => rfl
    rw [hqf, tensorCoeff_hom_apply_tmul, Rep.id_apply]
    rfl
  exact CFT.FiniteReciprocity.tateCocycleClass_congr D (0 + n) _ _ hcochain_eq

-- blueprint.tex foundations:tate-def (Def. 1.11) — proof-irrelevant congruence of tateNegOneClass
/-- **The degree-`(-1)` explicit class depends only on the underlying norm-kernel
vector.**  If `x = x'` in `A`, then `tateNegOneClass A x hx = tateNegOneClass A x' hx'`
regardless of the two (propositional, hence irrelevant) norm-kernel side conditions.
Proof: `subst` the vector equality; the two side-condition proofs are then defeq by
proof irrelevance.  Used by `exists_normKerMatched_compatiblePair_negOne` to relabel
`χ.hom.hom (χ.inv.hom v)` back to `v`. -/
theorem tateNegOneClass_congr {k G : Type} [CommRing k] [Group G] [Finite G]
    (A : Rep k G) {x x' : A}
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (hx' : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x') = 0)
    (h : x = x') :
    CFT.Cup.tateNegOneClass A x hx = CFT.Cup.tateNegOneClass A x' hx' := by
  subst h; rfl

omit [Finite Γ'] [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex foundations:conj (Prop. 1.18) — negOne genuine inner-factor `.inv` transport
/-- **Existence of a χ-matched norm-kernel class across the compatible-pair `.inv`
at degree `-1`.**  The degree-`(-1)` genuine analogue of
`deflGenuine_inner_factor` / `exists_invariant_of_compatiblePair`
(`DeflationCupProjectionGenuineDecoupledBase.lean`, degree `0`): for the genuine
first-slot compatible pair `(kerQuotEquiv π hπ, χ)` and a norm-kernel representative
`v ∈ ₙ(Rep.quotientToInvariants B π.ker)` (`hv`), the inverse compatible-pair Tate iso
`(tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) χ (-1)).inv` sends
`tateNegOneClass (Rep.quotientToInvariants B π.ker) v` back to a norm-kernel class
`tateNegOneClass Bbar w` over `Bbar` (with `w := χ.inv.hom v` up to norm-kernel
bookkeeping).  This is the `.inv` restatement of
`tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass`
(`DeflationCupProjectionNegOne.lean`), obtained by `Iso.inv_hom_id` after producing
the χ-matched norm-kernel `w`; the norm-kernel side condition transports because a
`Rep` iso commutes with the coefficient norm.  Consumed by
`deflCupGenuine'_at_negOne` to turn the honestly-deflated first slot
`(isoOCP χ (-1)).inv (tateNegOneClass (Rep.quotientToInvariants B π.ker) (normToInvariants B π.ker
b))`
into `tateNegOneClass Bbar w`. -/
-- Long proof (≈46 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the witness `χ.inv v` plus the side condition transported
--   through the compatible-pair iso at degree `-1`; ≈12 lines are comments.
-- * Extract / fix a construction?  No reusable piece beyond `tateCohomologyIsoOfCompatiblePair`.
-- * Suboptimal or circular?  No.
theorem exists_normKerMatched_compatiblePair_negOne
    {Bbar : Rep ℤ Γ} {B : Rep ℤ Γ'} (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    (v : (Rep.quotientToInvariants B π.ker))
    (hv : (CFT.Foundations.normCoinvariantsToInvariants (Rep.quotientToInvariants B π.ker)).hom
            (((Rep.coinvariantsMk ℤ (Γ' ⧸ π.ker)).app (Rep.quotientToInvariants B π.ker)).hom v)
                = 0) :
    ∃ (w : Bbar) (hw : (CFT.Foundations.normCoinvariantsToInvariants Bbar).hom
            (((Rep.coinvariantsMk ℤ Γ).app Bbar).hom w) = 0),
      χ.hom.hom w = v ∧
      (Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) χ (-1)).inv.hom
          (CFT.Cup.tateNegOneClass (Rep.quotientToInvariants B π.ker) v hv)
        = CFT.Cup.tateNegOneClass Bbar w hw := by
  -- The χ-matched representative over `Bbar`: `w := χ.inv.hom v` (same underlying vector).
  -- `χ.hom.hom w = v` because `χ` is an iso (`Iso.inv_hom_id`).
  have hxv : χ.hom.hom (χ.inv.hom v) = v := Iso.inv_hom_id_apply χ v
  -- Norm-kernel side condition for `w` over `Γ`, transported from `hv` by the two
  -- coherence squares: same-group across `χ` (over `Γ' ⧸ π.ker`) then change-of-group
  -- across `e = kerQuotEquiv` (from `Γ' ⧸ π.ker` to `Γ`).  A `Rep` iso and a
  -- change-of-group relabel both commute with the coefficient norm `N_G`.
  have hw : (CFT.Foundations.normCoinvariantsToInvariants Bbar).hom
            (((Rep.coinvariantsMk ℤ Γ).app Bbar).hom (χ.inv.hom v)) = 0 := by
    -- The coinvariants class of `w` over `Γ' ⧸ π.ker` in `Rep.res kerQuotEquiv Bbar`.
    set z := ((Rep.coinvariantsMk ℤ (Γ' ⧸ π.ker)).app
        (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar)).hom (χ.inv.hom v) with hz
    -- Step 1: same-group iso `χ : Rep.res kerQuotEquiv Bbar ≅ Rep.quotientToInvariants B π.ker`.
    -- `coinvariantsIsoEquiv χ z = [χ.hom w] = [v]` (defeq `mk`/`coinvariantsMk`).
    have hiso : coinvariantsIsoEquiv χ z
        = ((Rep.coinvariantsMk ℤ (Γ' ⧸ π.ker)).app (Rep.quotientToInvariants B π.ker)).hom v := by
      have hmk := coinvariantsIsoEquiv_mk χ (χ.inv.hom v)
      rw [hxv] at hmk
      rw [hz]; exact hmk
    have h1 := normCoinvariantsToInvariants_iso_comm χ z
    rw [hiso, hv] at h1
    have hinner1 :
        (CFT.Foundations.normCoinvariantsToInvariants
            (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar)).hom z = 0 :=
      (invariantsIsoEquiv χ).map_eq_zero_iff.1 h1
    -- Step 2: change-of-group `kerQuotEquiv : (Γ' ⧸ π.ker) ≃* Γ` on `Bbar`.
    have h2 := normCoinvariantsToInvariants_res_comm (kerQuotEquiv π hπ) Bbar z
    have hres : coinvariantsResEquiv (kerQuotEquiv π hπ) Bbar z
        = ((Rep.coinvariantsMk ℤ Γ).app Bbar).hom (χ.inv.hom v) := by
      rw [hz]; exact coinvariantsResEquiv_mk (kerQuotEquiv π hπ) Bbar (χ.inv.hom v)
    rw [hinner1, map_zero, hres] at h2
    exact h2.symm
  refine ⟨χ.inv.hom v, hw, hxv, ?_⟩
  -- The transported side condition on the `Rep.quotientToInvariants` slot (equals `hv` after
  -- `hxv`).
  have hb' : (CFT.Foundations.normCoinvariantsToInvariants (Rep.quotientToInvariants B π.ker)).hom
        (((Rep.coinvariantsMk ℤ (Γ' ⧸ π.ker)).app (Rep.quotientToInvariants B π.ker)).hom
          (χ.hom.hom (χ.inv.hom v))) = 0 := by
    rw [hxv]; exact hv
  -- The `.hom` transport identity, relabelled `χ.hom.hom (χ.inv.hom v) = v`.
  have h := tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass
    (kerQuotEquiv π hπ) χ (χ.inv.hom v) hw hb'
  rw [tateNegOneClass_congr (Rep.quotientToInvariants B π.ker) hb' hv hxv] at h
  -- Apply `.inv` and cancel via `Iso.hom_inv_id`.
  rw [← h, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

-- Degree-cast bookkeeping for the `p = -1` stratum output reconciliation.
/-- **Fusion of two applied degree-cast `eqToHom`s** on `ModuleCat ℤ`.  Purely
technical: `(eqToHom h₁).hom ((eqToHom h₂).hom z) = (eqToHom (h₂.trans h₁)).hom z`.
Used to collapse the *predicate degree cast* composed with the *cup degree bridge*
into a single cast `Ĥ(m+1) ≅ Ĥ((-1+(m+2)).toNat)` in `deflCupGenuine'_at_negOne`. -/
theorem eqToHom_hom_eqToHom_hom {X Y Z : ModuleCat ℤ} (h₁ : Y = Z) (h₂ : X = Y) (z : X) :
    (eqToHom h₁).hom ((eqToHom h₂).hom z) = (eqToHom (h₂.trans h₁)).hom z := by
  subst h₁; subst h₂; simp

-- Degree-cast commutation of the compatible-pair transport (moves the cast outward).
/-- **Compatible-pair transport commutes with a degree-cast `eqToHom`.**  For
`h : a = c` in `ℤ`, the transport at degree `c` applied to the `a→c` cast of `z`
equals the `a→c` cast (on the target module) of the transport at degree `a`.
Proof by `subst h`.  Lets `deflCupGenuine'_at_negOne` move the fused output degree
cast past `tateCohomologyIsoOfCompatiblePair chiD` so the transport acts at the
honest degree `m + 1` (where `tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass_gen`
applies). -/
theorem tateCohomologyIsoOfCompatiblePair_hom_eqToHom
    {H₁ H₂ : Type} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep ℤ H₁} {B : Rep ℤ H₂} (φ : Rep.res e.toMonoidHom B ≅ A)
    {a c : ℤ} (h : a = c) (z : tateCohomology B a) :
    (Foundations.tateCohomologyIsoOfCompatiblePair e φ c).hom
        ((eqToHom (congrArg (tateCohomology B) h)).hom z)
      = (eqToHom (congrArg (tateCohomology A) h)).hom
          ((Foundations.tateCohomologyIsoOfCompatiblePair e φ a).hom z) := by
  subst h; simp

omit [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
-- Degree-cast commutation of the genuine output inflation (moves the cast outward).
/-- **Genuine relative inflation commutes with a degree-cast `eqToHom`.**  For a
natural degree `c` and `h : a = (c : ℤ)`, the inflation at degree `c` applied to the
`a→c` cast of `z` equals the `a→c` cast (on the target) of the inflation read at
the natural degree matching `a`.  Here `a` is supplied as `(b : ℕ)` cast so the
inflation on the right is well-typed at degree `b`.  Proof by `subst`.  Lets
`deflCupGenuine'_at_negOne` move the fused output degree cast past
`RelativeInflation.tateInflation` so the inflation acts at the honest degree
`m + 1`. -/
theorem tateInflation_hom_eqToHom (π : Γ' →* Γ) [Finite (Γ' ⧸ π.ker)]
    (M : Rep ℤ Γ') {b c : ℕ} [NeZero b] [NeZero c] (h : (b : ℤ) = (c : ℤ))
    (z : tateCohomology (Rep.quotientToInvariants M π.ker) (b : ℤ)) :
    (RelativeInflation.tateInflation π.ker M c).hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants M π.ker)) h)).hom z)
      = (eqToHom (congrArg (tateCohomology M) h)).hom
          ((RelativeInflation.tateInflation π.ker M b).hom z) := by
  have hbc : b = c := by exact_mod_cast h
  subst hbc; simp

section NegOneCrux
-- `port-source` pinned `attribute [local instance 100000] Rep.hV2 Submodule.module` here (the
-- `Rep.hV2` half is dead since `TechDebt.md` §C17); the port standard (rule 1) forbids
-- `attribute [local instance]`, so a named section-local instance carries the `Submodule.module`
-- datum (idiom of `CFT/ClassFormations/DeflationSurjNegCochain.lean`): without it a bare
-- `⊗ₜ[ℤ]` on an invariants carrier synthesizes `AddCommGroup.toIntModule` instead.
private noncomputable local instance (priority := 100000) instSubmoduleModuleDCPGDR
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex eq:finrec-infl-cup — pointwise fixed-layer pairing bridge
/-- **Pointwise fixed-layer pairing bridge.**  On underlying vectors `vB : Bbar`,
`vA : A`, the downstairs transported inflated pairing `qtiLift_D ∘ chiD ∘ phibar`
agrees with the upstairs pairing `φ'` after matching the first factor through
`χ.hom`.  Element-level extraction of the fixed-layer compatibility datum
`hcompat`; owning this defeq once keeps the per-`t` term of the `p = -1` cochain
crux free of the res-tensor `Module ℤ` diamond (technique 1). -/
theorem genuineFixedPairing_bridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    {B : Rep ℤ Γ'} {Bbar : Rep ℤ Γ}
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    {A : Rep ℤ Γ}
    {D : Rep ℤ Γ'} {Dbar : Rep ℤ Γ}
    (chiD : Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar ≅ Rep.quotientToInvariants D π.ker)
    (phibar : Bbar ⊗ A ⟶ Dbar) (φ' : B ⊗ Rep.res π A ⟶ D)
    (hcompat :
      MonoidalCategory.tensorHom χ.hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff B (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar ≫ chiD.hom)
    (vB : Bbar) (vA : A) :
    (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)).hom
        (chiD.hom.hom (phibar.hom (vB ⊗ₜ[ℤ] vA)))
      = φ'.hom ((χ.hom.hom vB : B) ⊗ₜ[ℤ] vA) := by
  have hres : ∀ z : (Bbar ⊗ A : Rep ℤ Γ),
      ((Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar) z = phibar z :=
    fun _ => rfl
  rw [← hres, ← Rep.comp_apply, ← hcompat]
  let : Module ℤ ↑(Rep.quotientToInvariants B π.ker) := (Rep.quotientToInvariants B π.ker).hV2
  let : Module ℤ ↑(Rep.quotientToInvariants (Rep.res π A) π.ker) :=
      (Rep.quotientToInvariants (Rep.res π A) π.ker).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom A) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom A).hV2
  let : Module ℤ ↑D := D.hV2
  let : Module ℤ ↥(Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)) :=
    (Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)).module
  erw [Rep.comp_apply]; rw [Rep.comp_apply]; erw [Representation.IntertwiningMap.tensor_apply]
  have hqf : ∀ Z : ↑(Rep.quotientToInvariants (B ⊗ Rep.res π A) π.ker),
      (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
          ((ConcreteCategory.hom (fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker)) Z)
        = (Rep.Hom.hom φ') (Z : ↑(B ⊗ Rep.res π A)) := fun _ => rfl
  rw [hqf, tensorCoeff_hom_apply_tmul]
  rfl

omit [DecidableEq Γ'] [DecidableEq Γ] in
set_option backward.isDefEq.respectTransparency false in
/-- **Cochain crux of the `p = -1` stratum** (extracted from `deflCupGenuine'_at_negOne`).
The inflated `chiD`-transport of the downstairs `(-1, m+2)` cup cochain on `w` equals the
upstairs cup cochain on `b`, whenever `χ` matches `w` with the norm `N_{ker π} b`. -/
-- Long proof (≈92 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: a fibrewise reindexing of the `ker π`-norm against a
--   section `s` of `π`, through `genuineFixedPairing_bridge`.
-- * Extract / fix a construction?  This proof *is* the extraction from
--   `deflCupGenuine'_at_negOne` (174 lines at port-source).
-- * Suboptimal or circular?  No: a straight cochain computation.
theorem deflCupGenuine'_negOne_cochain_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    {B : Rep ℤ Γ'} {Bbar : Rep ℤ Γ}
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    {A : Rep ℤ Γ} {D : Rep ℤ Γ'} {Dbar : Rep ℤ Γ}
    (chiD : Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar ≅ Rep.quotientToInvariants D π.ker)
    (phibar : Bbar ⊗ A ⟶ Dbar) (φ' : B ⊗ Rep.res π A ⟶ D)
    (hcompat :
      MonoidalCategory.tensorHom χ.hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff B (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar ≫ chiD.hom)
    (m : ℕ) (b : B) (w : Bbar) (hmatch : χ.hom.hom w = normToInvariants B π.ker b)
    (yc : (Fin (m + 2) → Γ) → A) :
    CFT.ProfiniteCup.infCochain D π.ker (m + 1)
        (CFT.Cup.pull (kerQuotEquiv π hπ).toMonoidHom chiD.hom (m + 1)
          (tateNegOneCupCochain Bbar A Dbar phibar (m + 1) w yc))
      = tateNegOneCupCochain B (Rep.res π A) D φ' (m + 1) b
          (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc) := by
  classical
  -- A set-theoretic section `s : Γ → Γ'` of the surjection `π`.
  obtain ⟨s, hs⟩ : ∃ s : Γ → Γ', ∀ t, π (s t) = t :=
    ⟨fun t => (hπ t).choose, fun t => (hπ t).choose_spec⟩
  -- The χ-match on underlying vectors: `(χ.hom w : B) = N_{ker π} b`.
  have hmatch' : (χ.hom.hom w : B) = normEndo B π.ker b := by
    rw [hmatch]; rfl
  -- The inner `ker π`-sum collapse: `∑_{u∈ker} B.ρ (s t · u) b = B.ρ (s t)(N_{ker} b)`.
  have hnorm : ∀ t : Γ,
      ∑ u : π.ker, B.ρ (s t * (u : Γ')) b = B.ρ (s t) (normEndo B π.ker b) := by
    intro t
    rw [normEndo_apply, map_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Module.End.mul_apply, ← map_mul]
  -- `π` through a prepended argument.
  have hcons : ∀ (x : Γ') (v : Fin (m + 1) → Γ'),
      (fun j => π ((Fin.cons x v : Fin (m + 2) → Γ') j))
        = Fin.cons (π x) (fun i => π (v i)) := by
    intro x v; funext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  -- The fibre `{τ' // π τ' = t}` reindexed by `ker π` via `u ↦ s t · u`.
  let et : (t : Γ) → π.ker ≃ {τ' : Γ' // π τ' = t} := fun t =>
    { toFun := fun u => ⟨s t * (u : Γ'), by
        rw [map_mul, hs t, MonoidHom.mem_ker.1 u.2, mul_one]⟩
      invFun := fun τ' => ⟨(s t)⁻¹ * τ'.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hs t, τ'.2, inv_mul_cancel]⟩
      left_inv := fun u => by ext; simp
      right_inv := fun τ' => by ext; simp }
  funext σ
  -- Common middle form both sides reduce to.
  have hLHS : CFT.ProfiniteCup.infCochain D π.ker (m + 1)
        (CFT.Cup.pull (kerQuotEquiv π hπ).toMonoidHom chiD.hom (m + 1)
          (tateNegOneCupCochain Bbar A Dbar phibar (m + 1) w yc)) σ
      = ∑ t : Γ, φ'.hom (B.ρ (s t) (normEndo B π.ker b) ⊗ₜ[ℤ]
          A.ρ t (yc (Fin.cons t⁻¹ (fun i => π (σ i))))) := by
    simp only [CFT.ProfiniteCup.infCochain, CFT.Cup.pull,
      Representation.IntertwiningMap.toLinearMap_apply]
    have hg : (fun i => (kerQuotEquiv π hπ).toMonoidHom (QuotientGroup.mk' π.ker (σ i)))
        = fun i => π (σ i) := by
      funext i; rw [QuotientGroup.mk'_apply]; exact kerQuotEquiv_mk π hπ (σ i)
    rw [hg, tateNegOneCupCochain_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [genuineFixedPairing_bridge π hπ χ chiD phibar φ' hcompat (Bbar.ρ t w)
      (A.ρ t (yc (Fin.cons t⁻¹ (fun i => π (σ i)))))]
    -- `(χ.hom (Bbar.ρ t w) : B) = B.ρ (s t)(N_{ker} b)` via χ-equivariance and `hmatch'`.
    have hMK : (kerQuotEquiv π hπ).toMonoidHom (QuotientGroup.mk' π.ker (s t)) = t := by
      rw [QuotientGroup.mk'_apply]
      have hkm := kerQuotEquiv_mk π hπ (s t)
      rw [hs t] at hkm
      exact hkm
    have hequiv : ((χ.hom.hom (Bbar.ρ t w) : ↑(Rep.quotientToInvariants B π.ker)) : B)
        = B.ρ (s t) (normEndo B π.ker b) := by
      have he : Bbar.ρ t w
          = (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar).ρ
              (QuotientGroup.mk' π.ker (s t)) w := by
        rw [Rep.coe_res_obj_ρ', hMK]
      rw [he, Rep.hom_comm_apply]
      change (B.ρ (s t) (χ.hom.hom w : B) : B) = B.ρ (s t) (normEndo B π.ker b)
      rw [hmatch']
    rw [hequiv]
  have hRHS : tateNegOneCupCochain B (Rep.res π A) D φ' (m + 1) b
          (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc) σ
      = ∑ t : Γ, φ'.hom (B.ρ (s t) (normEndo B π.ker b) ⊗ₜ[ℤ]
          A.ρ t (yc (Fin.cons t⁻¹ (fun i => π (σ i))))) := by
    rw [tateNegOneCupCochain_apply]
    -- Fold each `Γ'`-term to `φ'.hom (B.ρ τ' b ⊗ₜ A.ρ (π τ') (yc (Fin.cons (π τ')⁻¹ πσ)))`.
    have hstep : ∀ τ' : Γ', φ'.hom (B.ρ τ' b ⊗ₜ[ℤ] (Rep.res π A).ρ τ'
          ((CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc) (Fin.cons τ'⁻¹ σ)))
        = φ'.hom (B.ρ τ' b ⊗ₜ[ℤ]
          A.ρ (π τ') (yc (Fin.cons (π τ')⁻¹ (fun i => π (σ i))))) := by
      intro τ'
      simp only [CFT.Cup.pull, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
        LinearMap.id_coe, id_eq, MonoidHom.comp_apply, hcons, map_inv]
    rw [Finset.sum_congr rfl (fun τ' _ => hstep τ')]
    -- Fibrewise reindex `∑_{τ'} = ∑_t ∑_{u∈ker}`.
    rw [← Fintype.sum_fiberwise π (fun τ' => φ'.hom (B.ρ τ' b ⊗ₜ[ℤ]
      A.ρ (π τ') (yc (Fin.cons (π τ')⁻¹ (fun i => π (σ i))))))]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Equiv.sum_comp (et t) (fun i : {τ' : Γ' // π τ' = t} => φ'.hom (B.ρ i.1 b ⊗ₜ[ℤ]
      A.ρ (π i.1) (yc (Fin.cons (π i.1)⁻¹ (fun i => π (σ i))))))]
    -- On each fibre element `s t · u` the `A`-slot is constant (`π (s t · u) = t`).
    have hfib : ∀ u : π.ker, φ'.hom (B.ρ ((et t) u).1 b ⊗ₜ[ℤ]
          A.ρ (π ((et t) u).1) (yc (Fin.cons (π ((et t) u).1)⁻¹ (fun i => π (σ i)))))
        = φ'.hom (B.ρ (s t * (u : Γ')) b ⊗ₜ[ℤ]
          A.ρ t (yc (Fin.cons t⁻¹ (fun i => π (σ i))))) := by
      intro u
      have hpt : π (s t * (u : Γ')) = t := by
        rw [map_mul, hs t, MonoidHom.mem_ker.1 u.2, mul_one]
      simp only [et, Equiv.coe_fn_mk]; rw [hpt]
    rw [Finset.sum_congr rfl (fun u _ => hfib u)]
    rw [← map_sum, ← TensorProduct.sum_tmul, hnorm t]
  rw [hLHS, hRHS]

omit [DecidableEq Γ'] [DecidableEq Γ] in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex eq:finrec-infl-cup — decoupled genuine deflation–cup, first slot `p = -1`
/-- **First-slot stratum `p = -1`** of the decoupled genuine deflation–cup
identity, for every second-slot degree `q ≥ 3` (so `p + q ≥ 2`).  The genuine
analogue of the non-genuine `deflCupAt_negOne` (`DeflationCupProjectionNegOne`):
the first-slot genuine class `x ∈ Ĥ⁻¹(Γ', B)` is represented by a Tate
negative-degree cochain (`exists_tateNegOneClass`), the genuine deflation
`genuineDeflation π hπ B Bbar χ (-1)` acts on that representative through the
honest quotient deflation transported by `(isoOCP χ).inv`, and the native
`(-1, q)` Tate-cup formula is `tateCup_explicit_pNegOne_q_ge_two`; the target
datum `(D, Dbar, chiD)` stays FIXED. -/
-- Long proof (≈79 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Representatives, deflation, two explicit cups (`hcupL`/`hcupR`)
--   and the cast fusion; the cochain crux is extracted (`deflCupGenuine'_negOne_cochain_eq`).
-- * Extract / fix a construction?  Done (the crux, 95 lines, now a separate theorem).
-- * Suboptimal or circular?  No.
theorem deflCupGenuine'_at_negOne (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] (q : ℤ) (hq : 3 ≤ q) :
    DeflCupGenuineAt' π hπ (-1) q (by omega) (by omega) (by omega) := by
  classical
  -- Write `q = m + 2`, `m ≥ 1` (from `q ≥ 3`); then `p + q = -1 + q = m + 1`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = ((m + 2 : ℕ) : ℤ) :=
    ⟨(q - 2).toNat, by
      have h2 : (0 : ℤ) ≤ q - 2 := by omega
      have hc := Int.toNat_of_nonneg h2
      push_cast [hc]; omega⟩
  intro B Bbar χ A _ _ D Dbar chiD phibar φ' hcompat x y
  have : NeZero (m + 1) := ⟨by omega⟩
  -- Degree bridge `((m+1 : ℕ) : ℤ) = (-1) + ((m+2 : ℕ) : ℤ)`.
  have hbridge : ((m + 1 : ℕ) : ℤ) = (-1) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  -- Represent the first slot by a Tate degree-`(-1)` norm-kernel cochain and the
  -- second slot by an inhomogeneous `(m+2)`-cocycle.
  obtain ⟨b, hb, rfl⟩ := CFT.ProfiniteCup.exists_tateNegOneClass B x
  obtain ⟨yc, hyc, rfl⟩ := CFT.ProfiniteCup.exists_tateCocycleClass A (m + 2) y
  -- Norm-kernel side condition for the honestly-deflated (coefficient-norm) first slot.
  have ha' := normToInvariants_normCoinvariants_eq_zero B π.ker b
    (CFT.ProfiniteCup.mem_normKer_of_normCoinvariants_eq_zero B b hb)
  -- Unfold the genuine deflation to the honest degree-`(-1)` quotient deflation over
  -- `π.ker`, computed on the explicit norm-kernel class (`deflationTateNegOne`), then
  -- relabel back to `Bbar` through the compatible-pair `.inv` (the χ-matched class).
  simp only [genuineDeflation, ModuleCat.comp_apply]
  rw [deflation_apply_negOne,
    CFT.ProfiniteCup.deflationTateNegOne_tateNegOneClass B π.ker b hb ha']
  obtain ⟨w, hw, hmatch, hinner⟩ :=
    exists_normKerMatched_compatiblePair_negOne π hπ χ (normToInvariants B π.ker b) ha'
  rw [hinner]
  -- Push the honest second-slot inflation through the `A`-cocycle class.
  rw [tateSurjInflation_tateCocycleClass_gen π A (m + 2) (by omega) yc hyc]
  -- Make both cups explicit at the native negative-first-slot `(-1, m+2)` orientation.
  have hcupL : (CFT.Cup.tateCup Bbar A Dbar phibar (-1) ((m + 2 : ℕ) : ℤ)).hom
        (CFT.Cup.tateNegOneClass Bbar w hw ⊗ₜ[ℤ] CFT.Cup.tateCocycleClass A (m + 2) yc hyc)
      = (eqToHom (congrArg (tateCohomology Dbar) hbridge)).hom
          (CFT.Cup.tateCocycleClass Dbar (m + 1)
            (tateNegOneCupCochain Bbar A Dbar phibar (m + 1) w yc)
            (tateNegOneCupCochain_isCocycle Bbar A Dbar phibar w hw m yc hyc)) := by
    rw [CFT.Cup.tateCup_explicit_pNegOne_q_ge_two Bbar A Dbar phibar w hw m yc hyc]
    rfl
  have hcupR : (CFT.Cup.tateCup B (Rep.res π A) D φ' (-1) ((m + 2 : ℕ) : ℤ)).hom
        (CFT.Cup.tateNegOneClass B b hb ⊗ₜ[ℤ]
          CFT.Cup.tateCocycleClass (Rep.res π A) (m + 2)
            (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc)
            (CFT.Cup.d_pull_eq_zero π (𝟙 (Rep.res π A)) (m + 2) yc hyc))
      = (eqToHom (congrArg (tateCohomology D) hbridge)).hom
          (CFT.Cup.tateCocycleClass D (m + 1)
            (tateNegOneCupCochain B (Rep.res π A) D φ' (m + 1) b
              (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc))
            (tateNegOneCupCochain_isCocycle B (Rep.res π A) D φ' b hb m
              (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc)
              (CFT.Cup.d_pull_eq_zero π (𝟙 (Rep.res π A)) (m + 2) yc hyc))) := by
    rw [CFT.Cup.tateCup_explicit_pNegOne_q_ge_two B (Rep.res π A) D φ' b hb m
      (CFT.Cup.pull π (𝟙 (Rep.res π A)) (m + 2) yc)
      (CFT.Cup.d_pull_eq_zero π (𝟙 (Rep.res π A)) (m + 2) yc hyc)]
    rfl
  rw [hcupL, hcupR]
  -- Fuse the two degree-cast `eqToHom`s (predicate cast ∘ cup bridge) on both sides
  -- into a single cast `Ĥ(m+1) ≅ Ĥ((-1+(m+2)).toNat)`.
  rw [eqToHom_hom_eqToHom_hom, eqToHom_hom_eqToHom_hom]
  have hcast : ((m + 1 : ℕ) : ℤ) = (((-1 : ℤ) + ((m + 2 : ℕ) : ℤ)).toNat : ℤ) :=
    hbridge.trans (Int.toNat_of_nonneg (by omega)).symm
  have : NeZero (((-1 : ℤ) + ((m + 2 : ℕ) : ℤ)).toNat) := ⟨by omega⟩
  -- Commute the `chiD` transport and the output inflation past the fused cast so both
  -- act at the honest degree `m + 1`, then apply the general-degree cochain forms.
  rw [tateCohomologyIsoOfCompatiblePair_hom_eqToHom (kerQuotEquiv π hπ) chiD hcast,
    tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass_gen (kerQuotEquiv π hπ) chiD
      (m + 1) (tateNegOneCupCochain Bbar A Dbar phibar (m + 1) w yc)
      (tateNegOneCupCochain_isCocycle Bbar A Dbar phibar w hw m yc hyc),
    tateInflation_hom_eqToHom π D hcast,
    deflGenuine_output_inflation_tateCocycleClass_gen π hπ D (m + 1) (by omega) _ _]
  -- Both sides are now `eqToHom(Ĥ(m+1) ≅ Ĥ T).hom (tateCocycleClass D (m+1) …)`; peel
  -- the shared cast and reduce to the pointwise cochain identity.
  congr 1
  -- The remaining pointwise cochain identity reconciling the downstairs transported
  -- pairing `chiD ∘ phibar` (inflated) with the upstairs pairing `φ'` — the
  -- genuinely-smaller mathematical crux, deferred to the child task.
  have hcochain_eq := deflCupGenuine'_negOne_cochain_eq π hπ χ chiD phibar φ' hcompat m b w
    hmatch yc
  exact CFT.FiniteReciprocity.tateCocycleClass_congr D (m + 1) _ _ hcochain_eq

end NegOneCrux

omit [DecidableEq Γ'] in
set_option backward.isDefEq.respectTransparency false in
/-- **Cochain crux of the `p = Int.negSucc m` stratum** (extracted from
`deflCupGenuine'_at_negSucc`).  Given the genuine-deflation witnesses of
`genuineDeflation_tateNegClass` (the fibre-sum `hX₀` and the χ-relabel `hval`), the inflated
`chiD`-transport of the downstairs negative cup cochain on `xbar` equals the upstairs one on
`x₀`. -/
-- Long proof (≈118 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  ≈20 lines are the `Module ℤ` pins (`hV2` vs `toIntModule`,
--   BUMP.md §A.1) and ≈30 are comments; the rest is the per-vector pairing `hpair`, the
--   quotient relabel `hσ`, and the fibrewise regrouping of the upstairs sum.
-- * Extract / fix a construction?  This proof *is* the extraction from
--   `deflCupGenuine'_at_negSucc` (186 lines at port-source); the tactic content left is ≈70
--   lines.  `hpair` (≈25 lines) is the twin of `genuineFixedPairing_bridge` stated on
--   `χ.inv v`; deriving it from the bridge is the next shortening step (not attempted here).
-- * Suboptimal or circular?  No.
theorem deflCupGenuine'_negSucc_cochain_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    {B : Rep ℤ Γ'} {Bbar : Rep ℤ Γ}
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    {A : Rep ℤ Γ} {D : Rep ℤ Γ'} {Dbar : Rep ℤ Γ}
    (chiD : Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar ≅ Rep.quotientToInvariants D π.ker)
    (phibar : Bbar ⊗ A ⟶ Dbar) (φ' : B ⊗ Rep.res π A ⟶ D)
    (hcompat :
      MonoidalCategory.tensorHom χ.hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ProfiniteCohomology.tensorCoeff B (Rep.res π A) π.ker
        ≫ ProfiniteCohomology.fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar ≫ chiD.hom)
    (m q' : ℕ) (x₀ : Rep.EquivariantValueFun B (Fin (m + 1) → Γ'))
    (xbar₀ : Rep.EquivariantValueFun (Rep.quotientToInvariants B π.ker) (Fin (m + 1)
        → Γ' ⧸ π.ker))
    (xbar : Rep.EquivariantValueFun Bbar (Fin (m + 1) → Γ))
    (hX₀ : ∀ sbar : Fin (m + 1) → Γ' ⧸ π.ker,
          ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → (Rep.quotientToInvariants B π.ker)) sbar : B)
            = ∑ τ : {τ : Fin (m + 1) → Γ' //
                  (fun i => QuotientGroup.mk' π.ker (τ i)) = sbar},
                ((x₀ : (Fin (m + 1) → Γ') → B) τ.1 : B))
    (hval : ∀ tbar : Fin (m + 1) → Γ,
          ((xbar : (Fin (m + 1) → Γ) → Bbar) tbar : Bbar)
            = χ.inv.hom ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → (Rep.quotientToInvariants B π.ker))
                (fun i => (kerQuotEquiv π hπ).symm (tbar i))))
    (yc : (Fin ((m + 1) + q') → Γ) → A) :
    CFT.ProfiniteCup.infCochain D π.ker q'
        (CFT.Cup.pull (kerQuotEquiv π hπ).toMonoidHom chiD.hom q'
          (CFT.Cup.Phi Dbar q' (tateNegCupCochain Bbar A Dbar phibar (m + 1) q'
            (xbar : (Fin (m + 1) → Γ) → Bbar) (CFT.Cup.Psi A ((m + 1) + q') yc))))
      = CFT.Cup.Phi D q' (tateNegCupCochain B (Rep.res π A) D φ' (m + 1) q'
          (x₀ : (Fin (m + 1) → Γ') → B)
          (CFT.Cup.Psi (Rep.res π A) ((m + 1) + q')
            (CFT.Cup.pull π (𝟙 (Rep.res π A)) ((m + 1) + q') yc))) := by
  classical
  -- Pin every carrier's `Module ℤ` to its `Rep` structure field `hV2`, killing the
  -- `AddCommGroup.toIntModule` diamond so freshly-written `⊗ₜ[ℤ]` match the cochain
  -- tensors (see ELABORATION.md; `k = ℤ`).
  let : Module ℤ ↑B := B.hV2
  let : Module ℤ ↑Bbar := Bbar.hV2
  let : Module ℤ ↑A := A.hV2
  let : Module ℤ ↑D := D.hV2
  let : Module ℤ ↑(Rep.res π A) := (Rep.res π A).hV2
  let : Module ℤ ↑(Rep.quotientToInvariants B π.ker) := (Rep.quotientToInvariants B π.ker).hV2
  let : Module ℤ ↑(Rep.quotientToInvariants (Rep.res π A) π.ker) :=
      (Rep.quotientToInvariants (Rep.res π A) π.ker).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom A) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom A).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar).hV2
  let : Module ℤ ↥(Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)) :=
    (Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)).module
  -- **(1) Per-vector fixed-layer pairing identity** (threads `hcompat`), the genuine
  -- analogue of the pairing crux inside `deflCupGenuine'_base`: on the fixed layer,
  -- `qlift ∘ chiD ∘ phibar` applied to `χ.inv v ⊗ a` equals `φ'` on `↑v ⊗ a`.
  have hpair : ∀ (v : ↑(Rep.quotientToInvariants B π.ker)) (a : ↑A),
      (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
          ((Rep.Hom.hom chiD.hom).toLinearMap
            (phibar.hom ((Rep.Hom.hom χ.inv) v ⊗ₜ[ℤ] a)))
        = φ'.hom ((↑v : ↑B) ⊗ₜ[ℤ] a) := by
    intro v a
    have hvmatch : (Rep.Hom.hom χ.hom) ((Rep.Hom.hom χ.inv) v) = v :=
      Iso.inv_hom_id_apply χ v
    have hres : ∀ z : ↑(Bbar ⊗ A : Rep ℤ Γ),
        (Rep.Hom.hom ((Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar)) z
          = phibar.hom z := fun _ => rfl
    -- Fold `chiD ∘ phibar` into the compatible composite and rewrite by `hcompat`.
    change (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
        ((Rep.Hom.hom chiD.hom) (phibar.hom ((Rep.Hom.hom χ.inv) v ⊗ₜ[ℤ] a)))
      = φ'.hom ((↑v : ↑B) ⊗ₜ[ℤ] a)
    rw [← hres, ← Rep.comp_apply, ← hcompat]
    erw [Rep.comp_apply]; rw [Rep.comp_apply]; erw [Representation.IntertwiningMap.tensor_apply]
    rw [hvmatch]
    have hqf : ∀ Z : ↑(Rep.quotientToInvariants (B ⊗ Rep.res π A) π.ker),
        (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
            ((ConcreteCategory.hom (fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker)) Z)
          = (Rep.Hom.hom φ') (Z : ↑(B ⊗ Rep.res π A)) := fun _ => rfl
    rw [hqf, tensorCoeff_hom_apply_tmul]
    rfl
  -- **(2) Reduce the outer inflation/pull/Φ layer** pointwise on `g : Fin q' → Γ'`.
  funext g
  simp only [CFT.ProfiniteCup.infCochain, CFT.Cup.pull, CFT.Cup.Phi, LinearMap.coe_mk,
    AddHom.coe_mk, MulEquiv.coe_toMonoidHom]
  -- Relabel the quotient argument `partialProd (e ∘ mk' ∘ g) = π ∘ partialProd g`.
  have hσ : (Fin.partialProd fun i => (kerQuotEquiv π hπ) ((QuotientGroup.mk' π.ker) (g i)))
      = fun j => π (Fin.partialProd g j) := by
    have h1 : (fun i => (kerQuotEquiv π hπ) ((QuotientGroup.mk' π.ker) (g i)))
        = fun i => π (g i) := by
      funext i; rw [QuotientGroup.mk'_apply]; exact kerQuotEquiv_mk π hπ (g i)
    have hpp : ∀ j, Fin.partialProd (fun i => π (g i)) j = π (Fin.partialProd g j) := by
      intro j
      induction j using Fin.induction with
      | zero => simp only [Fin.partialProd_zero, map_one]
      | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]
    rw [h1]; exact funext hpp
  rw [hσ]
  set σ' := Fin.partialProd g with hσ'def
  clear_value σ'
  -- Push `Ψ`-of-honest-inflation through `pull π 𝟙` on the second slot (RHS).
  rw [Psi_pull π A ((m + 1) + q') yc]
  -- Expand both native negative cups.
  rw [tateNegCupCochain_apply, tateNegCupCochain_apply]
  -- Push `qlift` and `chiD` through the downstairs `∑_{τ : Fin (m+1) → Γ}`.
  rw [map_sum, map_sum]
  -- Reindex the downstairs sum over `Γ` by the first-isomorphism equivalence `e`, and
  -- group the upstairs sum over `Γ'` fibrewise over `mk' π.ker`; both become `∑ sbar`.
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin (m + 1) => (kerQuotEquiv π hπ).toEquiv),
    ← Fintype.sum_fiberwise
      (fun τ' : Fin (m + 1) → Γ' => fun i => QuotientGroup.mk' π.ker (τ' i))]
  refine Finset.sum_congr rfl (fun sbar _ => ?_)
  -- The common second-slot argument, constant along the fibre over `sbar`.
  set ARG : Fin ((m + 1) + (q' + 1)) → Γ :=
    Fin.append (fun i => (kerQuotEquiv π hπ) (sbar i.rev)) (fun j => π (σ' j)) with hARG
  have harg : ∀ τ' : {τ' : Fin (m + 1) → Γ' //
        (fun i => QuotientGroup.mk' π.ker (τ' i)) = sbar},
      (fun i => π ((@Fin.append (m + 1) (q' + 1) Γ' (fun k => (τ'.1) k.rev) σ') i))
        = ARG := by
    intro τ'; funext i
    rw [hARG]
    induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      rw [← kerQuotEquiv_mk π hπ (τ'.1 l.rev), ← QuotientGroup.mk'_apply]
      exact congrArg _ (congrFun τ'.2 l.rev)
    | right r => simp only [Fin.append_right]
  -- RHS fibre: the `Ψ`-argument is the constant `Psi A … yc ARG`, so factor it out
  -- and collect the fibre sum of `x₀` into `↑(xbar₀ sbar)` via `hX₀`.
  have hconst : ∀ τ' : {τ' : Fin (m + 1) → Γ' //
        (fun i => QuotientGroup.mk' π.ker (τ' i)) = sbar},
      (Cup.pull π (𝟙 (Rep.res π A)) ((m + 1) + q' + 1) (Psi A ((m + 1) + q') yc))
          (@Fin.append (m + 1) (q' + 1) Γ' (fun k => (τ'.1) k.rev) σ')
        = (Psi A ((m + 1) + q') yc) ARG := by
    intro τ'
    simp only [Cup.pull, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
      LinearMap.id_coe, id_eq]
    exact congrArg _ (harg τ')
  -- Normalise the downstairs reindex `(piCongrRight e) sbar = e ∘ sbar`.
  have hpc : (Equiv.piCongrRight fun _ : Fin (m + 1) => (kerQuotEquiv π hπ).toEquiv) sbar
      = fun i => (kerQuotEquiv π hπ) (sbar i) := rfl
  rw [hpc]
  simp only [hconst]
  rw [← map_sum, ← TensorProduct.sum_tmul, ← hX₀ sbar]
  -- LHS value: `χ.inv` relabel of `xbar` via `hval` (with `e.symm ∘ e = id`).
  have htbar : (fun i => (kerQuotEquiv π hπ).symm ((kerQuotEquiv π hπ) (sbar i))) = sbar := by
    funext i; exact (kerQuotEquiv π hπ).symm_apply_apply (sbar i)
  rw [hval (fun i => (kerQuotEquiv π hπ) (sbar i)), htbar]
  -- Both sides now match `hpair` at `v = xbar₀ sbar`, `a = Psi A … yc ARG`.
  exact hpair ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → ↑(Rep.quotientToInvariants B π.ker)) sbar)
    ((Psi A ((m + 1) + q') yc) ARG)

omit [DecidableEq Γ'] [DecidableEq Γ] in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex eq:finrec-infl-cup — decoupled genuine deflation–cup, first slot `p ≤ -2`
/-- **First-slot stratum `p ≤ -2`** of the decoupled genuine deflation–cup
identity, written `p = Int.negSucc m` with `m ≥ 1` and `q ≥ m + 3` (so
`p + q ≥ 2`).  The genuine analogue of the non-genuine `deflCupAt_negSucc`
(`DeflationCupProjectionNegSucc`): the first-slot genuine class
`x ∈ Ĥ^{Int.negSucc m}(Γ', B)` is represented by a Tate negative-degree cochain
(`exists_tateNegClass`), the genuine deflation `genuineDeflation π hπ B Bbar χ`
acts on it fibrewise through the honest quotient deflation transported by
`(isoOCP χ).inv`, and the native `(Int.negSucc m, q)` Tate-cup formula is
`tateCup_explicit_pNeg`; the target datum `(D, Dbar, chiD)` stays FIXED. -/
-- Long proof (≈62 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Representatives, deflation, the explicit native cups and the
--   cast fusion; the cochain crux is extracted (`deflCupGenuine'_negSucc_cochain_eq`).
-- * Extract / fix a construction?  Done.
-- * Suboptimal or circular?  No.
theorem deflCupGenuine'_at_negSucc (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] (m : ℕ) (hm : 1 ≤ m) (q : ℤ) (hq : (m : ℤ) + 3 ≤ q) :
    DeflCupGenuineAt' π hπ (Int.negSucc m) q
      (by rw [Int.negSucc_eq]; omega) (by omega) (by rw [Int.negSucc_eq]; omega) := by
  classical
  have : NeZero m := ⟨by omega⟩
  intro B Bbar χ A _ _ D Dbar chiD phibar φ' hcompat x y
  -- Write the second-slot degree as `q = (m+1) + q'` with `q' ≥ 2` the target degree.
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = (((m + 1) + q' : ℕ) : ℤ) :=
    ⟨(q - (m + 1)).toNat, by
      have h : (0 : ℤ) ≤ q - (m + 1) := by omega
      push_cast [Int.toNat_of_nonneg h]; ring⟩
  have : NeZero q' := ⟨by
    have : (2 : ℤ) ≤ (q' : ℤ) := by push_cast at hq ⊢; omega
    exact_mod_cast (by omega : q' ≠ 0)⟩
  -- Extract explicit representatives of the two input classes.
  obtain ⟨x₀, hx₀, rfl⟩ := CFT.ProfiniteCup.exists_tateNegClass B m x
  obtain ⟨yc, hyc, rfl⟩ := CFT.ProfiniteCup.exists_tateCocycleClass A ((m + 1) + q') y
  -- Genuine deflation on the first-slot negative Tate class (fibre-sum + relabel).
  obtain ⟨xbar₀, xbar, hxbar, hdefl, hX₀, hval⟩ :=
    genuineDeflation_tateNegClass π hπ B Bbar χ m (by rw [Int.negSucc_eq]; omega) x₀ hx₀
  rw [hdefl]
  -- RHS: push the honest inflation on the second (`A`) slot, then the explicit
  -- native `(Int.negSucc m, (m+1)+q')` cup on the upstairs `φ'` pairing.
  rw [tateSurjInflation_tateCocycleClass_gen π A ((m + 1) + q') (by omega) yc hyc]
  rw [CFT.Cup.tateCup_explicit_pNeg B (Rep.res π A) D φ' m x₀ hx₀ q'
      (CFT.Cup.pull π (𝟙 (Rep.res π A)) ((m + 1) + q') yc)
      (CFT.Cup.d_pull_eq_zero π (𝟙 (Rep.res π A)) ((m + 1) + q') yc hyc)]
  -- LHS: the explicit native cup on the downstairs `phibar` pairing.
  rw [CFT.Cup.tateCup_explicit_pNeg Bbar A Dbar phibar m xbar hxbar q' yc hyc]
  -- Both cup slots are now explicit at the native `(Int.negSucc m, (m+1)+q')`
  -- orientation.  Each side carries two nested degree-cast `eqToHom`s (the predicate
  -- cast `Ĥ(p+q) ≅ Ĥ((p+q).toNat)` composed with the cup bridge `Ĥ(q') ≅ Ĥ(p+q)`).
  -- Fuse them into a single cast `Ĥ(q') ≅ Ĥ((Int.negSucc m + q).toNat)` on each side.
  rw [eqToHom_hom_eqToHom_hom, eqToHom_hom_eqToHom_hom]
  -- The fused cast is `q' = (Int.negSucc m + ((m+1)+q')).toNat` (both equal `q'`).
  have hbridge2 : ((q' : ℕ) : ℤ)
      = Int.negSucc m + (((m + 1) + q' : ℕ) : ℤ) := by
    rw [Int.negSucc_eq]; push_cast; ring
  have hcast : ((q' : ℕ) : ℤ)
      = ((Int.negSucc m + (((m + 1) + q' : ℕ) : ℤ)).toNat : ℤ) :=
    hbridge2.trans (Int.toNat_of_nonneg (by rw [Int.negSucc_eq]; push_cast; omega)).symm
  have : NeZero (Int.negSucc m + (((m + 1) + q' : ℕ) : ℤ)).toNat :=
    ⟨by rw [Int.negSucc_eq]; push_cast at hq ⊢; omega⟩
  -- Commute the `chiD` compatible-pair transport and the output inflation past the
  -- fused cast so both act at the honest target degree `q'`, then apply the
  -- general-degree transport / output-inflation cochain forms.
  rw [tateCohomologyIsoOfCompatiblePair_hom_eqToHom (kerQuotEquiv π hπ) chiD hcast,
    tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass_gen (kerQuotEquiv π hπ) chiD
      q' (CFT.Cup.Phi Dbar q' (tateNegCupCochain Bbar A Dbar phibar (m + 1) q'
        (xbar : (Fin (m + 1) → Γ) → Bbar) (CFT.Cup.Psi A ((m + 1) + q') yc))) _,
    tateInflation_hom_eqToHom π D hcast,
    deflGenuine_output_inflation_tateCocycleClass_gen π hπ D q'
      (by push_cast at hq ⊢; omega) _ _]
  -- Both sides are now `eqToHom(Ĥ(q') ≅ Ĥ T).hom (tateCocycleClass D q' …)`; peel the
  -- shared cast and reduce to the pointwise cochain identity.
  congr 1
  -- The remaining pointwise cochain identity reconciling the downstairs transported
  -- pairing `chiD ∘ phibar` (inflated) with the upstairs pairing `φ'` — the
  -- genuinely-smaller mathematical crux (genuine analogue of
  -- `deflCupProj_negSucc_cochain`), threading the genuine-deflation fibre-sum value
  -- characterizations `hX₀`/`hval` and the pairing compatibility `hcompat`.
  have hcochain_eq := deflCupGenuine'_negSucc_cochain_eq π hπ χ chiD phibar φ' hcompat m q' x₀
    xbar₀ xbar hX₀ hval yc
  exact CFT.FiniteReciprocity.tateCocycleClass_congr D q' _ _ hcochain_eq

omit [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex eq:finrec-infl-cup — full-range decoupled genuine deflation–cup identity
-- (direct cochain route; see module header)
/-- **Full-range decoupled genuine deflation–cup identity.**  For every bidegree
`(p, q)` in the consumer range (`p ≤ 0`, `2 ≤ q`, `2 ≤ p + q`), the decoupled
genuine deflation–cup projection identity `DeflCupGenuineAt' π hπ p q` holds,
uniformly over the independent genuine first slot `(B, Bbar, χ)`, the inflated
second slot `A`, the genuine target `(D, Dbar, chiD)`, and the pairings
`phibar`, `φ'` linked by the fixed-layer compatibility `hcompat`.

This is proved by the **direct (cochain-level)** route (the architecture chosen in
task `…-2-3-3-3`; see the module header): at each fixed `(p, q)` the genuine
deflation, both cups, the honest second-slot inflation, the compatible-pair
transport, and the output inflation are computed on explicit representative
cochains, with the target datum `(D, Dbar, chiD)` kept fixed — never
dimension-shifted (which would force a nonexistent shifted genuine companion; the
step-based double induction is unsound and was retired).  The proof is a
machine-checked three-branch case split on the deflated first slot `p ≤ 0`
dispatching to the strata `deflCupGenuine'_at_p0` / `deflCupGenuine'_at_negOne` /
`deflCupGenuine'_at_negSucc` (mirroring the non-genuine `deflCupAt_leg`); the
`(0, 2)` corner of the first stratum is `deflCupGenuine'_base`. -/
theorem deflCupGenuine'_at (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    (p q : ℤ) (hp : p ≤ 0) (hq : 2 ≤ q) (hpq : 2 ≤ p + q) :
    DeflCupGenuineAt' π hπ p q hp hq hpq := by
  classical
  -- Three-branch case split on the deflated FIRST slot `p ≤ 0`, mirroring the
  -- non-genuine `deflCupAt_leg`'s split on its deflated second slot.
  -- `DeflCupGenuineAt'` is a `Prop`, so the differing degree-hypothesis proof
  -- terms are irrelevant and each branch lemma transports verbatim via `exact`.
  rcases eq_or_lt_of_le hp with h0 | hneg
  · -- Branch `p = 0`: general second-slot degree `q ≥ 2`.
    subst h0
    exact deflCupGenuine'_at_p0 π hπ q hq
  · -- `p < 0`: split into `p = -1` and `p ≤ -2`.
    rcases eq_or_lt_of_le (show p ≤ -1 by omega) with h1 | h2
    · -- Branch `p = -1`: `q ≥ 3` (from `p + q ≥ 2`).
      subst h1
      exact deflCupGenuine'_at_negOne π hπ q (by omega)
    · -- Branch `p ≤ -2`: write `p = Int.negSucc m`, `m ≥ 1`, `q ≥ m + 3`.
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = Int.negSucc m := by
        refine ⟨(-p - 1).toNat, ?_⟩
        have h : ((-p - 1).toNat : ℤ) = -p - 1 := Int.toNat_of_nonneg (by omega)
        rw [Int.negSucc_eq, h]; ring
      refine deflCupGenuine'_at_negSucc π hπ m ?_ q ?_
      · rw [Int.negSucc_eq] at h2; omega
      · rw [Int.negSucc_eq] at hpq; omega

end CFT.ClassFormations
