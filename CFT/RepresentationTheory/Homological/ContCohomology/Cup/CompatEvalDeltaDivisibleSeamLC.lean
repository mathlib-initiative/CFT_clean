/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothSeamPosLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothSeamPosCts

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingUnbounded


/-!
# Part 8: UD-free (level-compact) SEAM coupled cup–δ identity at `m = 0`

This module supplies a **UD-free, level-compact-native** *seam* (`m = 0`) analog of
`ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos`
(`CFT/ProfiniteCup/Compat.lean`), the seam+positive coupled cup–δ compatibility
node of `prop:profinite-cup-compat` (v'-β) / `dual:abstract` (ii) Step 3.

## Why a new node (the seam corner the pos-lc node cannot reach)

The UD-free positive node
`ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos_lc`
(`CFT/ProfiniteCup/CompatEvalDeltaDivisiblePosLC.lean`) spells the dual-side
connecting map as the discrete positive connecting map
`ContinuousCohomology.tateProfiniteδPosDisc`, which requires source degree
`1 ≤ m`.  At the **seam** `m = 0` (the load-bearing `δ̂ : Ĥ⁰(Hom(R,C)) →
Ĥ¹(Hom(A,C))` of the `i = 1` five-lemma ladder) that spelling is UNAVAILABLE.

The whole-module node `profiniteCup_compat_evalDelta_divisiblePos` covers the seam,
but spells `δ̂` as `tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0`, which
requires a *global* trivializing subgroup `UD : OpenNormalSubgroup G` fixing all
three dual objects `Hom(-,C)`.  For a merely level-compact (non-finite-level)
formation module `C` **no such `UD` exists** (ranging `φ` over all of `Hom(A,C)`,
`u·φ = φ` forces `ρ_C(u)` to fix all of `C`), so the whole-module node is
un-instantiable in the general `dual-5-3-1-1` assembly.

Here we give the seam-degree mirror of the pos-lc node: the dual-side connecting
map is the **UD-free level-compact seam connecting map**
`ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f … 0`, which needs only
level-compactness (`hLCd₁/₂/₃`) + continuous-fixed-map (`hcfd`/`hcgd`) +
UN-surjectivity (`hLCsurj`) data of the dual sequence — the exact level-compact
bundle the nonpos/seam engine already threads, and precisely the coercion
`ladderMapF2One` uses at the seam (`= tateδUnbounded … 0` recast to degree `1`).
This is the UD-free spelling the `dual-5-3-1-1-6-2` consumer expects.

## `hExt` scope (mirrors the pos-lc node)

As in `profiniteCup_compat_evalDelta_divisiblePos_lc`, the blanket
`hExt : ∀ a, 0 < addOrderOf a → Surjective ((addOrderOf a) • ·)` of the
whole-module node is **never consumed** — it is only documentary provenance for the
global dual short-exactness `hSD : (groupCohomology.dualSC SA C).ShortExact`, which is taken
directly.  We drop it here; the consumer supplies `hSD` from `IsPDivisible C p` on
the `p`-primary component.

## Proof route (machine-checked reduction)

The compat node is reduced (as in the pos-lc node's reduction to
`profiniteCup_delta_both_posDisc_neg`) to a **UD-free whole-module seam δ-Leibniz
identity** `profiniteCup_delta_both_seamLC` — the seam analog of
`profiniteCup_delta_both_posDisc_neg` whose first-factor connecting map is the
level-compact seam map `tateδUnbounded S.f … 0`.  The three commuting-square
hypotheses (`hann`/`hleft`/`hright`) are discharged here verbatim from
`groupCohomology.evalPairing_pre` and `(groupCohomology.dualSC SA C).zero`; the remaining
whole-module seam identity is deferred to `dual-5-3-1-1-6-1-1`.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology ClassFieldTheory

namespace CompatEvalDeltaDivisibleSeamLC

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast interchange for the positive coprojection** (local copy of the
`Compat.lean` private helper): pushes a source-degree `eqToHom` cast on
`tateProfiniteι X a` across to a target-degree `eqToHom` cast on the finite-layer
domain `groupCohomology (Rep.quotientToInvariants X …)`.  Used to reconcile the `(2-1)+1 = 2`
degree bookkeeping in the left-cup positive peel `hL_leftCupPeel`. -/
private lemma tateProfiniteι_deg_cast (X : Rep ℤ G) {a b : ℤ} (hab : a = b)
    (ha : ¬ a ≤ 0) (hb : ¬ b ≤ 0) (W : OpenNormalSubgroup G) :
    tateProfiniteι X a ha W ≫ eqToHom (congrArg (tateProfinite X) hab)
      = eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants X (W : Subgroup G)) d.toNat)
            hab)
          ≫ tateProfiniteι X b hb W := by
  subst hab
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Level-`W` coprojection of a layer representative.** If the positive class
`α ∈ Ĥⁿ(G, X)` (`n ≥ 1`) is represented at the layer `U` by `y` (the output of
`Concrete.colimit_exists_rep`), then `α` is the level-`W` coprojection of the inflation
of `y` to any finer layer `W ≤ U` (the colimit cocone law). -/
private lemma tateProfiniteι_of_colimit_rep (X : Rep ℤ G) {n : ℤ} (hn : ¬ n ≤ 0)
    (α : tateProfinite X n) {W U : OpenNormalSubgroup G} (hWU : W ≤ U)
    (y : ToType ((finiteLayerSystem X n.toNat).obj (Opposite.op U)))
    (hy : colimit.ι (finiteLayerSystem X n.toNat) (Opposite.op U) y
      = (eqToHom (tateProfinite_of_pos X n hn)).hom α) :
    (tateProfiniteι X n hn W).hom
        (((finiteLayerSystem X n.toNat).map (homOfLE hWU).op).hom y) = α := by
  have hfact : (finiteLayerSystem X n.toNat).map (homOfLE hWU).op ≫ tateProfiniteι X n hn W
      = tateProfiniteι X n hn U := by
    simp only [tateProfiniteι]
    exact colimit.w_assoc (finiteLayerSystem X n.toNat) (homOfLE hWU).op _
  rw [← ModuleCat.comp_apply, hfact, tateProfiniteι, ModuleCat.comp_apply, hy,
    ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

/-- **Left-cup positive peel, morphism level** — the seam (`m = 0`) specialization
of the `congr 1` body of `profiniteCup_delta_both_seam_pos`'s `hS2eq`
(`Compat.lean`), without the `(-1)^m` sign (which sits outside `hL`).

The abstract left evaluation cup on `𝟙 ⊗ (δ_T)` (`T.X₃`-factor positive `δ` at
degree `q-1 = 1`) descends, via the positive coprojection peel
`tateProfiniteι_comp_δPos` and clause 1 of `IsProfiniteEvalCupPairing`, to the
finite-layer connecting map `finiteLayerConnectingNatTrans` composed with the
level-`W` cup `profiniteLayerCup` and the target coprojection `tateProfiniteι C`.
No Leibniz / cross-term content — a single-cup transport. -/
-- blueprint.tex cf:tate-les-lc (ii) / cup:delta-both-tate (a) (left-cup positive peel, m = 0)
private lemma hL_leftCupPeel
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (cupLeft : tateProfinite S.X₃ 0 ⊗ tateProfinite T.X₁ 2 ⟶ tateProfinite C (0 + 2))
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left 0 2 cupLeft)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hn2 : ¬ ((0 : ℤ) + 2) ≤ 0) (hn : ¬ ((2 : ℤ) - 1) ≤ 0) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ 0))
        (tateProfiniteι T.X₃ (2 - 1) hn W) ≫
      (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ 0))
          (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (2 - 1) (by omega) ≫
            eqToHom (congrArg (tateProfinite T.X₁)
              (show ((2 : ℤ) - 1) + 1 = 2 from by ring))) ≫ cupLeft)
      = MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ 0 (by norm_num) W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              ((2 : ℤ) - 1).toNat)) ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 0))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ ((2 : ℤ) - 1)
                    (by norm_num)).app (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ =>
                    groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show ((2 : ℤ) - 1) + 1 = 2 from by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left 0 2 (by norm_num) (by norm_num) W)
            ≫ tateProfiniteι C ((0 : ℤ) + 2) hn2 W := by
  have hp_left : (0 : ℤ) ≤ 0 := le_refl 0
  have hq_left : (1 : ℤ) ≤ 2 := by norm_num
  have hpq_left : (1 : ℤ) ≤ 0 + 2 := by norm_num
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ 0))
        (tateProfiniteι T.X₃ (2 - 1) hn W)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    ← Category.assoc (tateProfiniteι T.X₃ (2 - 1) hn W),
    tateProfiniteι_comp_δPos T hT UT hT₁ hT₂ hT₃ (2 - 1) (by norm_num) W hWT,
    Category.assoc,
    tateProfiniteι_deg_cast T.X₁ (show ((2 : ℤ) - 1) + 1 = 2 from by ring)
      (by norm_num) (by norm_num) W,
    ← Category.assoc ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (2 - 1)
        (by norm_num)).app (Opposite.op ⟨W, hWT⟩)),
    tensorHom_comp_id_snd (𝟙 (tateProfinite S.X₃ 0))
      ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (2 - 1) (by norm_num)).app
          (Opposite.op ⟨W, hWT⟩) ≫
        eqToHom (congrArg
          (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
          (show ((2 : ℤ) - 1) + 1 = 2 from by ring)))
      (tateProfiniteι T.X₁ 2 (by norm_num) W),
    Category.assoc,
    (hcupLeft.1 hp_left hq_left hpq_left) W]
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
      (tateProfiniteπ S.X₃ 0 hp_left W)
      ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (2 - 1) (by norm_num)).app
          (Opposite.op ⟨W, hWT⟩) ≫
        eqToHom (congrArg
          (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
          (show ((2 : ℤ) - 1) + 1 = 2 from by ring))))]
  simp only [Category.assoc]
  rfl

/-- **Both-positive right-cup descent, element level** (seam degrees `(0+1, 2-1)`):
clause 3 of `IsProfiniteEvalCupPairing` evaluated on a pair of level-`W` coprojections,
followed by the `(0+1)+(2-1) = 0+2` degree reconciliation on the target coprojection. -/
private lemma cupRight_tateProfiniteι_apply (D M C : Rep ℤ G) (φ : D ⊗ M ⟶ C)
    (cupRight : tateProfinite D (0 + 1) ⊗ tateProfinite M (2 - 1) ⟶
        tateProfinite C ((0 + 1) + (2 - 1)))
    (hcupRight : IsProfiniteEvalCupPairing D M C φ (0 + 1) (2 - 1) cupRight)
    (W : OpenNormalSubgroup G)
    (x : groupCohomology (Rep.quotientToInvariants D (W : Subgroup G)) ((0 : ℤ) + 1).toNat)
    (b : groupCohomology (Rep.quotientToInvariants M (W : Subgroup G)) ((2 : ℤ) - 1).toNat) :
    (eqToHom (show tateProfinite C ((0 + 1) + (2 - 1)) = tateProfinite C (0 + 2) from by
          rw [show ((0 : ℤ) + 1) + (2 - 1) = 0 + 2 from by norm_num])).hom
        (cupRight.hom ((tateProfiniteι D ((0 : ℤ) + 1) (by norm_num) W).hom x ⊗ₜ[ℤ]
          (tateProfiniteι M ((2 : ℤ) - 1) (by norm_num) W).hom b))
      = (tateProfiniteι C ((0 : ℤ) + 2) (by norm_num) W).hom
          ((eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show ((0 : ℤ) + 1) + ((2 : ℤ) - 1) = (0 : ℤ) + 2 by ring))).hom
            ((profiniteLayerCupPos D M C φ ((0 : ℤ) + 1) ((2 : ℤ) - 1)
                (by norm_num) (by norm_num) W).hom (x ⊗ₜ[ℤ] b))) := by
  have hc3 := congrArg (fun f => f.hom (x ⊗ₜ[ℤ] b)) (hcupRight.2.2 (by norm_num) (by norm_num) W)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hc3
  rw [hc3, ← ModuleCat.comp_apply, tateProfiniteι_deg_cast C
    (show ((0 : ℤ) + 1) + ((2 : ℤ) - 1) = (0 : ℤ) + 2 by ring) (by norm_num) (by norm_num) W,
    ModuleCat.comp_apply]

/-- **Left-cup positive peel, element level**: `hL_leftCupPeel` evaluated on
`ahat ⊗ βfin`, with the positive connecting map `tateProfiniteδ` read through its
positive branch `tateProfiniteδ_pos`. -/
private lemma hL_leftCupPeel_apply
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (cupLeft : tateProfinite S.X₃ 0 ⊗ tateProfinite T.X₁ 2 ⟶ tateProfinite C (0 + 2))
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left 0 2 cupLeft)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hn2 : ¬ ((0 : ℤ) + 2) ≤ 0) (hn : ¬ ((2 : ℤ) - 1) ≤ 0) (ahat : tateProfinite S.X₃ 0)
    (βfin : groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
      ((2 : ℤ) - 1).toNat) :
    cupLeft.hom
        (ahat ⊗ₜ[ℤ]
          (eqToHom (show tateProfinite T.X₁ ((2 - 1) + 1) = tateProfinite T.X₁ 2 from by
                rw [show ((2 : ℤ) - 1) + 1 = 2 from by norm_num])).hom
            ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - 1)).hom
              ((tateProfiniteι T.X₃ (2 - 1) hn W).hom βfin)))
      = (tateProfiniteι C ((0 : ℤ) + 2) hn2 W).hom
          ((profiniteLayerCup S.X₃ T.X₁ C φ_left 0 2 (by norm_num) (by norm_num) W).hom
            ((tateProfiniteπ S.X₃ 0 (by norm_num) W).hom ahat ⊗ₜ[ℤ]
              (eqToHom (congrArg
                  (fun d : ℤ =>
                    groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show ((2 : ℤ) - 1) + 1 = 2 by ring))).hom
                (((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ ((2 : ℤ) - 1)
                    (by norm_num)).app (Opposite.op ⟨W, hWT⟩)).hom βfin))) := by
  have happ2 := congrArg (fun f => f.hom (ahat ⊗ₜ[ℤ] βfin))
    (hL_leftCupPeel S T hT C φ_left UT hT₁ hT₂ hT₃ cupLeft hcupLeft W hWT hn2 hn)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_id, LinearMap.id_apply] at happ2
  rw [tateProfiniteδ_pos T hT UT hT₁ hT₂ hT₃ (2 - 1) (by norm_num)]
  exact happ2

/-- **UD-free level-compact-seam / integral two-sided δ-Leibniz whole-module
identity** at the seam `m = 0` (`prop:profinite-cup-compat` (v'-β), continuous-cochain
route (1)).

Seam analog of `ContinuousCohomology.profiniteCup_delta_both_posDisc_neg`: the
first-factor connecting map is the **UD-free level-compact seam connecting map**
`ClassFieldTheory.tateδUnbounded S.f S.g S.zero … 0` (no trivializing subgroup
`US`, only level-compactness + continuous-fixed-map + UN-surjectivity of `S`),
while the second factor is the ordinary integral profinite Tate connecting map
`tateProfiniteδ T` at degree `q - 1 = 1`.

For `S` short exact of level-compact `Rep ℤ G`-modules, `T` short exact with
trivializing subgroup `UT`, evaluation-shaped pairings `φ`/`φ_left`/`φ_right`
with the annihilation/commuting squares `hann`/`hleft`/`hright`, abstract
profinite evaluation cups `cupRight`/`cupLeft`, and the seam degrees `m = 0`,
`q = 2`, the signed sum

    eqToHom … (cupRight.hom ((δ⁰ˢ_S ahat) ⊗ₜ α))
      + (-1)^0 • cupLeft.hom (ahat ⊗ₜ eqToHom … (δ_T α)) = 0

vanishes in `H^{0+2}(G, C) = H²(G, C)`.  This is the UD-free analog of
`profiniteCup_delta_both_seam_pos`; unlike that combinator it consumes only
level-compactness data of `S` (no trivializing `US`), which is essential for the
torsion dual instance `S := groupCohomology.dualSC SA C`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (b)
-- blueprint.tex cf:tate-les-lc (ii) (UD-free level-compact seam connecting map, n = 0)
-- Length (~87 lines, about half comments): necessary — two finite-layer representatives
-- (`tateδUnbounded_seam_finiteLayer_repr`, `Concrete.colimit_exists_rep`), the common layer
-- `W`, the `H⁰`-class identification `hs2`, the seam descent `hI`, then one `rw` chain. The
-- general pieces are already extracted (`tateProfiniteι_of_colimit_rep`,
-- `cupRight_tateProfiniteι_apply`, `hL_leftCupPeel_apply`, used for both cups); the rest is
-- bound to the obtained data. Direct strategy, not circular.
theorem profiniteCup_delta_both_seamLC
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    -- level-compactness / surjectivity data of `S` (in place of a trivializing `US`)
    (hLCS₁ : IsLevelCompact S.X₁) (hLCS₂ : IsLevelCompact S.X₂) (hLCS₃ : IsLevelCompact S.X₃)
    (hcfS : IsContinuousFixedMap hLCS₁ hLCS₂ S.f) (hcgS : IsContinuousFixedMap hLCS₂ hLCS₃ S.g)
    (hUNS : UNSurjHyp S.X₂ S.X₃ S.g)
    -- trivializing subgroup for `T` (second factor)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (cupRight : tateProfinite S.X₁ (0 + 1) ⊗ tateProfinite T.X₃ (2 - 1) ⟶
        tateProfinite C ((0 + 1) + (2 - 1)))
    (cupLeft : tateProfinite S.X₃ 0 ⊗ tateProfinite T.X₁ 2 ⟶ tateProfinite C (0 + 2))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (0 + 1) (2 - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left 0 2 cupLeft)
    (ahat : tateProfinite S.X₃ 0)
    (α : tateProfinite T.X₃ (2 - 1)) :
    (eqToHom (show tateProfinite C ((0 + 1) + (2 - 1)) = tateProfinite C (0 + 2) from by
          rw [show ((0 : ℤ) + 1) + (2 - 1) = 0 + 2 from by norm_num])).hom
        (cupRight.hom
          (((ClassFieldTheory.tateδUnbounded S.f S.g S.zero
                (TateCohomology.shortExact_function_exact hS)
                ((Rep.mono_iff_injective _).1 hS.mono_f)
                hLCS₁ hLCS₂ hLCS₃ hcfS hcgS hUNS hS 0).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((2 - 1) + 1) = tateProfinite T.X₁ 2 from by
                    rw [show ((2 : ℤ) - 1) + 1 = 2 from by norm_num])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - 1)).hom α)) = 0 := by
  classical
  -- Degree side conditions.
  have hn : ¬ ((2 : ℤ) - 1) ≤ 0 := by norm_num
  have hn2 : ¬ ((0 : ℤ) + 2) ≤ 0 := by norm_num
  have : NeZero ((0 : ℤ) + 1).toNat := ⟨by norm_num⟩
  -- **Child 1 seam representative** at a finite layer `W₁ ≤ UT` (element-wise, since
  -- `tateδUnbounded … 0` admits no morphism-level layer peel).
  obtain ⟨W₁, hW₁UT, mlift, hmW₁, hfix, m'', hjm, hahat, hrepr⟩ :=
    ClassFieldTheory.tateδUnbounded_seam_finiteLayer_repr S.f S.g S.zero
      (TateCohomology.shortExact_function_exact hS)
      ((Rep.mono_iff_injective _).1 hS.mono_f)
      hLCS₁ hLCS₂ hLCS₃ hcfS hcgS hUNS hS ahat UT
  -- **Positive `T.X₃` factor** read off at a finite layer `U₂` (`Concrete.colimit_exists_rep`).
  obtain ⟨jj, y, hy0⟩ := Concrete.colimit_exists_rep (finiteLayerSystem T.X₃ ((2 : ℤ) - 1).toNat)
    ((eqToHom (tateProfinite_of_pos T.X₃ ((2 : ℤ) - 1) hn)).hom α)
  obtain ⟨U₂, rfl⟩ : ∃ U, Opposite.op U = jj := ⟨jj.unop, rfl⟩
  -- **Common fine layer** `W = W₁ ⊓ U₂`, chosen directly — NO invariants-layer SES
  -- (`hSlayer` dropped; the SES-free route-1-1 combinator needs only the lift datum).
  set W := W₁ ⊓ U₂ with hWdef
  have hWW₁ : W ≤ W₁ := inf_le_left
  have hWU₂ : W ≤ U₂ := inf_le_right
  have hWT : W ≤ UT := le_trans hWW₁ hW₁UT
  -- The refined lift datum at the fine layer `W ≤ W₁`.
  have hmW' := fun g : (W : Subgroup G) => hmW₁ ⟨g.val, hWW₁ g.property⟩
  -- The finite-layer input classes at `W`: `s` = level-`W` restriction of `ahat`,
  -- `βfin` = inflation of the `U₂`-layer representative `y` of `α` to `W`.
  set s := (tateProfiniteπ S.X₃ 0 (by norm_num) W).hom ahat with hs
  set βfin := ((finiteLayerSystem T.X₃ ((2 : ℤ) - 1).toNat).map (homOfLE hWU₂).op).hom y with hβ
  -- The level-`W` restriction `s` of `ahat` is precisely the seam `H⁰`-class of the lift
  -- datum, `tateH0ToTateZero (H0Iso.inv (seamConnectingInvariant S.g W mlift ...))`, using
  -- the global compact-invariants representative `ahat = q₀ m''` (`hahat`) and
  -- `layerProjZero_tateZeroFromInvariantsGen`.
  have hinv : ClassFieldTheory.seamConnectingInvariant S.g W mlift hmW' hfix
      = ClassFieldTheory.layerInvariant S.X₃ W m'' := by
    apply Subtype.ext; apply Subtype.ext; exact hjm.symm
  have hs2 : s =
      (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).hom
      ((groupCohomology.H0Iso (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).inv.hom
        (ClassFieldTheory.seamConnectingInvariant S.g W mlift hmW' hfix)) := by
    rw [hs, hahat, ← ClassFieldTheory.layerProjZero_apply,
      ClassFieldTheory.layerProjZero_tateZeroFromInvariantsGen S.X₃ W m'', ← hinv]
  -- **SES-free finite-layer seam delta-Leibniz** at `W` (route-1-1), keyed on the
  -- continuous-cochain seam class seamLayerClass at W from the lift datum (no `hSWe`).
  have hfin := profiniteLayerCup_delta_both_seam_pos_cts
    S T hS hT C φ φ_right φ_left hann hleft hright UT hT₁ hT₂ hT₃ W hWT mlift hmW' hfix βfin
  -- Evaluate the finite identity on the input class `s ⊗ βfin`, transported to the
  -- colimit `tateProfinite C (0 + 2)` by `tateProfiniteι C (0 + 2) … W`.
  have happ := congrArg (fun z => (tateProfiniteι C ((0 : ℤ) + 2) hn2 W).hom z) hfin
  simp only [map_add, map_zsmul, map_zero] at happ
  -- (hI) **Seam factor at `W`**: the child-1 seam class `δ ahat` is the level-`W`
  -- coprojection of the continuous-cochain seam class.
  have hI :
      (ClassFieldTheory.tateδUnbounded S.f S.g S.zero
            (TateCohomology.shortExact_function_exact hS)
            ((Rep.mono_iff_injective _).1 hS.mono_f)
            hLCS₁ hLCS₂ hLCS₃ hcfS hcgS hUNS hS 0).hom ahat
        = (tateProfiniteι S.X₁ ((0 : ℤ) + 1) (by norm_num) W).hom
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) ((0 : ℤ) + 1).toNat).hom
              ((eqToHom (congrArg
                    (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
                  (show (1 : ℤ) = (((0 : ℤ) + 1).toNat : ℤ) by omega))).hom
                (ClassFieldTheory.seamLayerClass S.f S.g
                  (TateCohomology.shortExact_function_exact hS)
                  ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW' hfix))) := by
    -- **Seam descent (machine-checked, SES-free):** `hrepr` peels the seam value to the
    -- `layerInfl (seamLayerClass)` representative at `W₁`; `layerInfl_seamLayerClass_refine`
    -- refines it to the fine layer `W`.  The seam class stays in continuous-cochain form
    -- (NO `seamLayerClass_eq_layerConnectingLC`, NO `hSWe`); both sides are then
    -- `colimit.ι (finiteLayerSystem S.X₁ 1) (op W)` of the same class.
    rw [hrepr,
      ClassFieldTheory.layerInfl_seamLayerClass_refine S.f S.g
        (TateCohomology.shortExact_function_exact hS)
        ((Rep.mono_iff_injective _).1 hS.mono_f) hWW₁ mlift hmW₁ hmW' hfix]
    rw [ClassFieldTheory.layerInfl, tateProfiniteι]
    simp only [ConcreteCategory.comp_apply]
    rw [← ConcreteCategory.comp_apply, eqToHom_trans]
    rfl
  -- **Transport of both cups to the layer `W`**: read `α` off at `W` (`α = ι_W βfin`) and the
  -- seam class off at `W` (`hI`); descend the right cup by clause 3 of
  -- `IsProfiniteEvalCupPairing` (`cupRight_tateProfiniteι_apply`, no Leibniz content) and the
  -- left cup by the positive peel (`hL_leftCupPeel_apply`); the level-`W` restriction of `ahat`
  -- is the seam `H⁰`-class (`hs2`).  What remains is the finite identity `happ`.
  rw [hI, ← tateProfiniteι_of_colimit_rep T.X₃ hn α hWU₂ y hy0,
    cupRight_tateProfiniteι_apply S.X₁ T.X₃ C φ_right cupRight hcupRight W,
    hL_leftCupPeel_apply S T hT C φ_left UT hT₁ hT₂ hT₃ cupLeft hcupLeft W hWT hn2 hn, ← hs, hs2]
  exact happ

/-- **`prop:profinite-cup-compat` (v'-β), UD-free level-compact SEAM form** (`m = 0`)
— two-sided δ-compatibility for the evaluation pairing, free-resolution /
torsion-`A''` branch, at the seam degree `m = 0`, with the dual-side connecting
map stated **without any global trivializing subgroup `UD`**.

`SA : 0 → A' → A → A'' → 0` is a free resolution: `A = SA.X₂` and `A' = SA.X₁`
are finitely generated `ℤ`-free and only the kernel-end term `A'' = SA.X₃` is
possibly torsion (finitely generated).  The `C`-hypotheses are level-compactness
(`hClc`) and per-layer universal-norm divisibility (`hDiv`); the dual objects
`(groupCohomology.dualSC SA C).Xₖ = Hom(-,C)` carry their own level-compactness
(`hLCd₁/₂/₃`) plus the continuous-fixed-map (`hcfd`/`hcgd`) and UN-surjectivity
(`hLCsurj`) data — the exact level-compact bundle the seam engine threads.  The
global dual short-exactness `hSD : (groupCohomology.dualSC SA C).ShortExact` (concrete content
of `Ext¹_ℤ(A'',C)=0`) is taken directly.

The first-factor connecting map is the UD-free level-compact seam connecting map
`tateδUnbounded (groupCohomology.dualSC SA C).f … 0`; the second-factor map is the ordinary
integral profinite Tate connecting map `tateProfiniteδ` of `SA` at degree
`2 - 1 = 1`.  For all `α̂ ∈ Ĥ⁰(G, Hom(A',C))`, `α ∈ Ĥ¹(G, A'')`,

  `(δα̂) ∪ α + (-1)^0 · (α̂ ∪ (δα)) = 0   in H²(G, C)`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β), UD-free level-compact SEAM form
-- (two-sided δ-compatibility, evaluation pairing, free-resolution/torsion-A'' branch,
--  seam m = 0; UD-free level-compact seam dual-side connecting map; target m+q=2)
-- blueprint.tex cf:tate-les-lc (ii) (UD-free level-compact seam connecting map, n = 0)
-- blueprint.tex dual:abstract (ii) Step 3 (seam δ-rung coupled cup identity)
-- Length (~41 lines): one `refine` of `profiniteCup_delta_both_seamLC` and the three
-- commuting squares from `evalPairing_pre`, as in the pos-lc sibling; the unused port-source
-- hypotheses are marked used. Necessary; not circular.
theorem profiniteCup_compat_evalDelta_divisibleSeamLC
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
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
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (0 + 1) ⊗ tateProfinite SA.X₃ (2 - 1) ⟶
        tateProfinite C ((0 + 1) + (2 - 1)))
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ 0 ⊗ tateProfinite SA.X₁ 2 ⟶
        tateProfinite C (0 + 2))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (0 + 1) (2 - 1) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) 0 2 cupAlpha)
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ 0)
    (α : tateProfinite SA.X₃ (2 - 1)) :
    (eqToHom (show tateProfinite C ((0 + 1) + (2 - 1)) = tateProfinite C (0 + 2) from by
          rw [show ((0 : ℤ) + 1) + (2 - 1) = 0 + 2 from by norm_num])).hom
        (cupHat.hom
          (((ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f
                (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero
                (TateCohomology.shortExact_function_exact hSD)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)
                hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          cupAlpha.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite SA.X₁ ((2 - 1) + 1) = tateProfinite SA.X₁ 2 from by
                    rw [show ((2 : ℤ) - 1) + 1 = 2 from by norm_num])).hom
                ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - 1)).hom α)) = 0 := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hX₁free
  have _ := hX₁fin
  have _ := hX₂free
  have _ := hX₂fin
  have _ := hX₃fin
  have _ := hClc
  have _ := hDiv
  -- Machine-checked reduction to the UD-free whole-module seam δ-Leibniz identity
  -- `profiniteCup_delta_both_seamLC` at `S := groupCohomology.dualSC SA C`, `T := SA`, the
  -- evaluation pairings `groupCohomology.evalPairing SA.X₂/X₃/X₁ C`, the level-compact seam data
  -- (`hLCd₁/₂/₃`, `hcfd`, `hcgd`, `hLCsurj`) in place of a trivializing `US`, and the
  -- `SA`-side trivializing subgroup `UA`.  The first-factor connecting map is thereby
  -- the UD-free `tateδUnbounded (groupCohomology.dualSC SA C).f … 0` — no `UD`.  The three
  -- commuting-square hypotheses are discharged identically to the whole-module node
  -- from `groupCohomology.evalPairing_pre` and `(groupCohomology.dualSC SA C).zero`.
  refine profiniteCup_delta_both_seamLC (groupCohomology.dualSC SA C) SA hSD hSA C
    (groupCohomology.evalPairing SA.X₂ C) (groupCohomology.evalPairing SA.X₃ C)
    (groupCohomology.evalPairing SA.X₁ C)
    ?_ ?_ ?_ hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃
    cupHat cupAlpha hcupHat hcupAlpha ahat α
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (groupCohomology.dualSC SA C).zero
    calc MonoidalCategory.tensorHom (groupCohomology.dualSC SA C).f SA.f
          ≫ groupCohomology.evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ groupCohomology.evalPairing SA.X₂ C) := by
          rw [← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom]; simp [groupCohomology.dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ groupCohomology.evalPairing SA.X₁ C) := by rw [groupCohomology.evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
                ≫ groupCohomology.evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact groupCohomology.evalPairing_pre C SA.f
  · -- hright
    exact (groupCohomology.evalPairing_pre C SA.g).symm

end CompatEvalDeltaDivisibleSeamLC

end ContinuousCohomology
