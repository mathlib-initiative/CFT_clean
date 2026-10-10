/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# Part 10 (seam engine foundation): the degree-1 whole-group cup `θ`-bridge

Task `dual-5-3-1-1-3-1-1` — the *shared foundation* for the `i = 1` seam
p-primary five-lemma functoriality/δ engine (`dual-5-3-1-1-3-1`).

For the `i ≤ 0` regime, every ladder square reduces to a cup identity in
`H²(G,C)` through the **whole-group `θ ↔ inv_G ∘ cup` bridge**
`TateCohomology.thetaLeZeroCts_eq_invG_cup` (built from `dualityPairing_eq_invG_cup`),
and the concrete `IsProfiniteEvalCupPairing` cups are supplied by
`exists_evalCup_ladderColumn` / `exists_evalCup_deltaRungHat` / `_deltaRungAlpha`,
all wrappers over the `p ≤ 0` existence lemma `exists_isProfiniteEvalCupPairing`.
The pos regime `i ≥ 2` sibling (`dual-5-2-2-3-1-1`) built the swapped analog in
`CFT/Duality/TopologicalPairingSwappedBridge.lean`.

At the **seam** `i = 1` the bidegree is `(1, 1)`: BOTH the Hom-factor
`Ĥ¹(G,Hom(A,C))` and the module-factor `Ĥ¹(G,A)` are ordinary positive
cohomology.  Hence `TateCohomology.dualityPairing₁` is built from the ordinary
**both-positive** profinite cup `ContinuousCohomology.exists_profiniteCupPairingPos`
(`cor:profinite-cup-pairing`, positive range, `p = q = 1`, output degree `2`) —
NOT the swapped cup of the pos regime.  So the degree-1 bridge is the direct
analog of the negative `dualityPairing_eq_invG_cup` (both factors inflated via
`tateProfiniteι`).  This module builds the seam analogs of both the bridge and
the eval-cup witnesses:

* **`exists_isProfiniteEvalCupPairingBothPos`** — the both-positive (`1 ≤ p`,
  `1 ≤ q`) analog of `exists_isProfiniteEvalCupPairing`, supplying the ordinary
  both-positive cup satisfying `IsProfiniteEvalCupPairing` (only clause 3 is
  non-vacuous);
* **`profiniteCup_compat_inflationPos`** — the both-positive analog of
  `profiniteCup_compat_inflation`: two both-positive pairings satisfying the
  finite-layer descent characterization coincide (double-colimit joint-epi);
* **`dualityPairing₁_eq_invG_cup`** — `⟨x,y⟩₁ = inv_G(x ∪ y)` for any
  both-positive evaluation cup satisfying `IsProfiniteEvalCupPairing`;
* **`thetaOneCts_eq_invG_cup`** — the same identity for the vertical pairing map
  `θ = thetaOneCts`;
* **`exists_evalCup_ladderColumnOne`** / **`exists_evalCup_deltaRungHatOne`** /
  **`exists_evalCup_deltaRungAlphaOne`** — the concrete both-positive eval-cup
  witnesses for the seam column and δ-rung.

Faithful to `blueprint.tex` `dual:topological-pairing`(b),
`cor:profinite-cup-pairing`, `prop:profinite-cup-compat`(v)/(v′).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace ContinuousCohomology

universe u

/-- **Existence of an evaluation-cup pairing with both factors positive** (`1 ≤
p`, `1 ≤ q`) — the both-positive analog of `exists_isProfiniteEvalCupPairing`.

When both factors sit in ordinary degrees `p ≥ 1`, `q ≥ 1`, the ordinary
both-positive profinite cup pairing `exists_profiniteCupPairingPos`
(`cor:profinite-cup-pairing`, positive range) already supplies a map satisfying
`IsProfiniteEvalCupPairing`: clause 3 (the both-positive finite-layer descent
characterization `profiniteLayerCupPos`) is *exactly* its defining spec, while
clauses 1 and 2 (which require `p ≤ 0` and `q ≤ 0` respectively) are vacuous
under `1 ≤ p`, `1 ≤ q`, discharged by `omega`.

This is the seam-regime wrapper the `i = 1` ladder verticals (degrees `(1, 1)`)
and the seam δ-rung both-positive node consume: at the seam bidegree only clause
3 is ever non-vacuous. -/
-- blueprint.tex prop:profinite-cup-compat (v)/(v′)
-- (evaluation cup with both factors positive, 1 ≤ p, 1 ≤ q; only clause 3 is non-vacuous)
theorem exists_isProfiniteEvalCupPairingBothPos {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (D M C : Rep k G) (φ : D ⊗ M ⟶ C) (p q : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ pairing : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite C (p + q),
      IsProfiniteEvalCupPairing D M C φ p q pairing := by
  obtain ⟨pairing, hpairing⟩ := exists_profiniteCupPairingPos D M C φ p q hp hq
  refine ⟨pairing, ?_, ?_, ?_⟩
  · -- clause 1: vacuous, `p ≤ 0` contradicts `1 ≤ p`
    intro hp' _ _; exact absurd hp' (by omega)
  · -- clause 2: vacuous, `q ≤ 0` contradicts `1 ≤ q`
    intro _ hq' _; exact absurd hq' (by omega)
  · -- clause 3: the both-positive finite-layer characterization is the pairing's spec
    intro _ _ U; exact hpairing U

/-- **`prop:profinite-cup-compat` (i), both-positive range** — uniqueness of the
finite-layer descent for the ordinary both-positive cup (`p, q ≥ 1`).

The both-positive analog of `profiniteCup_compat_inflation`: any two pairings
satisfying the both-positive finite-layer descent characterization (clause 3 of
`IsProfiniteEvalCupPairing`, i.e. the descent through **both** inflation
colimits, `x ∪ y = inf(x_U ∪ y_U)`) coincide.  The diagonal level-`U`
coprojections `tateProfiniteι D p U ⊗ tateProfiniteι M q U` are jointly epic
(`tensor_tateProfiniteι_diag_hom_ext`, double-colimit descent), and both pairings
satisfy the *same* finite-layer characterization, so they agree after
precomposition with every such coprojection. -/
-- blueprint.tex prop:profinite-cup-compat (i) (inflation compatibility; both-positive range)
theorem profiniteCup_compat_inflationPos {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (D M C : Rep k G) (φ : D ⊗ M ⟶ C) (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (pairing pairing' : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite C (p + q))
    (h : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι D p (by omega) U)
              (tateProfiniteι M q (by omega) U) ≫ pairing =
          profiniteLayerCupPos D M C φ p q hp hq U ≫ tateProfiniteι C (p + q) (by omega) U)
    (h' : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι D p (by omega) U)
              (tateProfiniteι M q (by omega) U) ≫ pairing' =
          profiniteLayerCupPos D M C φ p q hp hq U ≫ tateProfiniteι C (p + q) (by omega) U) :
    pairing = pairing' := by
  apply tensor_tateProfiniteι_diag_hom_ext D M p q (by omega) (by omega)
  intro U
  exact (h U).trans (h' U).symm

end ContinuousCohomology

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### The seam whole-group both-positive cup `θ`-bridge -/

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ cup` form of the duality pairing** for `i = 1`
(`dual:topological-pairing`(b), both factors ordinary positive cohomology).

The whole-group pairing `⟨x,y⟩₁ = dualityPairing₁ … x y` equals `inv_G ( x ∪ y )`
for **any** ordinary both-positive profinite evaluation cup `cup` satisfying the
finite-layer characterization `IsProfiniteEvalCupPairing (homRep A C) A C
(evalPairing A C) 1 1`, cast from the output degree `1 + 1` to `2`.

`dualityPairing₁` is defined against the *chosen* cup `Classical.choose
(exists_profiniteCupPairingPos …)`; this lemma reconciles it with the global cup
the compat node quantifies over, using the both-positive uniqueness of the
finite-layer descent `profiniteCup_compat_inflationPos` (`p = q = 1` regime, third
conjunct of `IsProfiniteEvalCupPairing`).  This is what lets the seam engine
children rewrite each degree-1 `θ`-vertical into a both-positive cup value in
`H²(G,C)`.  It is the `i = 1` analog of `dualityPairing_eq_invG_cup`. -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩₁ = inv_G(x ∪ y) for the global cup, i = 1)
theorem dualityPairing₁_eq_invG_cup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (cup : tateProfinite (homRep A C) 1 ⊗ tateProfinite A 1 ⟶
        tateProfinite C (1 + 1))
    (hcup : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep A C) A C
        (groupCohomology.evalPairing A C) 1 1 cup)
    (hdeg : tateProfinite C (1 + 1) = tateProfinite C 2)
    (x : ↥(tateProfinite (homRep A C) 1)) (y : ↥(tateProfinite A 1)) :
    dualityPairing₁ A C fmC hCd x y
      = invG C fmC hCd (ModuleCat.Hom.hom (cup ≫ eqToHom hdeg) (x ⊗ₜ[ℤ] y)) := by
  classical
  -- The finite-layer characterization of the chosen cup (its `choose_spec`).
  have hchar := Classical.choose_spec (ContinuousCohomology.exists_profiniteCupPairingPos
      (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl)
  -- Uniqueness of the both-positive finite-layer descent: the chosen cup equals `cup`.
  have huniq : Classical.choose (ContinuousCohomology.exists_profiniteCupPairingPos
      (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl) = cup :=
    ContinuousCohomology.profiniteCup_compat_inflationPos (homRep A C) A C
      (groupCohomology.evalPairing A C)
      1 1 le_rfl le_rfl _ cup hchar (hcup.2.2 le_rfl le_rfl)
  -- Rewrite `dualityPairing₁` to the `invG ∘ (chosen cup cast)` form, then rewrite the cup.
  rw [dualityPairing₁_apply, huniq]

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ cup` bridge for the vertical pairing map** `θ =
thetaOneCts` (`dual:topological-pairing`(b) feeding `dual:abstract`(i) Step 2,
`i = 1`).

The vertical pairing map `θ = thetaOneCts A C fmC hCd` (the adjoint of the
whole-group both-positive duality pairing) is the whole-group `inv_G ∘ (- ∪ -)`
pairing: for every discrete source class `x : TateDisc (homRep A C) 1` and every
discrete `A`-side class `y : TateDisc A 1`,

  `θ x y = inv_G ( cup.hom (equiv x ⊗ equiv y) )`

for **any** global both-positive evaluation cup `cup` satisfying
`IsProfiniteEvalCupPairing`, cast into `H²(G,C)`.  This pins `thetaOneCts`'s
definition down as the *global* cup+invariant form in which the seam
functoriality and δ-rung compat clauses are stated, so both seam engine children
reduce their degree-1 ladder squares to cup identities in `H²(G,C)`.  It is
`thetaOneCts_apply_apply` composed with `dualityPairing₁_eq_invG_cup`
(`thetaOne = dualityPairing₁`).  It is the `i = 1` analog of
`thetaLeZeroCts_eq_invG_cup`. -/
-- blueprint.tex dual:topological-pairing (b) (θ x y = inv_G(x ∪ y) for the global cup, i = 1)
theorem thetaOneCts_eq_invG_cup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (cup : tateProfinite (homRep A C) 1 ⊗ tateProfinite A 1 ⟶
        tateProfinite C (1 + 1))
    (hcup : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep A C) A C
        (groupCohomology.evalPairing A C) 1 1 cup)
    (hdeg : tateProfinite C (1 + 1) = tateProfinite C 2)
    (x : TateDisc (homRep A C) 1) (y : TateDisc A 1) :
    QModZd.equiv (thetaOneCts A C fmC hCd x y)
      = invG C fmC hCd (ModuleCat.Hom.hom (cup ≫ eqToHom hdeg)
          (TateDisc.equiv (homRep A C) 1 x ⊗ₜ[ℤ] TateDisc.equiv A 1 y)) := by
  rw [thetaOneCts_apply_apply]
  exact dualityPairing₁_eq_invG_cup A C fmC hCd cup hcup hdeg
    (TateDisc.equiv (homRep A C) 1 x) (TateDisc.equiv A 1 y)

/-! ### The seam both-positive eval-cup witnesses -/

open MonoidalCategory in
/-- **Concrete both-positive evaluation-cup pairing for the seam ladder column**
at degrees `(1, 1)` (`cupA`/`cupF`/`cupR` of the seam `i = 1` verticals).

For any discrete corner module `M` the `Hom(-,C)`-side first factor `homRep M C`
sits in ordinary degree `1`, so the both-positive wrapper
`exists_isProfiniteEvalCupPairingBothPos` (`1 ≤ 1`, `1 ≤ 2 - 1`) supplies the
ordinary both-positive evaluation cup `Ĥ¹(G,Hom(M,C)) ⊗ Ĥ¹(G,M) ⟶ Ĥ²(G,C)`
satisfying `IsProfiniteEvalCupPairing` for `evalPairing M C`.  It is the `i = 1`
analog of `exists_evalCup_ladderColumn`. -/
-- blueprint.tex dual:abstract (i) Step 2 (seam ladder-column both-positive eval cup at (1, 1))
theorem exists_evalCup_ladderColumnOne (M C : Rep ℤ G) :
    ∃ cup : tateProfinite (homRep M C) 1 ⊗ tateProfinite M (2 - 1) ⟶
        tateProfinite C (1 + (2 - 1)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (homRep M C) M C
        (groupCohomology.evalPairing M C) 1 (2 - 1) cup :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos (homRep M C) M C
    (groupCohomology.evalPairing M C) 1 (2 - 1) (by omega) (by omega)

open MonoidalCategory in
/-- **Concrete `cupHat` both-positive evaluation-cup pairing of the seam δ-rung**
at degrees `(m+1, 2-(m+1))`, both-positive regime.

The first factor `(groupCohomology.dualSC SA C).X₁ = Hom(A,C)` sits in ordinary degree
`m + 1 ≥ 1`; supplying `1 ≤ 2 - (m+1)` puts the pair in the both-positive
orientation, so `exists_isProfiniteEvalCupPairingBothPos` supplies the ordinary
both-positive evaluation cup satisfying `IsProfiniteEvalCupPairing` for
`groupCohomology.evalPairing SA.X₃ C`.  It is the seam analog of `exists_evalCup_deltaRungHat`;
the degree hypotheses are supplied by the caller (the seam δ-rung engine) since
the seam regime recasts them to its target degrees. -/
-- blueprint.tex dual:abstract (i) Step 2 (seam δ-rung both-positive eval cup `cupHat`)
theorem exists_evalCup_deltaRungHatOne (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hp : 1 ≤ m + 1) (hq : 1 ≤ 2 - (m + 1)) :
    ∃ cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
        tateProfinite SA.X₃ (2 - (m + 1)) ⟶
        tateProfinite C ((m + 1) + (2 - (m + 1))),
      ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos (groupCohomology.dualSC SA C).X₁
    SA.X₃ C
    (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) hp hq

open MonoidalCategory in
/-- **Concrete `cupAlpha` both-positive evaluation-cup pairing of the seam
δ-rung** at degrees `(m, 2-m)`, both-positive regime.

The first factor `(groupCohomology.dualSC SA C).X₃ = Hom(R,C)` sits in ordinary degree
`m ≥ 1`; supplying `1 ≤ 2 - m` puts the pair in the both-positive orientation, so
`exists_isProfiniteEvalCupPairingBothPos` supplies the ordinary both-positive
evaluation cup satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₁ C`.
It is the seam analog of `exists_evalCup_deltaRungAlpha`; the degree hypotheses are
supplied by the caller. -/
-- blueprint.tex dual:abstract (i) Step 2 (seam δ-rung both-positive eval cup `cupAlpha`)
theorem exists_evalCup_deltaRungAlphaOne (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hp : 1 ≤ m) (hq : 1 ≤ 2 - m) :
    ∃ cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ (2 - m) ⟶
        tateProfinite C (m + (2 - m)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos (groupCohomology.dualSC SA C).X₃
    SA.X₁ C
    (groupCohomology.evalPairing SA.X₁ C) m (2 - m) hp hq

end TateCohomology
