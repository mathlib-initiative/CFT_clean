/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# Part 10 (pos engine foundation): the whole-group swapped-cup `θ`-bridge

Task `dual-5-2-2-3-1-1` — the *shared foundation* for the `i ≥ 2` p-primary
five-lemma functoriality/δ engine (`dual-5-2-2-3-1`).

For the `i ≤ 0` regime, every ladder square reduces to a cup identity in
`H²(G,C)` through the **whole-group `θ ↔ inv_G ∘ cup` bridge**
`TateCohomology.thetaLeZeroCts_eq_invG_cup` (built from
`dualityPairing_eq_invG_cup`), and the concrete `IsProfiniteEvalCupPairing` cups
are supplied by `ClassFieldTheory.exists_evalCup_ladderColumn` /
`exists_evalCup_deltaRungHat` / `_deltaRungAlpha`, all wrappers over the `p ≤ 0`
existence lemma `exists_isProfiniteEvalCupPairing`.

For the pos regime `i ≥ 2` the negative Tate factor `Ĥ²⁻ⁱ(G,A)` (`2 - i ≤ 0`)
sits **second**, so the whole-group pairing `TateCohomology.dualityPairing₂`
(`= dualityPairingSwapped`, hence `thetaGeTwo`) is built from the **swapped**
profinite cup `ContinuousCohomology.profiniteCupSwapped` and carries the
graded-commutativity sign `(-1)^((i*(2-i)).natAbs)`.  This module builds the pos
analogs of both the bridge and the eval-cup witnesses:

* **`dualityPairing₂_eq_invG_swappedCup`** — `⟨x,y⟩ᵢ = inv_G(x ∪_sw y)` for the
  swapped evaluation cup (definitional, pinning `profiniteCupSwapped` down);
* **`thetaGeTwoCts_eq_invG_swappedCup`** — the same identity for the vertical
  pairing map `θ = thetaGeTwoCts`;
* **`dualityPairing₂_eq_invG_braided`** — the reconciliation to the braided
  `exists_profiniteCupPairing` (negative `A`-factor first, positive Hom-factor
  second) via `profiniteCupSwapped_graded_comm`, exposing the sign
  `(-1)^((i*(2-i)).natAbs)` explicitly;
* **`exists_isProfiniteEvalCupPairingSwapped`** — the pos (`1 ≤ p`, `q ≤ 0`)
  analog of `exists_isProfiniteEvalCupPairing`, supplying the swapped evaluation
  cup satisfying `IsProfiniteEvalCupPairing` (only clause 2 is non-vacuous);
* **`exists_evalCup_ladderColumnPos`** / **`exists_evalCup_deltaRungHatPos`** /
  **`exists_evalCup_deltaRungAlphaPos`** — the concrete swapped eval-cup
  witnesses for the ladder column and δ-rung.

Faithful to `blueprint.tex` `dual:topological-pairing`(b),
`cor:profinite-cup-pairing-swapped`, `prop:profinite-cup-compat`(v)/(v′).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace ContinuousCohomology

universe u

/-- **Existence of an evaluation-cup pairing with a positive first factor** (`1 ≤
p`, `q ≤ 0`) — the swapped-orientation analog of `exists_isProfiniteEvalCupPairing`.

When the first factor sits in ordinary degree `p ≥ 1` and the second in Tate
degree `q ≤ 0` (with `p + q ≥ 1`), the **swapped** profinite cup pairing
`profiniteCupSwapped` (`cor:profinite-cup-pairing-swapped`) already supplies a map
satisfying `IsProfiniteEvalCupPairing`: clause 2 (the swapped-cup identity) holds
by `rfl` (`profiniteCupSwapped`'s hypotheses are proof-irrelevant), while clauses
1 and 3 (which require `p ≤ 0` and `1 ≤ q` respectively) are vacuous under
`1 ≤ p`, `q ≤ 0`, discharged by `omega`.

This is the pos-regime wrapper the `i ≥ 2` p-primary ladder verticals (degrees
`(i, 2-i)` with `i ≥ 2`) and the pos δ-rung consume: their first factor
`Hom(-,C)` always sits in a positive degree, so only clause 2 is ever
non-vacuous. -/
-- blueprint.tex prop:profinite-cup-compat (v)/(v′)
-- (evaluation cup with a positive first factor, 1 ≤ p, q ≤ 0; only clause 2 is non-vacuous)
theorem exists_isProfiniteEvalCupPairingSwapped {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (D M C : Rep k G) (φ : D ⊗ M ⟶ C) (p q : ℤ)
    (hp : 1 ≤ p) (hq : q ≤ 0) (hpq : 1 ≤ p + q) :
    ∃ pairing : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite C (p + q),
      IsProfiniteEvalCupPairing D M C φ p q pairing := by
  refine ⟨profiniteCupSwapped D M C φ p q hp hq hpq, ?_, ?_, ?_⟩
  · -- clause 1: vacuous, `p ≤ 0` contradicts `1 ≤ p`
    intro hp' _ _; exact absurd hp' (by omega)
  · -- clause 2: the swapped-cup identity holds by proof irrelevance
    intro _ _ _; rfl
  · -- clause 3: vacuous, `1 ≤ q` contradicts `q ≤ 0`
    intro _ hq' _; exact absurd hq' (by omega)

end ContinuousCohomology

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### The pos whole-group swapped-cup `θ`-bridge -/

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ (- ∪_sw -)` form of the duality pairing** for `i ≥ 2`
(`dual:topological-pairing`(b), negative Tate factor `Ĥ²⁻ⁱ(G,A)` second).

The whole-group pairing `⟨x,y⟩ᵢ = dualityPairing₂ … x y` equals
`inv_G ( x ∪_sw y )`, where `x ∪_sw y` is the **swapped** profinite evaluation
cup `ContinuousCohomology.profiniteCupSwapped (homRep A C) A C (evalPairing A C) i
(2-i)` (`cor:profinite-cup-pairing-swapped`) — first factor `x ∈ Ĥⁱ(G,Hom(A,C))`
in ordinary degree `p = i ≥ 1`, second factor `y ∈ Ĥ²⁻ⁱ(G,A)` in negative Tate
degree `j = 2 - i ≤ 0`, output degree `i + (2-i) = 2`.

`dualityPairing₂` is *definitionally* `inv_G (profiniteCupSwapped …)`, so this is
`rfl`; the lemma pins the swapped cup down as the whole-group cup the pos engine
children rewrite each `θ`-vertical into.  It is the `i ≥ 2` analog of
`dualityPairing_eq_invG_cup`. -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩ᵢ = inv_G(x ∪_sw y), i ≥ 2, swapped cup)
theorem dualityPairing₂_eq_invG_swappedCup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2)
    (x : ↥(tateProfinite (homRep A C) i)) (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing₂ A C fmC hCd i hi x y
      = invG C fmC hCd (ModuleCat.Hom.hom
          (ContinuousCohomology.profiniteCupSwapped (homRep A C) A C
              (groupCohomology.evalPairing A C) i (2 - i)
              (by omega) (by omega) (by omega) ≫ eqToHom hdeg) (x ⊗ₜ[ℤ] y)) :=
  rfl

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ (- ∪_sw -)` bridge for the vertical pairing map** `θ =
thetaGeTwoCts` (`dual:topological-pairing`(b) feeding `dual:abstract`(i) Step 2,
`i ≥ 2`).

The vertical pairing map `θ = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ` (the
adjoint of the whole-group swapped duality pairing) is the whole-group
`inv_G ∘ (- ∪_sw -)` pairing: for every discrete source class
`x : TateDisc (homRep A C) i` and every profinite `A`-side element
`w : Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj)` transported to
`Ĥ²⁻ⁱ(G,A)` by `eTgt`,

  `θ x w = inv_G ( (equiv x) ∪_sw (eTgt w) )`

for the swapped evaluation cup, cast into `H²(G,C)`.  This pins
`thetaGeTwoCts`'s definition down as the whole-group swapped cup + invariant
form, in which the pos analog of `profiniteCup_compat_evalDelta_divisiblePos`
and the swapped cup-functoriality clauses are stated, so both engine children
reduce their pos ladder squares to swapped-cup identities in `H²(G,C)`.  It is
the `i ≥ 2` analog of `thetaLeZeroCts_eq_invG_cup`. -/
-- blueprint.tex dual:topological-pairing (b) (θ x w = inv_G(x ∪_sw eTgt w), i ≥ 2)
theorem thetaGeTwoCts_eq_invG_swappedCup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2)
    (x : TateDisc (homRep A C) i)
    (w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :
    QModZd.equiv (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x w)
      = invG C fmC hCd (ModuleCat.Hom.hom
          (ContinuousCohomology.profiniteCupSwapped (homRep A C) A C
              (groupCohomology.evalPairing A C) i (2 - i)
              (by omega) (by omega) (by omega) ≫ eqToHom hdeg)
          (TateDisc.equiv (homRep A C) i x ⊗ₜ[ℤ] eTgt w)) := by
  -- `θ x w` rewrites to `dualityPairing₂ … (equiv x) (eTgt w)` (through the rfl API
  -- lemma `thetaGeTwo_eq_dualityPairing₂`), then apply the definitional swapped-cup bridge.
  rw [thetaGeTwoCts_apply_apply, QModZd.ofHom_apply, thetaGeTwo_eq_dualityPairing₂]
  exact dualityPairing₂_eq_invG_swappedCup A C fmC hCd i hi hdeg
    (TateDisc.equiv (homRep A C) i x) (eTgt w)

open MonoidalCategory in
/-- **Braided-cup reconciliation of the pos duality pairing, with explicit sign**
(`dual:topological-pairing`(b), `cor:profinite-cup-pairing-swapped`, `i ≥ 2`).

For *any* braided profinite cup `bsw : Ĥ²⁻ⁱ(G,A) ⊗ Hⁱ(G,Hom(A,C)) ⟶ H²(G,C)`
(negative `A`-factor first, positive Hom-factor second) satisfying the
finite-layer characterization of `cor:profinite-cup-pairing` for the swapped
evaluation pairing `(β_ A (Hom(A,C))).hom ≫ evalPairing A C`, the whole-group pos
pairing equals the braided cup value times the graded-commutativity sign:

  `⟨x,y⟩ᵢ = (-1)^((i*(2-i)).natAbs) · inv_G ( (β).hom (x ⊗ y) ∪ᵇ ... )`,

where the braided image `(β_ …).hom ≫ bsw ≫ eqToHom` swaps `x ⊗ y` into the
braided orientation.  This reconciles `dualityPairing₂` (definitionally
`inv_G (profiniteCupSwapped …)`) with the braided `exists_profiniteCupPairing`
cup through `profiniteCupSwapped_graded_comm`, exposing the sign explicitly.  It
is the whole-group analog of the finite-layer `dualityPairing₂_reflection`, and
the `i ≥ 2` analog of `dualityPairing_eq_invG_cup`. -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩ᵢ = (-1)^{i(2-i)} inv_G(braided cup), i ≥ 2)
theorem dualityPairing₂_eq_invG_braided (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (bsw : tateProfinite A (2 - i) ⊗ tateProfinite (homRep A C) i ⟶
        tateProfinite C ((2 - i) + i))
    (hbsw : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (𝟙 (tateProfinite A (2 - i)))
              (ContinuousCohomology.tateProfiniteι (homRep A C) i (by omega) U) ≫ bsw =
          MonoidalCategory.tensorHom (tateProfiniteπ A (2 - i) (by omega) U)
              (𝟙 (groupCohomology
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) ≫
            ContinuousCohomology.profiniteLayerCup A (homRep A C) C
                ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C) (2 - i) i
                  (by omega) (by omega) U ≫
              ContinuousCohomology.tateProfiniteι C ((2 - i) + i) (by omega) U)
    (hdeg' : tateProfinite C ((2 - i) + i) = tateProfinite C 2)
    (x : ↥(tateProfinite (homRep A C) i)) (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing₂ A C fmC hCd i hi x y
      = ((-1 : ℤ) ^ (i * (2 - i)).natAbs) • invG C fmC hCd (ModuleCat.Hom.hom
          ((β_ (tateProfinite (homRep A C) i) (tateProfinite A (2 - i))).hom ≫ bsw ≫
            eqToHom hdeg') (x ⊗ₜ[ℤ] y)) := by
  classical
  have hp : (1 : ℤ) ≤ i := by omega
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  have hpj : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdegℤ : i + (2 - i) = 2 := by ring
  have hgc := ContinuousCohomology.profiniteCupSwapped_graded_comm (homRep A C) A C
      (groupCohomology.evalPairing A C) i (2 - i) hp hj hpj bsw hbsw
  -- Rewrite `dualityPairing₂` to `inv_G (profiniteCupSwapped … ≫ eqToHom)`.
  rw [dualityPairing₂_apply]
  -- Rewrite the whole-group swapped cup by graded commutativity, then push the
  -- sign through `ModuleCat.Hom.hom`/`LinearMap.comp` and past the additive `inv_G`.
  rw [hgc]
  have hcc1 : SMulCommClass ℤ ℤ ↥(tateProfinite C (i + (2 - i))) :=
    ⟨fun a b x => by rw [smul_smul, smul_smul, mul_comm]⟩
  have hcc2 : SMulCommClass ℤ ℤ ↥(tateProfinite C 2) :=
    ⟨fun a b x => by rw [smul_smul, smul_smul, mul_comm]⟩
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply]
  refine (map_intCast_smul
    ((invG C fmC hCd).comp (ModuleCat.Hom.hom
      (eqToHom (show tateProfinite C (i + (2 - i)) = tateProfinite C 2 by
        rw [hdegℤ]))).toAddMonoidHom) ℤ ℤ _ _).trans ?_
  rw [Int.cast_id]
  congr 1
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← ModuleCat.comp_apply,
    eqToHom_trans, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply]

/-! ### The swapped eval-cup witnesses -/

open MonoidalCategory in
/-- **Concrete swapped evaluation-cup pairing for a pos ladder column** at
degrees `(i, 2-i)`, `i ≥ 2` (`cupA`/`cupF`/`cupR` of the pos p-primary
verticals).

For any discrete corner module `M` the `Hom(-,C)`-side first factor `homRep M C`
sits in ordinary degree `i ≥ 1`, so the swapped wrapper
`exists_isProfiniteEvalCupPairingSwapped` (`1 ≤ i`, `2-i ≤ 0`) supplies the
swapped evaluation cup `Ĥⁱ(G,Hom(M,C)) ⊗ Ĥ²⁻ⁱ(G,M) ⟶ Ĥ²(G,C)` satisfying
`IsProfiniteEvalCupPairing` for `evalPairing M C`.  It is the `i ≥ 2` analog of
`exists_evalCup_ladderColumn`. -/
-- blueprint.tex dual:abstract (i) Step 2 (pos ladder-column swapped eval cup at (i, 2-i))
theorem exists_evalCup_ladderColumnPos (M C : Rep ℤ G) (i : ℤ) (hi : 2 ≤ i) :
    ∃ cup : tateProfinite (homRep M C) i ⊗ tateProfinite M (2 - i) ⟶
        tateProfinite C (i + (2 - i)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (homRep M C) M C
        (groupCohomology.evalPairing M C) i (2 - i) cup :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingSwapped (homRep M C) M C
    (groupCohomology.evalPairing M C) i (2 - i) (by omega) (by omega) (by omega)

open MonoidalCategory in
/-- **Concrete `cupHat` swapped evaluation-cup pairing of the pos δ-rung** at
degrees `(m+1, 2-(m+1))`, positive-first-factor regime.

The first factor `(groupCohomology.dualSC SA C).X₁ = Hom(A,C)` sits in ordinary degree
`m + 1 ≥ 1`; supplying `2 - (m+1) ≤ 0` puts the pair in the swapped orientation,
so `exists_isProfiniteEvalCupPairingSwapped` supplies the swapped evaluation cup
satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₃ C`.  It is the
pos analog of `exists_evalCup_deltaRungHat`; the degree hypotheses are supplied
by the caller (the pos δ-rung engine) since the pos regime recasts them to its
target degrees. -/
-- blueprint.tex dual:abstract (i) Step 2 (pos δ-rung swapped eval cup `cupHat`)
theorem exists_evalCup_deltaRungHatPos (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hp : 1 ≤ m + 1) (hq : 2 - (m + 1) ≤ 0) :
    ∃ cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗
        tateProfinite SA.X₃ (2 - (m + 1)) ⟶
        tateProfinite C ((m + 1) + (2 - (m + 1))),
      ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) cupHat :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingSwapped
    (groupCohomology.dualSC SA C).X₁ SA.X₃ C
    (groupCohomology.evalPairing SA.X₃ C) (m + 1) (2 - (m + 1)) hp hq (by omega)

open MonoidalCategory in
/-- **Concrete `cupAlpha` swapped evaluation-cup pairing of the pos δ-rung** at
degrees `(m, 2-m)`, positive-first-factor regime.

The first factor `(groupCohomology.dualSC SA C).X₃ = Hom(R,C)` sits in ordinary degree
`m ≥ 1`; supplying `2 - m ≤ 0` puts the pair in the swapped orientation, so
`exists_isProfiniteEvalCupPairingSwapped` supplies the swapped evaluation cup
satisfying `IsProfiniteEvalCupPairing` for `groupCohomology.evalPairing SA.X₁ C`.  It is the
pos analog of `exists_evalCup_deltaRungAlpha`; the degree hypotheses are supplied
by the caller. -/
-- blueprint.tex dual:abstract (i) Step 2 (pos δ-rung swapped eval cup `cupAlpha`)
theorem exists_evalCup_deltaRungAlphaPos (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m : ℤ) (hp : 1 ≤ m) (hq : 2 - m ≤ 0) :
    ∃ cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ (2 - m) ⟶
        tateProfinite C (m + (2 - m)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m (2 - m) cupAlpha :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairingSwapped
    (groupCohomology.dualSC SA C).X₃ SA.X₁ C
    (groupCohomology.evalPairing SA.X₁ C) m (2 - m) hp hq (by omega)

end TateCohomology
