/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryLowerRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSeamBridge


/-!
# Part 10 (seam engine): the `i = 1` functoriality naturality squares (ι/j rungs)

Task `dual-5-3-1-1-3-1-2` — the seam (`i = 1`), `p`-restricted analog of the
`i ≤ 0` engine lemmas `ClassFieldTheory.thetaFunctorialitySquare_iota`/`_j`
(the θ-vs-functoriality naturality squares of the ι- and j-rungs) and its pos
sibling `dual-5-2-2-3-1-2` (`CFT/Duality/PosFunctorialitySquares.lean`).

## Seam subtlety

The five columns of the `i = 1` five-lemma ladder

```
 Θ⁰(F) → Θ⁰(R) → Θ¹(A) → Θ¹(F) → Θ¹(R)
```

straddle the seam `Ĥ⁰ → Ĥ¹`, so the *functoriality* (non-connecting) rungs live at
two regimes: the **degree-0 profinite `p`-Sylow node** (the `Θ⁰(F) → Θ⁰(R)` rung,
θ-verticals `thetaLeZeroPrimaryMap`, reduced via `thetaLeZeroCts_eq_invG_cup`) and
the **degree-1 discrete `primaryComponent` node** (the `Θ¹(A) → Θ¹(F)` and
`Θ¹(F) → Θ¹(R)` rungs, θ-verticals `thetaOnePrimaryMap`, reduced via the degree-1
cup θ-bridge `thetaOneCts_eq_invG_cup` of `dual-5-3-1-1-3-1-1`).

At the seam bidegree `(1, 1)` **both** the Hom-factor and the module-factor sit in
ordinary positive cohomology, so the cup engine is the ordinary **both-positive**
cup functoriality — not the negative-first `profiniteEvalCup_functoriality` (used
at the degree-0 node, where the orientation matches directly) nor the swapped-cup
`profiniteEvalCupSwapped_functoriality` (used at the degree-2 flank of the pos
regime).  This module supplies the both-positive engine and the two degree-1
θ-squares, consuming the both-positive profinite-cup naturality
`ContinuousCohomology.profiniteCup_compat_naturalityPos` (the both-positive twin of
`ContinuousCohomology.profiniteCup_compat_naturality`, living beside it in
`CFT/ProfiniteCup/Compat.lean`) as its shared functoriality API:

* **`profiniteEvalCupBothPos_functoriality`** — the both-positive analog of
  `TateCohomology.profiniteEvalCup_functoriality`: cup functoriality of the ordinary
  both-positive evaluation pairing along a coefficient map `h : X ⟶ Y`, built from
  `profiniteCup_compat_naturalityPos` through the middle evaluation pairing (two
  applications), with `groupCohomology.evalPairing_pre` providing the inner square;
* **`thetaOneFunctorialitySquare_iota`** / **`_j`** — the ι- and j-rung θ-vs
  functoriality naturality squares at the degree-1 discrete `primaryComponent`
  node, stated over `ThetaResolutionVerticalsOne`, reduced via the degree-1
  whole-group cup θ-bridge `thetaOneCts_eq_invG_cup` (`dual-5-3-1-1-3-1-1`) to
  `profiniteEvalCupBothPos_functoriality` in `H²(G,C)`.

The functoriality graded sign is identical on the two verticals of a rung, so it
cancels and never appears in the conclusion (there is in fact no graded sign at
all in the both-positive engine, since it is inherited levelwise from the ordinary
cup without a graded-commutativity step).

Faithful to `blueprint.tex` `prop:profinite-cup-compat`(ii) / `dual:abstract`(ii)
Step 3.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### The both-positive cup functoriality engine -/

open MonoidalCategory in
/-- **Functoriality of the ordinary both-positive profinite evaluation cup**
(`prop:profinite-cup-compat`(ii) / `dual:abstract`(ii) Step 3, seam bidegree).

The both-positive analog of `profiniteEvalCup_functoriality`: for a `G`-module map
`h : X ⟶ Y`, fixed target `C`, and both-positive bidegree `(p, q)` (positive
Hom-factor `p ≥ 1` first, positive module-factor `q ≥ 1` second), the contravariant
precomposition `(Hom h)_* = tateProfiniteMap … ((pre h).app C)` on the Hom-side and
the covariant `h_* = tateProfiniteMap X Y h q` on the module side intertwine the two
both-positive evaluation cups:

    ((Hom h)_* ⊗ 𝟙) ≫ cupX = (𝟙 ⊗ h_*) ≫ cupY   :   Hom(Y,C) ⊗ X → C.

This is the categorical form of the seam degree-1 (functoriality) squares of the
`dual-5-3-1-1` p-primary five-lemma ladder.  Each `cupX`/`cupY` satisfies
`IsProfiniteEvalCupPairing` at the both-positive bidegree, so clause 3 pins it to
the both-positive finite-layer descent; the identity is then two applications of
the both-positive profinite-cup naturality `profiniteCup_compat_naturalityPos`
through the **middle** evaluation pairing `mixed = (𝟙 ⊗ h) ≫ evalPairing Y C`, the
two functorial squares being (a) the definition of `mixed` and (b) the
evaluation-pairing naturality `groupCohomology.evalPairing_pre`.  Mirrors
`profiniteEvalCup_functoriality`, with the both-positive cup replacing the
negative-first cup; there is no graded sign in the both-positive regime. -/
-- blueprint.tex prop:profinite-cup-compat (ii) / dual:abstract (ii) Step 3
-- (both-positive eval-cup functoriality)
theorem profiniteEvalCupBothPos_functoriality {X Y : Rep ℤ G} (C : Rep ℤ G) (h : X ⟶ Y)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (cupX : tateProfinite (homRep X C) p ⊗ tateProfinite X q ⟶ tateProfinite C (p + q))
    (cupY : tateProfinite (homRep Y C) p ⊗ tateProfinite Y q ⟶ tateProfinite C (p + q))
    (hcupX : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep X C) X C
        (groupCohomology.evalPairing X C) p q cupX)
    (hcupY : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep Y C) Y C
        (groupCohomology.evalPairing Y C) p q cupY) :
    MonoidalCategory.tensorHom
          (tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) p)
          (𝟙 (tateProfinite X q)) ≫ cupX
      = MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) p))
          (tateProfiniteMap X Y h q) ≫ cupY := by
  classical
  set fA := (MonoidalClosed.pre h).app C with hfA
  -- The middle pairing `Hom(Y,C) ⊗ X → C`, defined as the first functorial leg.
  set mixed : (homRep Y C) ⊗ X ⟶ C :=
    MonoidalCategory.tensorHom (𝟙 (homRep Y C)) h ≫ groupCohomology.evalPairing Y C with hmixed
  obtain ⟨cupMid, hcupMid⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep Y C) X C mixed p q hp hq
  -- App 1: relate `cupMid` to `cupY` via `fA = 𝟙`, `fB = h` (definition of `mixed`).
  have hApp1 := ContinuousCohomology.profiniteCup_compat_naturalityPos
    (homRep Y C) X C (homRep Y C) Y C mixed (groupCohomology.evalPairing Y C)
    (𝟙 (homRep Y C)) h (𝟙 C) (by rw [Category.comp_id])
    p q hp hq cupMid cupY (hcupMid.2.2 hp hq) (hcupY.2.2 hp hq)
  -- App 2: relate `cupMid` to `cupX` via `fA = (Hom h)`, `fB = 𝟙` (`evalPairing_pre`).
  have hApp2 := ContinuousCohomology.profiniteCup_compat_naturalityPos
    (homRep Y C) X C (homRep X C) X C mixed (groupCohomology.evalPairing X C)
    fA (𝟙 X) (𝟙 C)
    (by rw [Category.comp_id, hmixed, hfA]; exact (groupCohomology.evalPairing_pre C h).symm)
    p q hp hq cupMid cupX (hcupMid.2.2 hp hq) (hcupX.2.2 hp hq)
  simp only [tateProfiniteMap_id, Category.comp_id] at hApp1 hApp2
  rw [hApp2]; exact hApp1.symm

/-! ### The two functoriality naturality squares over `ThetaResolutionVerticalsOne` -/

namespace ThetaResolutionVerticalsOne

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsOne C fmC hCd p A F R)

open MonoidalCategory in
/-- **ι-rung functoriality square of the seam p-primary five-lemma ladder**
(`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the non-connecting
rung between the `A`- and `F`-corners at the seam degree-1 discrete
`primaryComponent` node).

The middle vertical `θ(A)(p)` (`ladderThetaAOne`, the degree-1 restricted
`thetaOnePrimaryMap` of the `A`-corner) and the degree-1 outer vertical `θ(F)(p)`
(`thetaOnePrimaryMap F C fmC hCd p`, needing no incarnation) intertwine the
`Hom(-,C)`-side inflation `(Hom π)_* = tateProfiniteMap … ((pre π).app C)`
(restricted to the `p`-primary component) with the lower-row functoriality dual
`ladderMapGpiOnePrimaryDisc V.π 1 p` (the `ℚ/ℤ`-dual of `π_*` on the discrete
`primaryComponent` codomains):

    ladderMapGpiOnePrimaryDisc V.π 1 p ∘ θ(A)(p)  =  θ(F)(p) ∘ (Hom π)_*(p).

The content is both-positive cup functoriality of the profinite evaluation pairing
along `π` (`profiniteEvalCupBothPos_functoriality`), reduced to a cup identity in
`H²(G,C)` via the degree-1 whole-group cup θ-bridge `thetaOneCts_eq_invG_cup`
(`dual-5-3-1-1-3-1-1`).  The eval cups of `A` and `F` at `(1, 1)` are carried as
hypotheses exactly as in `prop:profinite-cup-compat`.  Seam analog of
`ClassFieldTheory.thetaFunctorialitySquare_iota`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam ι-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaOneFunctorialitySquare_iota
    (cupA : tateProfinite (homRep A C) 1 ⊗ tateProfinite A 1 ⟶ tateProfinite C (1 + 1))
    (cupF : tateProfinite (homRep F C) 1 ⊗ tateProfinite F 1 ⟶ tateProfinite C (1 + 1))
    (hcupA : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep A C) A C
        (groupCohomology.evalPairing A C) 1 1 cupA)
    (hcupF : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep F C) F C
        (groupCohomology.evalPairing F C) 1 1 cupF)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)) :
    ladderMapGpiOnePrimaryDisc V.π 1 p (thetaOnePrimaryMap A C fmC hCd p x)
      = thetaOnePrimaryMap F C fmC hCd p
          (primaryComponentMap
            (tateProfiniteMap (homRep A C) (homRep F C)
              ((MonoidalClosed.pre V.π).app C) 1).hom.toAddMonoidHom p x) := by
  have hdeg : tateProfinite C (1 + 1) = tateProfinite C 2 := by norm_num
  refine ContinuousAddMonoidHom.ext (fun y => ?_)
  rw [ladderMapGpiOnePrimaryDisc_apply]
  -- Both verticals unfold to `thetaOneCts` (via `thetaOnePrimaryMap_apply_apply`);
  -- coerce the `primaryComponentMap` restrictions to the underlying row maps.
  rw [thetaOnePrimaryMap_apply_apply, thetaOnePrimaryMap_apply_apply]
  apply QModZd.equiv.injective
  rw [thetaOneCts_eq_invG_cup A C fmC hCd cupA hcupA hdeg,
      thetaOneCts_eq_invG_cup F C fmC hCd cupF hcupF hdeg]
  -- Both-positive cup functoriality of the evaluation pairing along `π : F ⟶ A`.
  have heng := profiniteEvalCupBothPos_functoriality (X := F) (Y := A) C V.π 1 1
    (by norm_num) (by norm_num) cupF cupA hcupF hcupA
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((TateDisc.equiv (homRep A C) 1 (↑x)
        ⊗ₜ[ℤ] TateDisc.equiv F 1 (↑y) :
        ↑(tateProfinite (homRep A C) 1 ⊗ tateProfinite F 1)))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, TateDisc.equiv_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply]
  exact congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq.symm

open MonoidalCategory in
/-- **j-rung functoriality square of the seam p-primary five-lemma ladder**
(`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the non-connecting
rung between the `F`- and `R`-corners at the seam degree-1 discrete
`primaryComponent` node).

The degree-1 outer verticals `θ(F)(p)` and `θ(R)(p)` (`thetaOnePrimaryMap F/R C
fmC hCd p`, needing no incarnation) intertwine the `Hom(-,C)`-side inflation
`(Hom ρ)_* = tateProfiniteMap … ((pre ρ).app C)` (restricted to the `p`-primary
component) with the lower-row functoriality dual `ladderMapGrhoOnePrimaryDisc V.ρ 1
p` (the `ℚ/ℤ`-dual of `ρ_*` on the discrete `primaryComponent` codomains):

    ladderMapGrhoOnePrimaryDisc V.ρ 1 p ∘ θ(F)(p)  =  θ(R)(p) ∘ (Hom ρ)_*(p).

Same content as the ι-rung for `h = ρ`, reduced via the degree-1 whole-group cup
θ-bridge to `profiniteEvalCupBothPos_functoriality`; the eval cups of `F` and `R`
at `(1, 1)` are carried as hypotheses exactly.  Seam analog of
`ClassFieldTheory.thetaFunctorialitySquare_j`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam j-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaOneFunctorialitySquare_j
    (cupF : tateProfinite (homRep F C) 1 ⊗ tateProfinite F 1 ⟶ tateProfinite C (1 + 1))
    (cupR : tateProfinite (homRep R C) 1 ⊗ tateProfinite R 1 ⟶ tateProfinite C (1 + 1))
    (hcupF : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep F C) F C
        (groupCohomology.evalPairing F C) 1 1 cupF)
    (hcupR : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep R C) R C
        (groupCohomology.evalPairing R C) 1 1 cupR)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) 1) p)) :
    ladderMapGrhoOnePrimaryDisc V.ρ 1 p (thetaOnePrimaryMap F C fmC hCd p u)
      = thetaOnePrimaryMap R C fmC hCd p
          (primaryComponentMap
            (tateProfiniteMap (homRep F C) (homRep R C)
              ((MonoidalClosed.pre V.ρ).app C) 1).hom.toAddMonoidHom p u) := by
  have hdeg : tateProfinite C (1 + 1) = tateProfinite C 2 := by norm_num
  refine ContinuousAddMonoidHom.ext (fun y => ?_)
  rw [ladderMapGrhoOnePrimaryDisc_apply, thetaOnePrimaryMap_apply_apply,
    thetaOnePrimaryMap_apply_apply]
  apply QModZd.equiv.injective
  rw [thetaOneCts_eq_invG_cup F C fmC hCd cupF hcupF hdeg,
      thetaOneCts_eq_invG_cup R C fmC hCd cupR hcupR hdeg]
  have heng := profiniteEvalCupBothPos_functoriality (X := R) (Y := F) C V.ρ 1 1
    (by norm_num) (by norm_num) cupR cupF hcupR hcupF
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((TateDisc.equiv (homRep F C) 1 (↑u)
        ⊗ₜ[ℤ] TateDisc.equiv R 1 (↑y) :
        ↑(tateProfinite (homRep F C) 1 ⊗ tateProfinite R 1)))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, TateDisc.equiv_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply]
  exact congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq.symm

end ThetaResolutionVerticalsOne

end TateCohomology
