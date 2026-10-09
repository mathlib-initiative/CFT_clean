/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityPosPrimary
import CFT.Duality.TopologicalPairingSwappedBridge

/-!
# Part 10 (pos engine): the `i ≥ 2` functoriality naturality squares (ι/j rungs)

Task `dual-5-2-2-3-1-2` — the pos, `p`-restricted analogs of the `i ≤ 0` engine
lemmas `CFT.ClassFormations.thetaFunctorialitySquare_iota`/`_j` (the
θ-vs-functoriality naturality squares of the ι- and j-rungs) that the p-primary
five-lemma square lemmas `ladderSquareIotaPos`/`ladderSquareJPos`
(`dual-5-2-2-3-2`) consume.

* **`profiniteEvalCupSwapped_functoriality`** — the swapped-orientation analog of
  `CFT.Duality.profiniteEvalCup_functoriality`: cup functoriality of the swapped
  evaluation pairing along a coefficient map `h : X ⟶ Y`, for the pos bidegree
  (positive Hom-factor first, negative module-factor second).  Built from
  `CFT.ProfiniteCup.profiniteCup_compat_naturality` in the braided orientation
  (two applications through the swapped middle pairing), reconciled to the swapped
  cup via `profiniteCupSwapped_graded_comm`.  The swapped graded sign
  `(-1)^((p*q).natAbs)` is the *same* on both verticals of a functoriality rung, so
  it cancels — hence it does not appear in the conclusion.

* **`thetaGeTwoFunctorialitySquare_iota`** / **`_j`** — the ι- and j-rung θ-vs
  functoriality naturality squares, stated over `ThetaResolutionVerticalsPos` and
  the `p`-Sylow comap codomains, reduced via the pos whole-group swapped-cup
  θ-bridge (`dual-5-2-2-3-1-1`) to `profiniteEvalCupSwapped_functoriality` in
  `H²(G,C)`.

Faithful to `blueprint.tex` `dual:abstract`(ii) / `dual:ii-content` Step 3 and
`prop:profinite-cup-compat`(ii).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CFT.ClassFormations
  CFT.ProfiniteCohomology
open scoped TensorProduct

namespace CFT.Duality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### The swapped-orientation cup functoriality engine -/

open MonoidalCategory in
/-- **Functoriality of the swapped profinite evaluation cup** (pos bidegree,
`prop:profinite-cup-compat`(ii) / `dual:abstract`(ii) Step 3).

The swapped-orientation analog of `profiniteEvalCup_functoriality`: for a
`G`-module map `h : X ⟶ Y`, fixed target `C`, and pos bidegree `(p, q)` (positive
Hom-factor `p ≥ 1` first, negative module-factor `q ≤ 0` second, `p + q ≥ 1`), the
contravariant precomposition `(Hom h)_* = tateProfiniteMap … ((pre h).app C)` on
the Hom-side and the covariant `h_* = tateProfiniteMap X Y h q` on the module side
intertwine the two swapped evaluation cups:

    ((Hom h)_* ⊗ 𝟙) ≫ cupX = (𝟙 ⊗ h_*) ≫ cupY   :   Hom(Y,C) ⊗ X → C.

This is the categorical form of the pos (functoriality) squares of the
`dual-5-2-2` p-primary five-lemma ladder.  Each `cupX`/`cupY` satisfies
`IsProfiniteEvalCupPairing` at the pos bidegree, so clause 2 pins it to the
swapped cup `profiniteCupSwapped`; `profiniteCupSwapped_graded_comm` rewrites both
into the braided orientation, where the identity is two applications of the
braided profinite-cup naturality `profiniteCup_compat_naturality` through the
swapped middle pairing `mixed = (h ⊗ 𝟙) ≫ (β).hom ≫ evalPairing Y C`.  The two
functorial squares are (a) the definition of `mixed` and (b) the evaluation-pairing
naturality `Cup.evalPairing_pre` conjugated by the braiding.

The swapped graded sign `(-1)^((p*q).natAbs)` is identical on the two verticals of
a functoriality rung, so it cancels and never appears in the conclusion (mirroring
the `U`-independence of the reflection sign; verified, not assumed). -/
-- blueprint.tex prop:profinite-cup-compat (ii) / dual:abstract (ii) Step 3
-- (swapped eval-cup functoriality)
theorem profiniteEvalCupSwapped_functoriality {X Y : Rep ℤ G} (C : Rep ℤ G) (h : X ⟶ Y)
    (p q : ℤ) (hp : 1 ≤ p) (hq : q ≤ 0) (hpq : 1 ≤ p + q)
    (cupX : tateProfinite (homRep X C) p ⊗ tateProfinite X q ⟶ tateProfinite C (p + q))
    (cupY : tateProfinite (homRep Y C) p ⊗ tateProfinite Y q ⟶ tateProfinite C (p + q))
    (hcupX : CFT.ProfiniteCup.IsProfiniteEvalCupPairing (homRep X C) X C
        (evalPairing X C) p q cupX)
    (hcupY : CFT.ProfiniteCup.IsProfiniteEvalCupPairing (homRep Y C) Y C
        (evalPairing Y C) p q cupY) :
    MonoidalCategory.tensorHom
          (tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) p)
          (𝟙 (tateProfinite X q)) ≫ cupX
      = MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) p))
          (tateProfiniteMap X Y h q) ≫ cupY := by
  classical
  -- Notation for the two coefficient maps.
  set fHom := tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) p with hfHom
  set fmod := tateProfiniteMap X Y h q with hfmod
  -- Pin `cupX`/`cupY` to the swapped cups (clause 2 of the eval-cup predicate).
  have hcXeq := hcupX.2.1 hp hq hpq
  have hcYeq := hcupY.2.1 hp hq hpq
  -- Concrete braided witnesses (negative `q`-factor first, positive `p`-factor second).
  set ψX : X ⊗ homRep X C ⟶ C := (β_ X (homRep X C)).hom ≫ evalPairing X C with hψX
  set ψY : Y ⊗ homRep Y C ⟶ C := (β_ Y (homRep Y C)).hom ≫ evalPairing Y C with hψY
  set ψMid : X ⊗ homRep Y C ⟶ C :=
    MonoidalCategory.tensorHom h (𝟙 (homRep Y C)) ≫ ψY with hψMid
  obtain ⟨bswX, hbswX⟩ := CFT.ProfiniteCup.exists_profiniteCupPairing
    (A := X) (B := homRep X C) C ψX q p hq hp (by omega)
  obtain ⟨bswY, hbswY⟩ := CFT.ProfiniteCup.exists_profiniteCupPairing
    (A := Y) (B := homRep Y C) C ψY q p hq hp (by omega)
  obtain ⟨bswMid, hbswMid⟩ := CFT.ProfiniteCup.exists_profiniteCupPairing
    (A := X) (B := homRep Y C) C ψMid q p hq hp (by omega)
  -- Rewrite the two swapped cups by graded commutativity into the signed braided form.
  have hgcX := CFT.ProfiniteCup.profiniteCupSwapped_graded_comm (homRep X C) X C
      (evalPairing X C) p q hp hq hpq bswX hbswX
  have hgcY := CFT.ProfiniteCup.profiniteCupSwapped_graded_comm (homRep Y C) Y C
      (evalPairing Y C) p q hp hq hpq bswY hbswY
  -- The braided naturality square underlying both verticals (the leading graded scalar
  -- `(-1)^((p*q).natAbs)` and the trailing degree cast are identical on the two sides).
  have hdeg' : tateProfinite C (q + p) = tateProfinite C (p + q) := by
    rw [show (q + p : ℤ) = p + q from by ring]
  have hcore :
      MonoidalCategory.tensorHom fHom (𝟙 (tateProfinite X q))
          ≫ (β_ (tateProfinite (homRep X C) p) (tateProfinite X q)).hom ≫ bswX
            ≫ eqToHom hdeg'
        = MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) p)) fmod
          ≫ (β_ (tateProfinite (homRep Y C) p) (tateProfinite Y q)).hom ≫ bswY
            ≫ eqToHom hdeg' := by
    -- App 1: relate `bswMid` to `bswY` (`fA = h`, `fB = 𝟙`, definition of `ψMid`).
    have hApp1 := CFT.ProfiniteCup.profiniteCup_compat_naturality
      (A := X) (B := homRep Y C) C Y (homRep Y C) C ψMid ψY
      h (𝟙 (homRep Y C)) (𝟙 C) (by simp only [Category.comp_id, hψMid])
      q p hq hp (by omega) bswMid bswY hbswMid hbswY
    -- App 2: relate `bswMid` to `bswX` (`fA = 𝟙`, `fB = (Hom h)`, `evalPairing_pre`).
    have hcompat2 : MonoidalCategory.tensorHom (𝟙 X) ((MonoidalClosed.pre h).app C) ≫ ψX
        = ψMid ≫ 𝟙 C := by
      simp only [Category.comp_id, hψX, hψMid, hψY]
      -- Push each braiding past the coefficient maps; the shared inner square is `evalPairing_pre`.
      conv_lhs => erw [BraidedCategory.braiding_naturality_assoc]
      conv_rhs => erw [BraidedCategory.braiding_naturality_assoc]
      congr 1
      exact (CFT.Cup.evalPairing_pre C h).symm
    have hApp2 := CFT.ProfiniteCup.profiniteCup_compat_naturality
      (A := X) (B := homRep Y C) C X (homRep X C) C ψMid ψX
      (𝟙 X) ((MonoidalClosed.pre h).app C) (𝟙 C) hcompat2
      q p hq hp (by omega) bswMid bswX hbswMid hbswX
    simp only [tateProfiniteMap_id, Category.comp_id] at hApp1 hApp2
    -- Reduce the braided naturality square via the two applications.
    have hkey : MonoidalCategory.tensorHom (𝟙 (tateProfinite X q)) fHom ≫ bswX
        = MonoidalCategory.tensorHom fmod (𝟙 (tateProfinite (homRep Y C) p)) ≫ bswY := by
      rw [hfHom, hApp2, hfmod, hApp1]
    -- Bring both sides to the common leading braiding `β_ (TP(HomYC) p) (TP X q)`.
    rw [reassoc_of% (show MonoidalCategory.tensorHom fHom (𝟙 (tateProfinite X q))
          ≫ (β_ (tateProfinite (homRep X C) p) (tateProfinite X q)).hom
        = (β_ (tateProfinite (homRep Y C) p) (tateProfinite X q)).hom
            ≫ MonoidalCategory.tensorHom (𝟙 (tateProfinite X q)) fHom from
        BraidedCategory.braiding_naturality fHom (𝟙 (tateProfinite X q)))]
    rw [reassoc_of% (show MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) p)) fmod
          ≫ (β_ (tateProfinite (homRep Y C) p) (tateProfinite Y q)).hom
        = (β_ (tateProfinite (homRep Y C) p) (tateProfinite X q)).hom
            ≫ MonoidalCategory.tensorHom fmod (𝟙 (tateProfinite (homRep Y C) p)) from
        BraidedCategory.braiding_naturality (𝟙 (tateProfinite (homRep Y C) p)) fmod)]
    rw [reassoc_of% hkey]
  -- Both verticals are the same signed, degree-cast braided composite; reduce to `hcore`
  -- element-wise (the graded scalar lives in `ModuleCat.instSMulHom`, so we pull it out
  -- through `.hom` rather than a syntactic smul-comp rewrite).
  rw [hcXeq, hgcX, hcYeq, hgcY]
  ext z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.smul_apply,
    LinearMap.comp_apply]
  have hc := congrArg (fun t => ModuleCat.Hom.hom t z) hcore
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact congrArg _ hc

/-- The explicit swapped profinite cup `profiniteCupSwapped` satisfies the pos
evaluation-cup predicate `IsProfiniteEvalCupPairing` (only clause 2 is
non-vacuous, and it holds by `rfl`).  Concrete-witness form of
`exists_isProfiniteEvalCupPairingSwapped`, needed so the `θ`-bridge cup and the
functoriality-engine cup are the *same* term. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (swapped eval-cup predicate for the explicit cup)
theorem isProfiniteEvalCupPairing_profiniteCupSwapped (D M C : Rep ℤ G) (φ : D ⊗ M ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : q ≤ 0) (hpq : 1 ≤ p + q) :
    CFT.ProfiniteCup.IsProfiniteEvalCupPairing D M C φ p q
      (CFT.ProfiniteCup.profiniteCupSwapped D M C φ p q hp hq hpq) :=
  ⟨fun hp' _ _ => absurd hp' (by omega), fun _ _ _ => rfl,
    fun _ hq' _ => absurd hq' (by omega)⟩

/-! ### The two functoriality naturality squares over `ThetaResolutionVerticalsPos` -/

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

open MonoidalCategory in
/-- **ι-rung functoriality square of the pos p-primary five-lemma ladder**
(`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the non-connecting
rung between the `A`- and `F`-corners, `i ≥ 2`).

The middle vertical `θ(A)(p)` (`ladderThetaAPos`, the restricted
`thetaGeTwoPrimaryMap` of the `A`-corner) and the upper outer vertical `θ(F)(p)`
(`ladderThetaFPos`) intertwine the `Hom(-,C)`-side inflation
`(Hom π)_* = tateProfiniteMap … ((pre π).app C)` (restricted to the `p`-primary
component) with the lower-row functoriality dual `ladderMapGpiPos` (the `ℚ/ℤ`-dual
of `π_*` on the `p`-Sylow comap codomains):

    ladderMapGpiPos ∘ θ(A)(p)  =  θ(F)(p) ∘ (Hom π)_*(p).

The content is swapped-cup functoriality of the profinite evaluation pairing along
`π` (`profiniteEvalCupSwapped_functoriality`), reduced to a swapped-cup identity in
`H²(G,C)` via the pos whole-group swapped-cup θ-bridge
`thetaGeTwoCts_eq_invG_swappedCup` (`dual-5-2-2-3-1-1`).  The swapped graded sign
`(-1)^((i*(2-i)).natAbs)` is identical on the two verticals of the rung, so it
cancels and does not appear.  Pos analog of
`CFT.ClassFormations.thetaFunctorialitySquare_iota`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos ι-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaGeTwoFunctorialitySquare_iota
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p)) :
    ladderMapGpiPos V (ladderThetaAPos V x)
      = ladderThetaFPos V
          (primaryComponentMap
            (tateProfiniteMap (homRep A C) (homRep F C)
              ((MonoidalClosed.pre V.π).app C) i).hom.toAddMonoidHom p x) := by
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  refine ContinuousAddMonoidHom.ext (fun y => ?_)
  -- Both verticals evaluate to `thetaGeTwoCts` (`thetaGeTwoPrimaryMap_apply_apply`); the lower
  -- row map `ladderMapGpiPos` is Mathlib's `compLeft`, which has no evaluation lemma.
  rw [ladderThetaFPos, thetaGeTwoPrimaryMap_apply_apply]
  change thetaGeTwoPrimaryMap A C fmC hCd p i hi hj V.eTgtA V.hTgtπA x
      (pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA y) = _
  rw [thetaGeTwoPrimaryMap_apply_apply]
  change thetaGeTwoCts A C fmC hCd i hi hj V.eTgtA V.hTgtπA (↑x)
        (↑(pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA y))
      = thetaGeTwoCts F C fmC hCd i hi hj V.eTgtF V.hTgtπF
          ((tateProfiniteMap (homRep A C) (homRep F C)
              ((MonoidalClosed.pre V.π).app C) i).hom (x.val)) (↑y)
  -- Carrier compatibility of the A-side row map `π_*` (`eTgt_tateProfiniteProfiniteGrpMap`).
  have hcarrier : V.eTgtA (↑(pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF
        V.eTgtA V.hTgtπA y))
      = tateProfiniteMap F A V.π (2 - i) (V.eTgtF (↑y)) :=
    eTgt_tateProfiniteProfiniteGrpMap V.π (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA (↑y)
  apply QModZd.equiv.injective
  rw [thetaGeTwoCts_eq_invG_swappedCup A C fmC hCd i hi hj V.eTgtA V.hTgtπA hdeg (↑x)
        (↑(pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA y)),
      thetaGeTwoCts_eq_invG_swappedCup F C fmC hCd i hi hj V.eTgtF V.hTgtπF hdeg
        ((tateProfiniteMap (homRep A C) (homRep F C)
          ((MonoidalClosed.pre V.π).app C) i).hom (x.val)) (↑y)]
  -- Swapped-cup functoriality of the evaluation pairing along `π : F ⟶ A`.
  have heng := profiniteEvalCupSwapped_functoriality (X := F) (Y := A) C V.π i (2 - i)
    (by omega) (by omega) (by omega)
    (CFT.ProfiniteCup.profiniteCupSwapped (homRep F C) F C (evalPairing F C) i (2 - i)
      (by omega) (by omega) (by omega))
    (CFT.ProfiniteCup.profiniteCupSwapped (homRep A C) A C (evalPairing A C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep F C) F C (evalPairing F C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep A C) A C (evalPairing A C) i (2 - i)
      (by omega) (by omega) (by omega))
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((x.val ⊗ₜ[ℤ] V.eTgtF (↑y) :
        ↑(tateProfinite (homRep A C) i ⊗ tateProfinite F (2 - i))))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, hcarrier]
  exact (congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq).symm

open MonoidalCategory in
/-- **j-rung functoriality square of the pos p-primary five-lemma ladder**
(`dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(ii); the non-connecting
rung between the `F`- and `R`-corners, `i ≥ 2`).

The upper outer vertical `θ(F)(p)` (`ladderThetaFPos`) and the lower outer
vertical `θ(R)(p)` (`ladderThetaRPos`) intertwine the `Hom(-,C)`-side inflation
`(Hom ρ)_* = tateProfiniteMap … ((pre ρ).app C)` (restricted to the `p`-primary
component) with the lower-row functoriality dual `ladderMapGrhoPos` (the
`ℚ/ℤ`-dual of `ρ_*` on the `p`-Sylow comap codomains):

    ladderMapGrhoPos ∘ θ(F)(p)  =  θ(R)(p) ∘ (Hom ρ)_*(p).

Same content as the ι-rung for `h = ρ`, reduced via the pos whole-group
swapped-cup θ-bridge to `profiniteEvalCupSwapped_functoriality`; the swapped graded
sign cancels between the two verticals.  Pos analog of
`CFT.ClassFormations.thetaFunctorialitySquare_j`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos j-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaGeTwoFunctorialitySquare_j
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) i) p)) :
    ladderMapGrhoPos V (ladderThetaFPos V u)
      = ladderThetaRPos V
          (primaryComponentMap
            (tateProfiniteMap (homRep F C) (homRep R C)
              ((MonoidalClosed.pre V.ρ).app C) i).hom.toAddMonoidHom p u) := by
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  refine ContinuousAddMonoidHom.ext (fun y => ?_)
  rw [ladderThetaRPos, thetaGeTwoPrimaryMap_apply_apply]
  change thetaGeTwoPrimaryMap F C fmC hCd p i hi hj V.eTgtF V.hTgtπF u
      (pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF y) = _
  rw [thetaGeTwoPrimaryMap_apply_apply]
  change thetaGeTwoCts F C fmC hCd i hi hj V.eTgtF V.hTgtπF (↑u)
        (↑(pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF y))
      = thetaGeTwoCts R C fmC hCd i hi hj V.eTgtR V.hTgtπR
          ((tateProfiniteMap (homRep F C) (homRep R C)
              ((MonoidalClosed.pre V.ρ).app C) i).hom (u.val)) (↑y)
  have hcarrier : V.eTgtF (↑(pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR
        V.eTgtF V.hTgtπF y))
      = tateProfiniteMap R F V.ρ (2 - i) (V.eTgtR (↑y)) :=
    eTgt_tateProfiniteProfiniteGrpMap V.ρ (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF (↑y)
  apply QModZd.equiv.injective
  rw [thetaGeTwoCts_eq_invG_swappedCup F C fmC hCd i hi hj V.eTgtF V.hTgtπF hdeg (↑u)
        (↑(pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF y)),
      thetaGeTwoCts_eq_invG_swappedCup R C fmC hCd i hi hj V.eTgtR V.hTgtπR hdeg
        ((tateProfiniteMap (homRep F C) (homRep R C)
          ((MonoidalClosed.pre V.ρ).app C) i).hom (u.val)) (↑y)]
  have heng := profiniteEvalCupSwapped_functoriality (X := R) (Y := F) C V.ρ i (2 - i)
    (by omega) (by omega) (by omega)
    (CFT.ProfiniteCup.profiniteCupSwapped (homRep R C) R C (evalPairing R C) i (2 - i)
      (by omega) (by omega) (by omega))
    (CFT.ProfiniteCup.profiniteCupSwapped (homRep F C) F C (evalPairing F C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep R C) R C (evalPairing R C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep F C) F C (evalPairing F C) i (2 - i)
      (by omega) (by omega) (by omega))
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((u.val ⊗ₜ[ℤ] V.eTgtR (↑y) :
        ↑(tateProfinite (homRep F C) i ⊗ tateProfinite R (2 - i))))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, hcarrier]
  exact (congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq).symm

end ThetaResolutionVerticalsPos

end CFT.Duality
