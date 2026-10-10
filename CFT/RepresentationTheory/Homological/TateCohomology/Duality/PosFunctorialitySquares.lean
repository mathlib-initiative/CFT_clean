/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.EvalCupModuleCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairingSwappedBridge


/-!
# Part 10 (pos engine): the `i ≥ 2` functoriality naturality squares (ι/j rungs)

Task `dual-5-2-2-3-1-2` — the pos, `p`-restricted analogs of the `i ≤ 0` engine
lemmas `ClassFieldTheory.thetaFunctorialitySquare_iota`/`_j` (the
θ-vs-functoriality naturality squares of the ι- and j-rungs) that the p-primary
five-lemma square lemmas `ladderSquareIotaPos`/`ladderSquareJPos`
(`dual-5-2-2-3-2`) consume.

* **`profiniteEvalCupSwapped_functoriality`** — the swapped-orientation analog of
  `TateCohomology.profiniteEvalCup_functoriality`: cup functoriality of the swapped
  evaluation pairing along a coefficient map `h : X ⟶ Y`, for the pos bidegree
  (positive Hom-factor first, negative module-factor second).  Built from
  `ContinuousCohomology.profiniteCup_compat_naturality` in the braided orientation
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

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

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
naturality `groupCohomology.evalPairing_pre` conjugated by the braiding.

The swapped graded sign `(-1)^((p*q).natAbs)` is identical on the two verticals of
a functoriality rung, so it cancels and never appears in the conclusion (mirroring
the `U`-independence of the reflection sign; verified, not assumed). -/
-- blueprint.tex prop:profinite-cup-compat (ii) / dual:abstract (ii) Step 3
-- (swapped eval-cup functoriality)
theorem profiniteEvalCupSwapped_functoriality {X Y : Rep ℤ G} (C : Rep ℤ G) (h : X ⟶ Y)
    (p q : ℤ) (hp : 1 ≤ p) (hq : q ≤ 0) (hpq : 1 ≤ p + q)
    (cupX : tateProfinite (homRep X C) p ⊗ tateProfinite X q ⟶ tateProfinite C (p + q))
    (cupY : tateProfinite (homRep Y C) p ⊗ tateProfinite Y q ⟶ tateProfinite C (p + q))
    (hcupX : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep X C) X C
        (evalPairingHomRep X C) p q cupX)
    (hcupY : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep Y C) Y C
        (evalPairingHomRep Y C) p q cupY) :
    MonoidalCategory.tensorHom
          (tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) p)
          (𝟙 (tateProfinite X q)) ≫ cupX
      = MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) p))
          (tateProfiniteMap X Y h q) ≫ cupY := by
  -- Length (80 lines): necessary — pin both cups to the swapped cup (clause 2), rewrite them
  -- by graded commutativity, and prove the braided square `hcore` from two applications of
  -- `profiniteCup_compat_naturality` through the middle pairing `ψMid`. `hcore` is the only
  -- extractable block, but its three cup witnesses are produced here and it has no other
  -- consumer, so extraction would move lines, not remove them. The two pos functoriality
  -- squares that use this were deduplicated into `thetaGeTwoCts_functoriality`. Not circular.
  classical
  -- Notation for the two coefficient maps.
  set fHom := tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) p with hfHom
  set fmod := tateProfiniteMap X Y h q with hfmod
  -- Pin `cupX`/`cupY` to the swapped cups (clause 2 of the eval-cup predicate).
  have hcXeq := hcupX.2.1 hp hq hpq
  have hcYeq := hcupY.2.1 hp hq hpq
  -- Concrete braided witnesses (negative `q`-factor first, positive `p`-factor second).
  set ψX : X ⊗ homRep X C ⟶ C := (β_ X (homRep X C)).hom ≫ evalPairingHomRep X C with hψX
  set ψY : Y ⊗ homRep Y C ⟶ C := (β_ Y (homRep Y C)).hom ≫ evalPairingHomRep Y C with hψY
  set ψMid : X ⊗ homRep Y C ⟶ C :=
    MonoidalCategory.tensorHom h (𝟙 (homRep Y C)) ≫ ψY with hψMid
  obtain ⟨bswX, hbswX⟩ := ContinuousCohomology.exists_profiniteCupPairing
    (A := X) (B := homRep X C) C ψX q p hq hp (by omega)
  obtain ⟨bswY, hbswY⟩ := ContinuousCohomology.exists_profiniteCupPairing
    (A := Y) (B := homRep Y C) C ψY q p hq hp (by omega)
  obtain ⟨bswMid, hbswMid⟩ := ContinuousCohomology.exists_profiniteCupPairing
    (A := X) (B := homRep Y C) C ψMid q p hq hp (by omega)
  -- Rewrite the two swapped cups by graded commutativity into the signed braided form.
  have hgcX := ContinuousCohomology.profiniteCupSwapped_graded_comm (homRep X C) X C
      (evalPairingHomRep X C) p q hp hq hpq bswX hbswX
  have hgcY := ContinuousCohomology.profiniteCupSwapped_graded_comm (homRep Y C) Y C
      (evalPairingHomRep Y C) p q hp hq hpq bswY hbswY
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
    have hApp1 := ContinuousCohomology.profiniteCup_compat_naturality
      (A := X) (B := homRep Y C) C Y (homRep Y C) C ψMid ψY
      h (𝟙 (homRep Y C)) (𝟙 C) (by simp only [Category.comp_id, hψMid])
      q p hq hp (by omega) bswMid bswY hbswMid hbswY
    -- App 2: relate `bswMid` to `bswX` (`fA = 𝟙`, `fB = (Hom h)`, `evalPairing_pre`).
    -- Stated on `precompHomRep h C` (typed through `Rep.ihom`, i.e. `homRep`) rather than
    -- `(MonoidalClosed.pre h).app C` (typed through `CategoryTheory.ihom`), so the braiding
    -- objects agree syntactically and `braiding_naturality_assoc` rewrites with plain `rw`.
    have hcompat2 : MonoidalCategory.tensorHom (𝟙 X) (TateCohomology.precompHomRep h C) ≫ ψX
        = ψMid ≫ 𝟙 C := by
      simp only [Category.comp_id, hψX, hψMid, hψY]
      -- Push each braiding past the coefficient maps; the shared inner square is `evalPairing_pre`.
      rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
        TateCohomology.precompHomRep_eq_pre]
      congr 1
      exact (groupCohomology.evalPairing_pre C h).symm
    have hApp2 := ContinuousCohomology.profiniteCup_compat_naturality
      (A := X) (B := homRep Y C) C X (homRep X C) C ψMid ψX
      (𝟙 X) (TateCohomology.precompHomRep h C) (𝟙 C) hcompat2
      q p hq hp (by omega) bswMid bswX hbswMid hbswX
    simp only [tateProfiniteMap_id, Category.comp_id, TateCohomology.precompHomRep_eq_pre]
      at hApp1 hApp2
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
    ContinuousCohomology.IsProfiniteEvalCupPairing D M C φ p q
      (ContinuousCohomology.profiniteCupSwapped D M C φ p q hp hq hpq) :=
  ⟨fun hp' _ _ => absurd hp' (by omega), fun _ _ _ => rfl,
    fun _ hq' _ => absurd hq' (by omega)⟩

open MonoidalCategory in
/-- **Swapped θ-functoriality along a morphism `h : X ⟶ Y`** (`dual:abstract`(ii) Step 3 /
`prop:profinite-cup-compat`(ii)): the common content of the two pos functoriality squares
`ThetaResolutionVerticalsPos.thetaGeTwoFunctorialitySquare_iota` (`h = π`) and
`…_j` (`h = ρ`).  For `x ∈ Ĥⁱ(G, Hom(Y,C))` and `y` in the `p`-Sylow comap of
`Ĥ²⁻ⁱ(G,X)`, the adjoint pairing intertwines `h_*` with `(Hom h)_*`:

    θᵢ(Y)(x)(h_* y)  =  θᵢ(X)((Hom h)_* x)(y).

Reduced via the pos whole-group swapped-cup θ-bridge `thetaGeTwoCts_eq_invG_swappedCup` to
`profiniteEvalCupSwapped_functoriality`; the swapped graded sign cancels. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos functoriality squares, common content)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaGeTwoCts_functoriality {X Y : Rep ℤ G} [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (C : Rep ℤ G) (fmC : FormationModule C) (hCd : IsDiscrete C) (h : X ⟶ Y) (p : ℕ) (i : ℤ)
    (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgtX : Additive ↥(tateProfiniteProfiniteGrp X (2 - i) hj) ≃+ ↥(tateProfinite X (2 - i)))
    (hTgtπX : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp X (2 - i) hj)),
        (tateProfiniteπ X (2 - i) hj U) (eTgtX (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram X (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtY : Additive ↥(tateProfiniteProfiniteGrp Y (2 - i) hj) ≃+ ↥(tateProfinite Y (2 - i)))
    (hTgtπY : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp Y (2 - i) hj)),
        (tateProfiniteπ Y (2 - i) hj U) (eTgtY (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram Y (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep Y C) i)
    (y : ↥((abelianProfinitePSylow p ↥(tateProfinite X (2 - i))).comap eTgtX.toAddMonoidHom)) :
    thetaGeTwoCts Y C fmC hCd i hi hj eTgtY hTgtπY x
        (↑(pSylowComapCtsMap h p (2 - i) hj eTgtX hTgtπX eTgtY hTgtπY y))
      = thetaGeTwoCts X C fmC hCd i hi hj eTgtX hTgtπX
          ((tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) i).hom x)
          (↑y) := by
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  -- Carrier compatibility of the row map `h_*` (`eTgt_tateProfiniteProfiniteGrpMap`).
  have hcarrier : eTgtY (↑(pSylowComapCtsMap h p (2 - i) hj eTgtX hTgtπX eTgtY hTgtπY y))
      = tateProfiniteMap X Y h (2 - i) (eTgtX (↑y)) :=
    eTgt_tateProfiniteProfiniteGrpMap h (2 - i) hj eTgtX hTgtπX eTgtY hTgtπY (↑y)
  apply QModZd.equiv.injective
  rw [thetaGeTwoCts_eq_invG_swappedCup Y C fmC hCd i hi hj eTgtY hTgtπY hdeg x
        (↑(pSylowComapCtsMap h p (2 - i) hj eTgtX hTgtπX eTgtY hTgtπY y)),
      thetaGeTwoCts_eq_invG_swappedCup X C fmC hCd i hi hj eTgtX hTgtπX hdeg
        ((tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) i).hom x)
        (↑y)]
  -- Swapped-cup functoriality of the evaluation pairing along `h : X ⟶ Y`.
  have heng := profiniteEvalCupSwapped_functoriality (X := X) (Y := Y) C h i (2 - i)
    (by omega) (by omega) (by omega)
    (ContinuousCohomology.profiniteCupSwapped (homRep X C) X C (evalPairingHomRep X C) i (2 - i)
      (by omega) (by omega) (by omega))
    (ContinuousCohomology.profiniteCupSwapped (homRep Y C) Y C (evalPairingHomRep Y C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep X C) X C (evalPairingHomRep X C)
      i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep Y C) Y C (evalPairingHomRep Y C)
      i (2 - i)
      (by omega) (by omega) (by omega))
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((x ⊗ₜ[ℤ] eTgtX (↑y) :
        ↑(tateProfinite (homRep Y C) i ⊗ tateProfinite X (2 - i))))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, hcarrier]
  exact (congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq).symm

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
`ClassFieldTheory.thetaFunctorialitySquare_iota`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos ι-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaGeTwoFunctorialitySquare_iota
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p)) :
    ladderMapGpiPos V (ladderThetaAPos V x)
      = ladderThetaFPos V
          (primaryComponentMap
            (tateProfiniteMap (homRep A C) (homRep F C)
              ((MonoidalClosed.pre V.π).app C) i).hom.toAddMonoidHom p x) := by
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
  exact thetaGeTwoCts_functoriality C fmC hCd V.π p i hi hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA
    (↑x) y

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
`ClassFieldTheory.thetaFunctorialitySquare_j`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos j-rung functoriality square)
-- blueprint.tex prop:profinite-cup-compat (ii)
theorem thetaGeTwoFunctorialitySquare_j
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) i) p)) :
    ladderMapGrhoPos V (ladderThetaFPos V u)
      = ladderThetaRPos V
          (primaryComponentMap
            (tateProfiniteMap (homRep F C) (homRep R C)
              ((MonoidalClosed.pre V.ρ).app C) i).hom.toAddMonoidHom p u) := by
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
  exact thetaGeTwoCts_functoriality C fmC hCd V.ρ p i hi hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF
    (↑u) y

end ThetaResolutionVerticalsPos

end TateCohomology
