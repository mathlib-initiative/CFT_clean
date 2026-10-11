/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PosFunctorialitySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.EvalCupModuleCompatPosSwapped

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPPartIsoDisc

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionPPartIsoProf


/-!
# Part 10: the `A ⧸ T_{p'}` reduction capstone for `θᵢ(p)`, `i ≥ 2`

Task `dual-5-2-2-4-5-2` — the positive-degree (`i ≥ 2`) analog of the nonpos
capstone `dual-5-1-2-4-3`, and the terminal child of `dual-5-2-2-4-5`.  It
delivers the reduction lemma that lets the general finitely generated `A` be
replaced by the `p`-power-torsion quotient `A ⧸ T_{p'}` when proving bijectivity of
the restricted `p`-primary adjoint pairing map `θᵢ(p)` (blueprint `dual:ii-content`
Step 3, opening move).

## Main declaration (namespace `TateCohomology`)

* `TateCohomology.thetaGeTwoPrimaryMap_bijective_of_quotient` — for a prime `p` and
  `i ≥ 2`, bijectivity of `thetaGeTwoPrimaryMap A` follows from bijectivity of
  `thetaGeTwoPrimaryMap (A ⧸ T_{p'})`.  The two are identified by the commuting
  square

      compLeft QModZd φ ∘ θᵢ(p)_{A/T'}  =  θᵢ(p)_A ∘ coeffPPrimaryIsoDisc

  whose source vertical is the coefficient-side `p`-primary iso
  `coeffPPrimaryIsoDisc` (discrete regime `i ≥ 1`, via `q*`) and whose target
  vertical is the Pontryagin dual `compLeft QModZd φ` of the `A`-side continuous
  restricted functoriality map `φ = pSylowComapCtsMap (quotientMap …)` (whose
  underlying map on `p`-Sylow parts is `aSidePPrimaryIsoProf`, profinite regime
  `2 - i ≤ 0`, via `q_*`).  Bijectivity transfers because both flanking maps are
  additive isos.

## Reuse

* The commuting square is inherited pointwise from the pos `θ`-level pairing
  compatibility square `TateCohomology.thetaGeTwoCts_qStar_compat`
  (`CFT/Duality/EvalCupModuleCompatPosSwapped.lean`, `dual-5-2-2-4-5-1`), exactly
  as `thetaGeTwoFunctorialitySquare_iota` (`CFT/Duality/PosFunctorialitySquares.lean`)
  reduces the resolution-corner square to `profiniteEvalCupSwapped_functoriality`.
* Source vertical: `coeffPPrimaryIsoDisc` (`CFT/Duality/HomRepPPartIsoDisc.lean`),
  whose carrier is `primaryComponentMap (tateProfiniteMap (qStar …) i)`
  (`primaryComponentMap_coe`).
* Target vertical: `ContinuousAddMonoidHom.compLeft QModZd φ` with
  `φ = pSylowComapCtsMap (quotientMap p hp A) p (2-i) hj …`
  (`CFT/Duality/GeneralBijectivityPosPrimary.lean`); its bijectivity is the
  Pontryagin dual of the `A`-side `p`-primary iso `aSidePPrimaryIsoProf`
  (`CFT/Duality/PrimeToPTorsionPPartIsoProf.lean`) and is factored out as
  `thetaGeTwoPrimaryTargetDual_bijective` (proof deferred to `dual-5-2-2-4-5-2-1`).

Faithful to `blueprint.tex` `dual:ii-content` Step 3 (opening move) at pos degrees.
Fully general in `A` (no torsion hypothesis) — this is the device that lets the
general-`A` theorem be proved via the `p`-power-torsion `A ⧸ T_{p'}` case.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Pontryagin duals of compact-to-Hausdorff bijections are bijective.**  A continuous
additive bijection `φ` from a compact group onto a Hausdorff one is a homeomorphism, so
`compLeft E φ` has the two-sided inverse `compLeft E φ.symm` (`compLeft` is a functor).
Extracted from `thetaGeTwoPrimaryTargetDual_bijective`. -/
theorem compLeft_bijective_of_bijective {X Y E : Type*} [AddCommGroup X] [TopologicalSpace X]
    [CompactSpace X] [AddCommGroup Y] [TopologicalSpace Y] [T2Space Y]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (φ : X →ₜ+ Y) (hφ : Function.Bijective φ) :
    Function.Bijective (ContinuousAddMonoidHom.compLeft E φ) := by
  let homeo : X ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) φ.continuous_toFun
  let φₑ : X ≃ₜ+ Y := ContinuousAddEquiv.mk' homeo (fun a b => map_add φ a b)
  let ψ : Y →ₜ+ X := ContinuousAddMonoidHom.toContinuousAddMonoidHom φₑ.symm
  refine Function.bijective_iff_has_inverse.mpr
    ⟨ContinuousAddMonoidHom.compLeft E ψ, fun g => ?_, fun h => ?_⟩
  · ext y
    exact congrArg g (φₑ.apply_symm_apply y)
  · ext x
    exact congrArg h (φₑ.symm_apply_apply x)

-- Long proof (≈50 lines, a third comments): necessary — restrict `eTgt`/`eTgt'` to the `p`-Sylow
-- comap subgroups and prove the carrier square against `aSidePSylowQMap` before dualising. The
-- Pontryagin-dual step was the extractable part and is now `compLeft_bijective_of_bijective`
-- (≈25 lines out). Direct, not circular.
/-- **Bijectivity of the target-side Pontryagin dual `compLeft QModZd φ`**
(`dual:ii-content` Step 3, `A`-side leg).  The `A`-side continuous restricted
functoriality map `φ = pSylowComapCtsMap (quotientMap p hp A) …` on the `p`-Sylow
comap subgroups underlies, through the projection-compatible incarnations
`eTgt`/`eTgt'` (`eTgt_tateProfiniteProfiniteGrpMap`), the `A`-side `p`-primary iso
`aSidePPrimaryIsoProf` (`CFT/Duality/PrimeToPTorsionPPartIsoProf.lean`), hence is a
continuous additive bijection between the two compact Hausdorff comap subgroups
(`compactSpace_tateProfinitePSylowComap`), i.e. a `≃ₜ+`; its `ℚ/ℤ`-Pontryagin dual
`compLeft QModZd φ` is therefore an additive bijection (two-sided inverse
`compLeft QModZd φ.symm`, `compLeft` a functor).  Proof deferred to
`dual-5-2-2-4-5-2-1`. -/
-- blueprint.tex dual:ii-content Step 3 (Pontryagin dual of the A-side p-primary iso, i ≥ 2)
theorem thetaGeTwoPrimaryTargetDual_bijective (A : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (p : ℕ) (hp : p.Prime) (i : ℤ) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt' : Additive ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)
        ≃+ ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) (2 - i)))
    (hTgtπ' : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)),
        (tateProfiniteπ (quotientByPrimeToPTorsion p hp A) (2 - i) hj U)
            (eTgt' (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram (quotientByPrimeToPTorsion p hp A) (2 - i) hj
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Bijective
      (ContinuousAddMonoidHom.compLeft QModZd
        (pSylowComapCtsMap (quotientMap p hp A) p (2 - i) hj eTgt hTgtπ eTgt' hTgtπ')) := by
  classical
  -- `[Module.Finite ℤ A.V]` (the `A.hV2`-pinned `.V` form the `p`-Sylow `q`-map lemmas
  -- expect), obtained from the ambient `[Module.Finite ℤ A]` via `homRep_finite_hV2`.
  have hAfin := homRep_finite_hV2 A
  set N := quotientByPrimeToPTorsion p hp A with hN
  -- The two `p`-Sylow comap subgroups (domain/codomain of `φ`).
  set X := (abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom
    with hX
  set Y := (abelianProfinitePSylow p ↥(tateProfinite N (2 - i))).comap eTgt'.toAddMonoidHom
    with hY
  -- `φ` (set last so no later `set` renames it).
  set φ := pSylowComapCtsMap (quotientMap p hp A) p (2 - i) hj eTgt hTgtπ eTgt' hTgtπ' with hφ
  -- Restrict the incarnation equivs `eTgt`/`eTgt'` to `AddEquiv`s between the comap
  -- subgroups and the discrete `p`-Sylow parts (`comap_abelianProfinitePSylow_addEquiv`).
  let gX : ↥X ≃ ↥(abelianProfinitePSylow p ↥(tateProfinite A (2 - i))) :=
    eTgt.toEquiv.subtypeEquiv (fun a => by
      rw [hX, AddSubgroup.mem_comap]; exact Iff.rfl)
  let gY : ↥Y ≃ ↥(abelianProfinitePSylow p ↥(tateProfinite N (2 - i))) :=
    eTgt'.toEquiv.subtypeEquiv (fun a => by
      rw [hY, AddSubgroup.mem_comap]; exact Iff.rfl)
  -- Compatibility square: through `gX`/`gY` and `eTgt_tateProfiniteProfiniteGrpMap`,
  -- the underlying map of `φ` is `aSidePSylowQMap` (the `A`-side `p`-primary `q_*`).
  have hcompat : ∀ x : ↥X,
      aSidePSylowQMap p hp A (2 - i) (gX x) = gY (φ x) := by
    intro x
    apply Subtype.ext
    -- `↑(gX x) = eTgt ↑x`, `↑(gY (φ x)) = eTgt' ↑(φ x)`, and `↑(φ x)` is
    -- `ofMul (tateProfiniteProfiniteGrpMap … (toMul ↑x))` (φ's `codRestrict`); the carrier
    -- compatibility `eTgt_tateProfiniteProfiniteGrpMap` then closes the value equality.
    have h := eTgt_tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2 - i) hj
      eTgt hTgtπ eTgt' hTgtπ' (x : _)
    have hgXv : ((gX x : _) : ↥(tateProfinite A (2 - i))) = eTgt (x : _) := rfl
    have hgYv : ((gY (φ x) : _) : ↥(tateProfinite N (2 - i))) = eTgt' ((φ x : _)) := rfl
    rw [aSidePSylowQMap_coe, hgXv, hgYv]
    exact h.symm
  -- `aSidePSylowQMap` is bijective (`aSidePPrimaryIsoProf`, `q_*` on `p`-Sylow parts).
  have hq : Function.Bijective (aSidePSylowQMap p hp A (2 - i)) :=
    ⟨aSidePSylowQMap_injective p hp A hA (2 - i) hj,
     aSidePSylowQMap_surjective p hp A hA (2 - i) hj⟩
  -- Hence `φ` underlying is bijective: `φ = gY.symm ∘ aSidePSylowQMap ∘ gX`.
  have hbij : Function.Bijective ⇑φ := by
    have hcomp : ⇑φ = ⇑gY.symm ∘ ⇑(aSidePSylowQMap p hp A (2 - i)) ∘ ⇑gX := by
      funext x
      simp only [Function.comp_apply, hcompat x, Equiv.symm_apply_apply]
    rw [hcomp]
    exact gY.symm.bijective.comp (hq.comp gX.bijective)
  -- `φ` is a continuous additive bijection from a compact group onto a Hausdorff one,
  -- so its `ℚ/ℤ`-dual is bijective.
  have hXcompact : CompactSpace ↥X :=
    compactSpace_tateProfinitePSylowComap A p i hj eTgt hTgtπ
  exact compLeft_bijective_of_bijective φ hbij

-- Long proof (≈47 lines, a third comments and four statement-binder uses): necessary — the
-- commuting square (cited `thetaGeTwoCts_qStar_compat`) and the bijectivity transfer through
-- `cI.symm`; nothing to extract (the transfer is `Function.Bijective.comp`). Direct.
/-- **`A ⧸ T_{p'}` reduction capstone for `θᵢ(p)`, `i ≥ 2`** (blueprint
`dual:ii-content` Step 3, opening move; positive-degree analog of the nonpos
capstone `dual-5-1-2-4-3`).

For a finitely generated discrete `A`, a formation module `C` (discrete,
level-compact, with divisible universal norm layers), a prime `p` with `p^∞ ∣ #G`
and `C` `p`-divisible, and `i ≥ 2`, bijectivity of the restricted `p`-primary
adjoint pairing map `thetaGeTwoPrimaryMap A` follows from bijectivity of the
corresponding map for the prime-to-`p`-torsion quotient `A ⧸ T_{p'}`.

The two maps are identified by the commuting square whose source vertical is the
coefficient-side `p`-primary iso `coeffPPrimaryIsoDisc` (via `q*`) and whose target
vertical is the Pontryagin dual `compLeft QModZd φ` of the `A`-side restricted
functoriality map `φ = pSylowComapCtsMap (quotientMap …)` (whose `p`-Sylow
restriction is `aSidePPrimaryIsoProf`, via `q_*`).  The square is inherited
pointwise from `thetaGeTwoCts_qStar_compat` (`dual-5-2-2-4-5-1`); bijectivity
transfers because both flanking maps are additive isos
(`coeffPPrimaryIsoDisc` an `AddEquiv`, `compLeft QModZd φ` bijective by
`thetaGeTwoPrimaryTargetDual_bijective`).

Kept fully general in `A` (no torsion hypothesis): this is precisely the device
that lets the general-`A` theorem be proved via the `p`-power-torsion `A ⧸ T_{p'}`
case (whose dual sequence is short exact, `dual-5-2-2-4-4`). -/
-- blueprint.tex dual:ii-content Step 3 (A/T_{p'} reduction capstone for θᵢ(p), i ≥ 2)
theorem thetaGeTwoPrimaryMap_bijective_of_quotient (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt' : Additive ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)
        ≃+ ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) (2 - i)))
    (hTgtπ' : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)),
        (tateProfiniteπ (quotientByPrimeToPTorsion p hp A) (2 - i) hj U)
            (eTgt' (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram (quotientByPrimeToPTorsion p hp A) (2 - i) hj
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (hquot : Function.Bijective
      (thetaGeTwoPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hj
        eTgt' hTgtπ')) :
    Function.Bijective (thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ) := by
  -- `hC`, `hdiv`, `hpG`, `hCp` are `port-source` statement binders this reduction does not use
  -- (binder names are statement text: they cannot become `_h`).
  have _ := hC
  have _ := hdiv
  have _ := hpG
  have _ := hCp
  -- Abbreviations for the two `θᵢ(p)` maps, the source iso, and the target dual.
  set θA := thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ with hθA
  set θQ := thetaGeTwoPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hj
    eTgt' hTgtπ' with hθQ
  set cI := coeffPPrimaryIsoDisc p hp A C hA hCd i (by omega : (1 : ℤ) ≤ i) with hcI
  set φ := pSylowComapCtsMap (quotientMap p hp A) p (2 - i) hj eTgt hTgtπ eTgt' hTgtπ' with hφ
  set rv := ContinuousAddMonoidHom.compLeft QModZd φ with hrv
  -- The commuting square: `rv (θQ x) = θA (cI x)`, inherited pointwise from the pos
  -- pairing compat square `thetaGeTwoCts_qStar_compat` (`dual-5-2-2-4-5-1`).
  have hsq : ∀ x : ↥(AddCommGroup.primaryComponent
      (TateDisc (homRep (quotientByPrimeToPTorsion p hp A) C) i) p),
      rv (θQ x) = θA (cI x) := by
    intro x
    refine ContinuousAddMonoidHom.ext (fun y => ?_)
    -- Both sides are `thetaGeTwoCts` values: `compLeft` evaluates definitionally (Mathlib has
    -- no evaluation lemma for it), then `thetaGeTwoPrimaryMap_apply_apply` on each side.
    change θQ x (φ y) = θA (cI x) y
    rw [hθQ, hθA, thetaGeTwoPrimaryMap_apply_apply, thetaGeTwoPrimaryMap_apply_apply]
    -- Source-vertical carrier: `↑(cI x) = (tateProfiniteMap (q*) i).hom ↑x`.
    have hcarrierSrc : (↑(cI x) : TateDisc (homRep A C) i)
        = (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) i).hom (x.val) := by
      rw [hcI, coeffPPrimaryIsoDisc]
      rfl
    rw [hcarrierSrc]
    -- Apply the pos pairing compat square to the A-side value.
    rw [thetaGeTwoCts_qStar_compat A C fmC hCd p hp i hi hj eTgt hTgtπ eTgt' hTgtπ'
      (x.val) (y.val)]
    -- Target-vertical carrier: `↑(φ y) = ofMul (q_* (toMul ↑y))` (definitional in
    -- `pSylowComapCtsMap`).
    rfl
  -- Bijectivity transfer: `θA = rv ∘ θQ ∘ cI.symm` because `cI` is surjective.
  have hfun : ⇑θA = ⇑rv ∘ ⇑θQ ∘ ⇑cI.symm := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, hsq (cI.symm z),
      AddEquiv.apply_symm_apply]
  change Function.Bijective ⇑θA
  rw [hfun]
  exact (thetaGeTwoPrimaryTargetDual_bijective A hA p hp i hj eTgt hTgtπ eTgt' hTgtπ').comp
    (hquot.comp cI.symm.bijective)

end TateCohomology
