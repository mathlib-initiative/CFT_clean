/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.OneFunctorialitySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPPartIsoDisc

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PPrimaryReductionCapstone

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.EvalCupModuleCompatPosSwapped


/-!
# Part 10: the `A ⧸ T_{p'}` reduction capstone for `θ₁(p)`, degree `i = 1` seam

Task `dual-5-3-1-1-5` — the degree-1 (`i = 1` seam) analog of the positive-degree
capstone `thetaGeTwoPrimaryMap_bijective_of_quotient`
(`CFT/Duality/GeneralBijectivityPosReduction.lean`) and the nonpositive capstone
`thetaLeZeroPrimaryMap_bijective_iff` (`CFT/Duality/PPrimaryReductionCapstone.lean`).
It delivers the reduction lemma that lets a general finitely generated discrete `A`
be replaced by the `p`-power-torsion quotient `A ⧸ T_{p'}` when proving bijectivity of
the restricted degree-1 `p`-primary adjoint pairing map `θ₁(p) = thetaOnePrimaryMap`
(blueprint `dual:ii-content` Step 3, opening move).

Unlike the positive case (`i ≥ 2`), the degree-1 target `Ĥ¹(G,A)(p)` is **discrete**
(`AddCommGroup.primaryComponent (TateDisc A 1) p`), not the profinite
`abelianProfinitePSylow`; so — exactly like the nonpositive capstone — both source
and target verticals are honest **discrete** `p`-primary isos and the whole
reduction avoids the profinite incarnation transport of the pos capstone.

## Main declarations (namespace `TateCohomology`)

* `TateCohomology.thetaOneCts_qStar_compat` — the degree-1 `q*`-pairing compatibility
  bridge: `θ₁_A(q* x)(y) = θ₁_{A/T'}(x)(q_* y)` (the seam analog of
  `thetaGeTwoCts_qStar_compat`), inherited from the both-positive evaluation-cup
  functoriality engine `profiniteEvalCupBothPos_functoriality` through the degree-1
  whole-group cup θ-bridge `thetaOneCts_eq_invG_cup`.
* `TateCohomology.thetaOnePrimaryMap_bijective_of_quotient` — for a prime `p` and the
  seam degree `i = 1`, bijectivity of `thetaOnePrimaryMap A` follows from
  bijectivity of `thetaOnePrimaryMap (A ⧸ T_{p'})`.  The two are identified by the
  commuting square whose source vertical is the coefficient-side `p`-primary iso
  `coeffPPrimaryIsoDisc` (discrete regime `i = 1`, via `q*`) and whose target
  vertical is the Pontryagin dual `pOnePrimaryTargetDualEquiv` of the `A`-side
  discrete degree-1 `p`-primary iso `aSidePPrimaryIsoDisc` (via `q_*`).
  Bijectivity transfers because both flanking maps are additive isos.

## Reuse

* Source vertical: `coeffPPrimaryIsoDisc` (`CFT/Duality/HomRepPPartIsoDisc.lean`),
  its carrier `q*` via the definitional coercion of `coeffPrimaryComponentQMap`.
* Target vertical: `aSidePPrimaryIsoDisc` / `aSidePPrimaryIsoDisc_coe`
  (`CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`,
  `CFT/Duality/PPrimaryReductionCapstone.lean`), the discrete degree-1 `q_*` iso.
* Pairing compat: `profiniteEvalCupBothPos_functoriality` /
  `thetaOneCts_eq_invG_cup` (`CFT/Duality/OneFunctorialitySquares.lean`,
  `CFT/Duality/TopologicalPairingSeamBridge.lean`) and
  `precompHomRep_eq_pre` (`CFT/Duality/EvalCupModuleCompat.lean`).

Faithful to `blueprint.tex` `dual:ii-content` Step 3 (opening move) at the seam
degree `i = 1`.  Fully general in `A` (no torsion hypothesis) — this is the device
that lets the general-`A` theorem be proved via the `p`-power-torsion `A ⧸ T_{p'}`
case.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ClassFieldTheory ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Degree-1 `q*`-pairing compatibility bridge** (`dual:ii-content` Step 3, seam
degree `i = 1`).  For a finitely generated `A`, the coefficient-side pullback
`q* = tateProfiniteMap … (qStar …) 1` and the `A`-side pushforward
`q_* = tateProfiniteMap … (quotientMap …) 1` intertwine the two degree-1 continuous
adjoint pairing maps `θ₁ = thetaOneCts`:

    θ₁_A(q* x)(y)  =  θ₁_{A/T'}(x)(q_* y).

Seam analog of `thetaGeTwoCts_qStar_compat`: both pairing values reduce, through the
degree-1 whole-group cup θ-bridge `thetaOneCts_eq_invG_cup`, to `invG` of a
both-positive evaluation cup, and the identity is the module-variable functoriality
of that cup along the quotient map, `profiniteEvalCupBothPos_functoriality` (with
`qStar = (pre q).app C` via `precompHomRep_eq_pre`).  There is no incarnation
transport in the seam regime since the `A`-side degree `2 - 1 = 1` is discrete. -/
-- blueprint.tex dual:ii-content Step 3 (degree-1 q*-pairing compatibility bridge)
theorem thetaOneCts_qStar_compat (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (p : ℕ) (hp : p.Prime)
    (x : TateDisc (homRep (quotientByPrimeToPTorsion p hp A) C) 1) (y : TateDisc A 1) :
    thetaOneCts A C fmC hCd
        ((tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) 1).hom x) y
      = thetaOneCts (quotientByPrimeToPTorsion p hp A) C fmC hCd x
          ((tateProfiniteMap A (quotientByPrimeToPTorsion p hp A) (quotientMap p hp A) 1).hom
            y) := by
  classical
  have hdeg : tateProfinite C (1 + 1) = tateProfinite C 2 := by norm_num
  obtain ⟨cupA, hcupA⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 (by norm_num) (by norm_num)
  obtain ⟨cupQ, hcupQ⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
    (homRep (quotientByPrimeToPTorsion p hp A) C) (quotientByPrimeToPTorsion p hp A) C
    (groupCohomology.evalPairing (quotientByPrimeToPTorsion p hp A) C) 1 1
    (by norm_num) (by norm_num)
  apply QModZd.equiv.injective
  rw [thetaOneCts_eq_invG_cup A C fmC hCd cupA hcupA hdeg,
      thetaOneCts_eq_invG_cup (quotientByPrimeToPTorsion p hp A) C fmC hCd cupQ hcupQ hdeg]
  -- Both-positive cup functoriality of the evaluation pairing along `q : A ⟶ A/T'`.
  have heng := profiniteEvalCupBothPos_functoriality
    (X := A) (Y := quotientByPrimeToPTorsion p hp A) C (quotientMap p hp A) 1 1
    (by norm_num) (by norm_num) cupA cupQ hcupA hcupQ
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((TateDisc.equiv (homRep (quotientByPrimeToPTorsion p hp A) C) 1 x
        ⊗ₜ[ℤ] TateDisc.equiv A 1 y :
        ↑(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) 1
            ⊗ tateProfinite A 1)))) heng
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, TateDisc.equiv_apply] at hcupeq
  rw [qStar, precompHomRep_eq_pre]
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply]
  exact congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq

/-! ### The `A`-side degree-1 `p`-primary iso as continuous homs, and its dual -/

variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- The `A`-side degree-1 `p`-primary iso `aSidePPrimaryIsoDisc` as a continuous hom
(both components are discrete subtypes of `TateDisc`, so continuity is automatic). -/
noncomputable def aSideOneCts [Module.Finite ℤ A] (hA : IsDiscrete A) :
    ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+
      ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) 1) p) :=
  ⟨(@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1
      (le_refl 1)).toAddMonoidHom, continuous_of_discreteTopology⟩

/-- The inverse `A`-side degree-1 `p`-primary iso as a continuous hom. -/
noncomputable def aSideOneCtsSymm [Module.Finite ℤ A] (hA : IsDiscrete A) :
    ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) 1) p) →ₜ+
      ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) :=
  ⟨(@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1
      (le_refl 1)).symm.toAddMonoidHom, continuous_of_discreteTopology⟩

@[simp] theorem aSideOneCts_apply [Module.Finite ℤ A] (hA : IsDiscrete A)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) :
    aSideOneCts p hp A hA y
      = @aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1 (le_refl 1) y :=
  rfl

@[simp] theorem aSideOneCtsSymm_apply [Module.Finite ℤ A] (hA : IsDiscrete A)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) 1) p)) :
    aSideOneCtsSymm p hp A hA y
      = (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1 (le_refl 1)).symm y :=
  rfl

/-- **The Pontryagin dual of the `A`-side degree-1 `p`-primary iso** (the target
vertical of the seam reduction square): precomposition with the `A`-side iso is an
`AddEquiv` from the target dual for `A ⧸ T_{p'}` to the target dual for `A`. -/
-- blueprint.tex dual:ii-content Step 3 (Pontryagin dual of the A-side degree-1 p-primary iso)
noncomputable def pOnePrimaryTargetDualEquiv [Module.Finite ℤ A] (hA : IsDiscrete A) :
    (↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) 1) p)
        →ₜ+ QModZd)
      ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd) where
  toFun g := g.comp (aSideOneCts p hp A hA)
  invFun h := h.comp (aSideOneCtsSymm p hp A hA)
  left_inv g := by
    apply ContinuousAddMonoidHom.ext; intro w
    simp only [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, aSideOneCts_apply,
      aSideOneCtsSymm_apply, AddEquiv.apply_symm_apply]
  right_inv h := by
    apply ContinuousAddMonoidHom.ext; intro w
    simp only [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, aSideOneCts_apply,
      aSideOneCtsSymm_apply, AddEquiv.symm_apply_apply]
  map_add' g g' := by apply ContinuousAddMonoidHom.ext; intro w; rfl

@[simp] theorem pOnePrimaryTargetDualEquiv_apply_apply [Module.Finite ℤ A] (hA : IsDiscrete A)
    (g : ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) 1) p)
        →ₜ+ QModZd)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) :
    pOnePrimaryTargetDualEquiv p hp A hA g y
      = g (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1 (le_refl 1) y) :=
  rfl

/-! ### The reduction capstone -/

/-- **`A ⧸ T_{p'}` reduction capstone for `θ₁(p)`, seam degree `i = 1`** (blueprint
`dual:ii-content` Step 3, opening move; degree-1 analog of the positive-degree
capstone `thetaGeTwoPrimaryMap_bijective_of_quotient` and the nonpositive capstone
`thetaLeZeroPrimaryMap_bijective_iff`).

For a finitely generated discrete `A`, a formation module `C` (discrete, with
divisible universal norm layers), a prime `p` with `p^∞ ∣ #G` and `C` `p`-divisible,
bijectivity of the restricted degree-1 `p`-primary adjoint pairing map
`thetaOnePrimaryMap A` follows from bijectivity of the corresponding map for the
prime-to-`p`-torsion quotient `A ⧸ T_{p'}`.

The two maps are identified by the commuting square whose source vertical is the
coefficient-side `p`-primary iso `coeffPPrimaryIsoDisc` (via `q*`) and whose target
vertical is the Pontryagin dual `pOnePrimaryTargetDualEquiv` of the `A`-side discrete
degree-1 `p`-primary iso `aSidePPrimaryIsoDisc` (via `q_*`).  The square is inherited
pointwise from `thetaOneCts_qStar_compat`; bijectivity transfers because both flanking
maps are additive isos (`coeffPPrimaryIsoDisc` and `pOnePrimaryTargetDualEquiv`).

Kept fully general in `A` (no torsion hypothesis): this is precisely the device that
lets the general-`A` theorem `thetaOnePrimaryMap_bijective` be proved via the
`p`-power-torsion `A ⧸ T_{p'}` case (whose dual sequence is short exact). -/
-- blueprint.tex dual:ii-content Step 3 (A/T_{p'} reduction capstone for θ₁(p), i = 1 seam)
theorem thetaOnePrimaryMap_bijective_of_quotient (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hdiv : LayerUniversalNormsDivisible C)
    (p : ℕ) (hp : p.Prime) (hpG : PInftyDvdCard G p) (hCp : IsPDivisible C p)
    (hquot : Function.Bijective
      (thetaOnePrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p)) :
    Function.Bijective (thetaOnePrimaryMap A C fmC hCd p) := by
  -- Kept from the `port-source` statement but unused by this proof.
  have _ := hdiv
  have _ := hpG
  have _ := hCp
  -- Abbreviations for the two `θ₁(p)` maps, the source iso, and the target dual.
  set θA := thetaOnePrimaryMap A C fmC hCd p with hθA
  set θQ := thetaOnePrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p with hθQ
  set cI := coeffPPrimaryIsoDisc p hp A C hA hCd 1 (le_refl 1) with hcI
  set rv := pOnePrimaryTargetDualEquiv p hp A hA with hrv
  -- The commuting square `rv (θQ x) = θA (cI x)`, inherited pointwise from the
  -- degree-1 pairing compatibility `thetaOneCts_qStar_compat`.
  have hsq : ∀ x : ↥(AddCommGroup.primaryComponent
      (TateDisc (homRep (quotientByPrimeToPTorsion p hp A) C) 1) p),
      rv (θQ x) = θA (cI x) := by
    intro x
    refine ContinuousAddMonoidHom.ext (fun y => ?_)
    rw [hrv, pOnePrimaryTargetDualEquiv_apply_apply, hθQ, hθA,
      thetaOnePrimaryMap_apply_apply, thetaOnePrimaryMap_apply_apply]
    -- Source-vertical carrier: `↑(cI x) = (tateProfiniteMap (q*) 1).hom ↑x`.
    have hcarrierSrc : (↑(cI x) : TateDisc (homRep A C) 1)
        = (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) 1).hom (x.val) := by
      rw [hcI, coeffPPrimaryIsoDisc]; rfl
    -- Target-vertical carrier: `↑(aSidePPrimaryIsoDisc y) = (tateProfiniteMap (q_*) 1).hom ↑y`.
    have hcarrierTgt : ((@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA 1
          (le_refl 1) y : _) : TateDisc (quotientByPrimeToPTorsion p hp A) 1)
        = (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A) (quotientMap p hp A) 1).hom
            (y.val) :=
      aSidePPrimaryIsoDisc_coe p hp A hA 1 (le_refl 1) y
    rw [hcarrierSrc, hcarrierTgt]
    exact (thetaOneCts_qStar_compat A C fmC hCd p hp (x.val) (y.val)).symm
  -- Bijectivity transfer: `θA = rv ∘ θQ ∘ cI.symm` because `cI` is surjective.
  have hfun : ⇑θA = ⇑rv ∘ ⇑θQ ∘ ⇑cI.symm := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, hsq (cI.symm z), AddEquiv.apply_symm_apply]
  change Function.Bijective ⇑θA
  rw [hfun]
  exact rv.bijective.comp (hquot.comp cI.symm.bijective)

end TateCohomology
