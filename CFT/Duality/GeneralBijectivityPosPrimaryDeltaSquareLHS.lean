/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityPosPrimaryDeltaTransport
import CFT.Duality.TateLESDeltaRungPosSquare

/-!
# The lower connecting bridge of the pos δ-rung square `ladderSquare2Pos`
(`dual-5-2-2-3-3-2`)

This module supplies the **lower connecting LHS bridge** consumed by the glue proof
of the pos `p`-primary δ-rung square `ladderSquare2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquare.lean`, `dual-5-2-2-3-3`):
it identifies the value of the lower connecting rung
`ladderMapG2Pos` (the `g₂`-dual of the transported degree-`i-1` θ-vertical `θ₂`)
at a target `p`-Sylow element `w` with `−((-1)^|i-1| • TR)`, where `TR` is the
second (`TR`) summand of the pos δ-rung engine `thetaGeTwoDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungPosSquare.lean`) at `m = i-1`.

## Structure of the identification (mirror of neg `ladderSquare2` `hLHS`)

The neg mirror `CFT.Duality.ladderSquare2`
(`CFT/Duality/GeneralBijectivityLadder.lean`) performs the analogous LHS unfolding
inline (its `hLHS` block).  Here the same two moves are performed and
**machine-checked**:

* the **ℤ-scalar peel** of `ladderMapG2Pos`'s absorbed connecting-rung sign
  `(-1)^{|i-1|+1}` through the two evaluation `AddMonoidHom`s (`map_zsmul`, exactly
  as neg `hGsmul`/`hψsmul`), followed by
* the **sign split** `(-1)^{|i-1|+1} = -(-1)^{|i-1|}` (`pow_succ`/`mul_neg_one`) and
  `neg_smul`, and the definitional unfolding of `compLeft QModZd φ` to
  `Ψ ∘ φ` (Mathlib `ContinuousAddMonoidHom.compLeft`).

These reduce the identity to a single, strictly smaller **carrier + degree-recast
core**: that the transported dual `Ψ = dualRaised … (θ₂ u)` evaluated at
`φ w = pSylowComapConnectingCtsMap … w` equals the engine's degree-`i-1`
`thetaGeTwoCts` character on `Vim1.eTgtR.symm ∘ eqToHom hδ ∘ (δ_A of the presentation)`
applied to `Vi.eTgtA ↑w`.  That core packages the `dualRaised`/`eTgtRaised`
`subst`-transport evaluation, `thetaGeTwoPrimaryMap_apply_apply`, the connecting-map
carrier compatibility `eTgt_tateProfiniteConnectingProfiniteGrpMap`, the
`tateProfiniteδNeg ↔ tateProfiniteδ` link (`tateProfiniteδ_neg`), and the
`(2-i)+1 = 3-i` / `2-(i-1) = 3-i` degree recasts; it is deferred to the child task
`dual-5-2-2-3-3-2-1`.

## Faithfulness

The RHS is stated with the **bundle's own presentation** `0 → R → F → A → 0`
(`ShortComplex.mk Vi.ρ Vi.π Vi.hρπ`, `Vi.hSE`) — exactly the presentation whose
`A`-side connecting map `ladderMapG2Pos` dualises — so no bundle↔`SA` link
hypothesis is smuggled in here.  The glue `dual-5-2-2-3-3-3`, which instantiates
the engine at the presentation `SA`, reconciles the two presentations with the
`Vi.ρ = SA.f` / `Vi.π = SA.g` link (a hypothesis it must add to `ladderSquare2Pos`;
see the module `notes`).  Blueprint `dual:abstract`(ii) Step 3 /
`prop:profinite-cup-compat`(v'-β) / `cup:delta-both-tate` (δ-move sign
`(-1)^{p+1}` at `p = i-1`).
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Carrier + degree-recast core of the lower LHS bridge** (`dual-5-2-2-3-3-2-1`).

Stated generically in the raised degree `b` (with `hb : 2-(i-1) = b`,
`hbi : (2-i)+1 = b`), so the `dualRaised`/`eTgtRaised`/`hTgtRaised` `subst`-transports
collapse under `subst hb`.  After the collapse the transported dual `Ψ` reduces to
`Vim1.ladderThetaRPos u`, the connecting map to its degree-`2-(i-1)` incarnation, and
the goal becomes the carrier identification of the restricted connecting map value
with the engine's `δ_A` character: it chains
`thetaGeTwoPrimaryMap_apply_apply` (definitional value of the restricted map),
`eTgt_tateProfiniteConnectingProfiniteGrpMap` (carrier compatibility of the
`ProfiniteGrp` connecting morphism with `tateProfiniteδNeg`), and
`tateProfiniteδ_neg` (`δNeg = δ` at `2-i ≤ -1`), the two `eqToHom` degree recasts
agreeing by proof irrelevance. -/
-- blueprint.tex dual:abstract (ii) Step 3 (carrier + degree-recast core of the LHS bridge)
-- blueprint.tex prop:profinite-cup-compat (v'-β); cup:delta-both-tate
private theorem ladderMapG2Pos_core
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃]
    (p : ℕ) (i : ℤ) (hi3 : 3 ≤ i)
    (U₀ : OpenNormalSubgroup G)
    (Vi : ThetaResolutionVerticalsPos C fmC hCd p i (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (hFixR : IsFixedBy SA.X₁ (U₀ : Subgroup G)) (hFixF : IsFixedBy SA.X₂ (U₀ : Subgroup G))
    (hFixA : IsFixedBy SA.X₃ (U₀ : Subgroup G))
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p))
    (w : ↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
        Vi.eTgtA.toAddMonoidHom))
    (b : ℤ) (hb : (2 : ℤ) - (i - 1) = b) (hbi : (2 - i) + 1 = b)
    (hδ : tateProfinite SA.X₁ ((2 - i) + 1) = tateProfinite SA.X₁ (2 - (i - 1))) :
    (dualRaised SA.X₁ hb (by omega) p Vim1.eTgtR (Vim1.ladderThetaRPos u))
        (pSylowComapConnectingCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
          U₀ hFixR hFixF hFixA p (2 - i) b (by omega) hbi Vi.eTgtA Vi.hTgtπA
          (eTgtRaised SA.X₁ hb (by omega) Vim1.eTgtR)
          (hTgtRaised SA.X₁ hb (by omega) Vim1.eTgtR Vim1.hTgtπR) w)
      = thetaGeTwoCts SA.X₁ C fmC hCd (i - 1) (by omega) (by omega)
          Vim1.eTgtR Vim1.hTgtπR (↑u)
          (Vim1.eTgtR.symm ((eqToHom hδ).hom
            ((tateProfiniteδ (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
                U₀ hFixR hFixF hFixA (2 - i)).hom (Vi.eTgtA (↑w))))) := by
  classical
  subst hb
  -- The `subst`-transports collapse definitionally: `dualRaised → Vim1.ladderThetaRPos u`,
  -- `eTgtRaised → Vim1.eTgtR`, `hTgtRaised → Vim1.hTgtπR`.
  change (Vim1.ladderThetaRPos u)
      (pSylowComapConnectingCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
        U₀ hFixR hFixF hFixA p (2 - i) (2 - (i - 1)) (by omega) hbi Vi.eTgtA Vi.hTgtπA
        Vim1.eTgtR Vim1.hTgtπR w)
      = _
  -- Value of the restricted θ-vertical (`thetaGeTwoPrimaryMap_apply_apply`).
  rw [ThetaResolutionVerticalsPos.ladderThetaRPos, thetaGeTwoPrimaryMap_apply_apply]
  -- Reduce to the carrier identification of the underlying `Additive` elements.
  congr 1
  apply Vim1.eTgtR.injective
  rw [AddEquiv.apply_symm_apply]
  -- Coercion of the restricted connecting-map value (definitional).
  have hval : ((pSylowComapConnectingCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
        U₀ hFixR hFixF hFixA p (2 - i) (2 - (i - 1)) (by omega) hbi Vi.eTgtA Vi.hTgtπA
        Vim1.eTgtR Vim1.hTgtπR w : _) : Additive ↥(tateProfiniteProfiniteGrp SA.X₁ (2 - (i - 1))
          (by omega)))
      = Additive.ofMul ((tateProfiniteConnectingProfiniteGrpMap
          (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ hFixR hFixF hFixA
          (2 - i) (2 - (i - 1)) (by omega) hbi) (Additive.toMul (↑w))) := rfl
  rw [hval, eTgt_tateProfiniteConnectingProfiniteGrpMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ)
      Vi.hSE U₀ hFixR hFixF hFixA (2 - i) (2 - (i - 1)) (by omega) hbi Vi.eTgtA Vi.hTgtπA
      Vim1.eTgtR Vim1.hTgtπR (↑w)]
  -- `δNeg = δ` at `2-i ≤ -1`; the two `eqToHom` recasts agree by proof irrelevance.
  rw [← tateProfiniteδ_neg (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ hFixR hFixF hFixA
      (2 - i) (by omega)]
  simp only [ModuleCat.comp_apply]

/-- **Lower connecting LHS bridge of the pos δ-rung square** (`dual-5-2-2-3-3-2`;
blueprint `dual:abstract`(ii) Step 3 / `prop:profinite-cup-compat`(v'-β)).

The value of the lower connecting rung `ladderMapG2Pos` on the transported
degree-`i-1` θ-vertical `θ₂ u = Vim1.ladderThetaRPos u`, evaluated at a target
`p`-Sylow element `w`, equals `−((-1)^|i-1| • TR)`, where `TR` is the second summand
of the pos δ-rung engine `thetaGeTwoDeltaLadderRung` at `m = i-1` (with the
presentation's own `A`-side connecting map `δ_A = tateProfiniteδ (mk Vi.ρ Vi.π …)`).

Mirror of the `hLHS` block of neg `ladderSquare2`.  The absorbed connecting-rung
sign `(-1)^{|i-1|+1}` is peeled and split here; the carrier + degree-recast core is
deferred to `dual-5-2-2-3-3-2-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pos δ-rung lower connecting LHS bridge)
-- blueprint.tex prop:profinite-cup-compat (v'-β); cup:delta-both-tate (δ-move sign (-1)^{p+1})
theorem ladderMapG2Pos_apply_eq_neg_engineTR
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃]
    (p : ℕ) (i : ℤ) (hi3 : 3 ≤ i)
    (U₀ : OpenNormalSubgroup G)
    (Vi : ThetaResolutionVerticalsPos C fmC hCd p i (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (hFixR : IsFixedBy SA.X₁ (U₀ : Subgroup G)) (hFixF : IsFixedBy SA.X₂ (U₀ : Subgroup G))
    (hFixA : IsFixedBy SA.X₃ (U₀ : Subgroup G))
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p))
    (w : ↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
        Vi.eTgtA.toAddMonoidHom)) :
    Vi.ladderMapG2Pos hi3 U₀ hFixR hFixF hFixA
        (eTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) Vim1.eTgtR)
        (hTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega)
          Vim1.eTgtR Vim1.hTgtπR)
        (dualRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) p
          Vim1.eTgtR (Vim1.ladderThetaRPos u)) w
      = -(((-1 : ℤ) ^ (i - 1).natAbs) •
          thetaGeTwoCts SA.X₁ C fmC hCd (i - 1) (by omega) (by omega)
            Vim1.eTgtR Vim1.hTgtπR (↑u)
            (Vim1.eTgtR.symm ((eqToHom (show tateProfinite SA.X₁ ((2 - i) + 1)
                  = tateProfinite SA.X₁ (2 - (i - 1)) from by
                rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom
              ((tateProfiniteδ (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
                  U₀ hFixR hFixF hFixA (2 - i)).hom (Vi.eTgtA (↑w)))))) := by
  classical
  -- Notation for the transported dual `Ψ = θ₂ u` and the connecting map `φ`.
  set Ψ := dualRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) p
    Vim1.eTgtR (Vim1.ladderThetaRPos u) with hΨdef
  set φ := pSylowComapConnectingCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
    U₀ hFixR hFixF hFixA p (2 - i) (3 - i) (by omega) (by ring) Vi.eTgtA Vi.hTgtπA
    (eTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) Vim1.eTgtR)
    (hTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega)
      Vim1.eTgtR Vim1.hTgtπR) with hφdef
  -- Unfold `ladderMapG2Pos` to the sign-scaled dual of the connecting rung.
  rw [ThetaResolutionVerticalsPos.ladderMapG2Pos]
  -- Move the absorbed ℤ-scalar out of both applications (via evaluation `AddMonoidHom`s),
  -- exactly as neg `ladderSquare2`'s `hGsmul`/`hψsmul`.
  have hGsmul : ∀ (n : ℤ)
      (H : (↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₁ (3 - i))).comap
              (eTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega)
                Vim1.eTgtR).toAddMonoidHom) →ₜ+ QModZd)
          →+ (↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
              Vi.eTgtA.toAddMonoidHom) →ₜ+ QModZd)),
      (n • H) Ψ = n • (H Ψ) := by
    intro n H
    let ev : ((↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₁ (3 - i))).comap
            (eTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega)
              Vim1.eTgtR).toAddMonoidHom) →ₜ+ QModZd)
          →+ (↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
              Vi.eTgtA.toAddMonoidHom) →ₜ+ QModZd))
        →+ (↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
            Vi.eTgtA.toAddMonoidHom) →ₜ+ QModZd) :=
      { toFun := fun H => H Ψ, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_zsmul ev n H
  have hψsmul : ∀ (n : ℤ)
      (ψ : ↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
          Vi.eTgtA.toAddMonoidHom) →ₜ+ QModZd),
      (n • ψ) w = n • (ψ w) := by
    intro n ψ
    let ev : (↥((abelianProfinitePSylow p ↥(tateProfinite SA.X₃ (2 - i))).comap
        Vi.eTgtA.toAddMonoidHom) →ₜ+ QModZd) →+ QModZd :=
      { toFun := fun ψ => ψ w, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_zsmul ev n ψ
  rw [hGsmul, hψsmul]
  -- Split the connecting-rung sign `(-1)^{|i-1|+1} = -(-1)^{|i-1|}` and pull the neg out.
  rw [show ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) = -((-1 : ℤ) ^ (i - 1).natAbs) from by
    rw [pow_succ, mul_neg_one], neg_smul]
  -- Reduce to the carrier + degree-recast core: `Ψ (φ w) = engine TR character`.
  -- (`(compLeft QModZd φ).toAddMonoidHom Ψ w = Ψ (φ w)` is definitional.)
  congr 1
  congr 1
  -- CORE (`dual-5-2-2-3-3-2-1`): the `dualRaised`/`eTgtRaised` subst-transport
  -- evaluation, `thetaGeTwoPrimaryMap_apply_apply`, the connecting-map carrier
  -- compatibility `eTgt_tateProfiniteConnectingProfiniteGrpMap`, the
  -- `tateProfiniteδNeg ↔ tateProfiniteδ` link, and the `(2-i)+1 = 3-i` recasts.
  change Ψ (φ w) = _
  exact ladderMapG2Pos_core SA C fmC hCd p i hi3 U₀ Vi Vim1 hFixR hFixF hFixA u w
    (3 - i) (by ring) (by ring)
    (show tateProfinite SA.X₁ ((2 - i) + 1) = tateProfinite SA.X₁ (2 - (i - 1)) from by
      rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])

end CFT.Duality
