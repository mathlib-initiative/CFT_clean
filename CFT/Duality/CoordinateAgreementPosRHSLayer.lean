/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.TargetDualIdentificationPos
import CFT.ClassFormations.NakayamaTatePosLayerConeLeg
import CFT.ClassFormations.CofinalLayerHomTNPos

/-!
# RHS pos-layer coordinate reading of the target-dual composite (`i ≥ 2`)

Deliverable of `dual-4-3-3-2-6`, split out of the colimit-passage assembly
`dual-4-3-3-2-3` (`CFT/Duality/CoordinateAgreementPos.lean`).  Blueprint
`\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, swapped pairing
`cor:profinite-cup-pairing-swapped`).

This is the target-dual half of the layer coordinate reading (the "step-4
plumbing" the run-1 notes of `dual-4-3-3-2-3` flagged): how the composite
`nakayamaTateProfinitePosTargetDualEquiv ∘ nakayamaTateProfinitePos` reads, at a
trivializing finite layer `V`, through the per-`U` cofinal layer Nakayama–Tate
character `cofinalHomSidePosLayerPontryaginEquiv`.

Read into `Circle` through the canonical `QModZ ↪ Circle` embedding `qCircleHom`
(so it matches the codomain of the finite-layer reconciliation
`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`), the value of the target-dual
character at `y` — after deflating the `A`-side coordinate to the layer `U` via
`tateProfiniteπ`/`hTgtπ` — is exactly the `cofinalHomSidePosLayerPontryaginEquiv`
character of the finite-layer source element `xU`.  This is the RHS coordinate the
colimit-passage assembly `dual-4-3-3-2-3` glues to the theta side.

## Route (deferred to the proof, `dual-4-3-3-2-6`)

Unfold `nakayamaTateProfinitePos = nakayamaTateProfinitePosAddEquiv`
(both discrete) `= nakayamaTatePosColimitLeg ≫
tateProfiniteLayerPontryaginDualEquiv.symm`; apply the colimit-injection
coordinate lemma `nakayamaTatePosColimitLeg_aColimitLayerιHom` (`dual-4-3-3-2-1`),
then push through `tateProfiniteLayerPontryaginDualEquiv.symm` and the target-dual
identification (= `tateProfinitePosPontryaginContinuousQModZEquiv` then the
`eTgt`-precomposition), evaluating the Pontryagin character at `eTgt y` deflated to
the layer `U`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- BUMP: `rw [tateProfiniteLayerPontryaginDualComparison_ι_apply]` no longer unifies across the
-- `(aDescCocone …).pt ≡ circleModule` / `Additive (PontryaginDual …)` carrier seam at the new
-- default `backward.isDefEq.respectTransparency.types := true` (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **RHS pos-layer coordinate reading of the target-dual composite (`i ≥ 2`)**
(`cf:nakayama-tate-profinite`, `dual-4-3-3-2-6`).

For a source class `x : TateDisc (homRep A C) i` inflated from a *trivializing*
finite layer `V` (`U := (trivializingProperty A).ι.obj V`, so `A^U = A` via
`V.property`), the value of the RHS target-dual character
`nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
  (nakayamaTateProfinitePos A hA fm i _ (TateDisc.equiv (homRep A C) i x))`
on any `A`-side class `y`, read into `Circle` via `qCircleHom`, equals the per-`U`
cofinal layer Nakayama–Tate character
`cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) V.property (ofAdd xU)`
evaluated at the deflated `A`-side layer coordinate
`ModuleCat.Hom.hom (tateProfiniteπ A (2-i) hj U) (eTgt y)`.

This is the target-dual half of the finite-layer coordinate agreement; the
colimit-passage assembly `dual-4-3-3-2-3` glues it to the theta-side reading
(`thetaGeTwoCts_apply_layer`) through the reconciliation
`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`. -/
-- blueprint.tex cf:nakayama-tate-profinite (RHS target-dual layer coordinate, i ≥ 2)
theorem qCircleHom_nakayamaTateProfinitePosTargetDualEquiv_apply_layer
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (V : (trivializingProperty A).FullSubcategory)
    (x : TateDisc (homRep A C) i)
    (xU : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj
        (op ((trivializingProperty A).ι.obj V))))
    (hxU : (aColimitLayerιHom ((Rep.ihom A).obj C) i (by omega)
            ((trivializingProperty A).ι.obj V)).hom xU
          = TateDisc.equiv (homRep A C) i x)
    (y : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :
    qCircleHom (Multiplicative.ofAdd
        (nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
          (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)) y))
      = (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
            (op ((trivializingProperty A).ι.obj V)) V.property
            (Multiplicative.ofAdd xU))
          (Multiplicative.ofAdd
            (ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) hj
              ((trivializingProperty A).ι.obj V)) (eTgt y))) := by
  letI := aSideTopology A (2 - i)
  -- The dual-of-limit colimit target carries the discrete topology (as in the def of
  -- `tateProfiniteLayerPontryaginDualEquiv`); make it available for instance synthesis.
  letI : TopologicalSpace
      (Multiplicative ↥(colimit (layerPontryaginDualFunctor A (2 - i) hj))) := ⊥
  -- ### Claim B (target-dual / coefficient-bridge side).
  -- The `Circle`-value of the RHS character at `y`, read through `qCircleHom`, is
  -- exactly the underlying Pontryagin (`Circle`-valued) character
  -- `Additive.toMul (nakayamaTateProfinitePos …)` evaluated at `ofAdd (eTgt y)`.
  -- Unfolds `nakayamaTateProfinitePosTargetDualEquiv` (coefficient bridge then
  -- `eTgt`-precomposition) and uses that the coefficient bridge
  -- `tateProfinitePosPontryaginContinuousQModZEquiv` is inverse to
  -- `continuousQModZToPontryaginHom` (whose forward image is `qzChar`).
  have hclaimB : qCircleHom (Multiplicative.ofAdd
        (nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
          (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)) y))
      = (Additive.toMul (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)))
          (Multiplicative.ofAdd (eTgt y)) := by
    -- `nakayamaTateProfinitePosTargetDualEquiv w y = (bridge w) (eTgt y)`.
    have hbridge : nakayamaTateProfinitePosTargetDualEquiv A i hj eTgt hTgtπ
          (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)) y
        = (tateProfinitePosPontryaginContinuousQModZEquiv A i hj
            (nakayamaTateProfinitePos A hA fm i (by omega)
              (TateDisc.equiv (homRep A C) i x))) (eTgt y) := rfl
    rw [hbridge]
    -- The bridge is the inverse of `continuousQModZToPontryaginHom`.
    have hinv : continuousQModZToPontryaginHom A i hj
          (tateProfinitePosPontryaginContinuousQModZEquiv A i hj
            (nakayamaTateProfinitePos A hA fm i (by omega)
              (TateDisc.equiv (homRep A C) i x)))
        = nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x) := by
      exact (AddEquiv.ofBijective (continuousQModZToPontryaginHom A i hj)
        ⟨continuousQModZToPontryaginHom_injective A i hj,
         continuousQModZToPontryaginHom_surjective A i hj⟩).apply_symm_apply
        (nakayamaTateProfinitePos A hA fm i (by omega)
          (TateDisc.equiv (homRep A C) i x))
    -- Hence `qzChar (bridge w) = Additive.toMul w` (the forward hom is `Additive.ofMul ∘ qzChar`).
    have hqz : qzChar A i hj (tateProfinitePosPontryaginContinuousQModZEquiv A i hj
          (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)))
        = Additive.toMul (nakayamaTateProfinitePos A hA fm i (by omega)
            (TateDisc.equiv (homRep A C) i x)) := congrArg Additive.toMul hinv
    rw [← hqz, qzChar_apply]
    rfl
  rw [hclaimB]
  -- ### Claim A (NT-side layer coordinate reduction).
  -- `Additive.toMul (nakayamaTateProfinitePos …)` is the layer-dual leg
  -- `tateProfiniteLayerPontryaginDualLeg` of the per-`U` cofinal NT character of `xU`.
  have hkey : Additive.toMul (nakayamaTateProfinitePos A hA fm i (by omega)
        (TateDisc.equiv (homRep A C) i x))
      = tateProfiniteLayerPontryaginDualLeg A (2 - i) hj ((trivializingProperty A).ι.obj V)
          (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
            (op ((trivializingProperty A).ι.obj V)) V.property (Multiplicative.ofAdd xU)) := by
    -- Colimit-injection coordinate reading of the colimit leg (`dual-4-3-3-2-1`).
    have hcoord := nakayamaTatePosColimitLeg_aColimitLayerιHom A hA fm i hi V xU
    rw [hxU] at hcoord
    -- `nakayamaTateProfinitePos = nakayamaTatePosColimitLeg` then the dual-of-limit
    -- reconciliation `tateProfiniteLayerPontryaginDualEquiv.symm` (both discrete).
    have hWm : Additive.toMul (nakayamaTateProfinitePos A hA fm i (by omega)
          (TateDisc.equiv (homRep A C) i x))
        = (tateProfiniteLayerPontryaginDualEquiv A (2 - i) hj).symm
            (Multiplicative.ofAdd (nakayamaTatePosColimitLeg A hA fm i hi
              (TateDisc.equiv (homRep A C) i x))) := rfl
    rw [hWm, hcoord]
    -- `dual.symm` on a colimit injection is the comparison map (its `.symm` direction),
    -- whose value on `colimit.ι` is the layer leg (`…Comparison_ι_apply`).
    change Additive.toMul ((tateProfiniteLayerPontryaginDualComparison A (2 - i) hj)
      ((colimit.ι (layerPontryaginDualFunctor A (2 - i) hj)
          (op ((trivializingProperty A).ι.obj V)))
        (MulEquiv.toAdditiveRight
          (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
            (op ((trivializingProperty A).ι.obj V)) V.property) xU))) = _
    rw [tateProfiniteLayerPontryaginDualComparison_ι_apply]
    rfl
  rw [hkey]
  simp only [tateProfiniteLayerPontryaginDualLeg, PontryaginDual.map_apply,
    tateProfiniteπMulCont_apply, toAdd_ofAdd]
  rfl

end CFT.Duality
