/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CodomainDualBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingReconcileNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Reciprocity


/-!
# ℤ-free branch, `i ≤ 0`: the per-`U` layer-character agreement (`cf:nakayama-tate-profinite`)

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≤ 0`), feeding
`\label{dual:abstract}` part (i), `ℤ`-free branch.  This module is the packaging
deliverable of `dual-4-3-1-3-2`: it assembles the per-`U` character-agreement
lemma that the bijectivity assembly `dual-4-3-1-4`
(`CFT/Duality/FreeBijectivityNonpos.lean`) consumes.

## The two characters

For `A : Rep ℤ G` finitely generated `ℤ`-free discrete, `C` a level-compact
`FormationModule`, `i ≤ 0`, the two sides of the `dual-4-3-1` identification are
continuous `ℚ/ℤ` / Pontryagin characters of the discrete `A`-side
`Ĥ²⁻ⁱ(G,A)` (`2 - i ≥ 2`):

* the **theta side** `thetaLeZeroCts A C fmC hCd i hi hlc eSrc x`
  (`CFT/Duality/TopologicalDual.lean`), a continuous `ℚ/ℤ`-character
  `TateDisc A (2-i) →ₜ+ QModZd`, transported to the Pontryagin dual through the
  codomain bridge `codomainDualBridge` (`dual-4-3-1-1`);
* the **NT side** `nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x)`
  (`CFT/ClassFormations/Reciprocity.lean`), a Pontryagin character
  `PontryaginDual (Multiplicative ↥(tateProfinite A (2-i)))`.

## The agreement (`codomainDualBridge_thetaLeZeroCts_apply_layer`)

At a *trivializing* finite layer `V` (`U := (trivializingProperty A).ι.obj V`, so
`A^U = A`), evaluating both characters at an `A`-side class inflated from the layer
`U`, `inf(yU) = tateProfiniteι A (2-i) U yU`, gives the *same* `Circle` value:
```
  Additive.toMul (codomainDualBridge A hA i hi (thetaLeZeroCts …)) (ofAdd (inf yU))
    = Additive.toMul (nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x)) (ofAdd (inf yU)).
```

Both sides reduce to the finite-layer Tate–Nakayama pairing value
`qCircleHom (ofAdd (finiteLayerDualityPairing A C fmC i hi U (def_U (eSrc x)) yU))`:

* the theta side unfolds through `codomainDualBridge_apply_toMul` (`dual-4-3-1-1`,
  evaluation-compatibility) and `dualityPairing_reflection`
  (`⟨x, inf yU⟩ = inv_{G/U}(def_U x ∪ yU)`);
* the NT side unfolds through the layer restriction `aLayerPontryaginDualLeg`, the
  general `i ≤ 0` layer-coordinate lemma
  `aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos` (`dual-4-3-1-2`), and the
  finite-layer reconciliation `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`
  (`dual-4-3-1-3-1`).

The domain coordinate is aligned by the reducible identity
`homRep A C = (Rep.ihom A).obj C`, and the colimit inflation legs
`tateProfiniteι` / `aColimitLayerιHom` are definitionally the same coprojection.
This is exactly the input the assembly `dual-4-3-1-4` needs to prove
`⇑e = thetaLeZeroCts …` layerwise and read off `Function.Bijective`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Value of the identity identification `QModZd.equiv` (API lemma; consumers rewrite with
it instead of unfolding `QModZd.equiv` to `AddEquiv.refl`, whose coercion `rw` cannot match
through the `QModZd` synonym). -/
theorem QModZd.equiv_apply (q : QModZd) : QModZd.equiv q = (q : ClassFieldTheory.QModZ) := rfl

-- Long proof (42 lines, about half comments): necessary — three cited reductions (theta side via
-- `dualityPairing_reflection`, NT side via `aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos`,
-- reconciliation via `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`); each is already a
-- lemma, nothing further to extract; the strategy is direct, not circular.
set_option backward.isDefEq.respectTransparency false in
/-- **Per-`U` layer-character agreement for the `i ≤ 0` ℤ-free duality**
(`cf:nakayama-tate-profinite`, `i ≤ 0`; deliverable of `dual-4-3-1-3-2`, feeding
`dual-4-3-1-4`).

At a trivializing finite layer `V` (`U := (trivializingProperty A).ι.obj V`,
`A^U = A` via `V.property`), the theta-side character `thetaLeZeroCts …` — read
through the codomain bridge `codomainDualBridge` (`dual-4-3-1-1`) into the
Pontryagin dual — agrees with the NT-side character
`nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x)` on every `A`-side class
inflated from the layer `U` via `tateProfiniteι`.

Both sides equal `qCircleHom (ofAdd (finiteLayerDualityPairing A C fmC i hi U
(def_U (eSrc x)) yU))`: the theta side via `codomainDualBridge_apply_toMul` +
`dualityPairing_reflection`, the NT side via `aLayerPontryaginDualLeg` +
`aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos` (`dual-4-3-1-2`) +
`finiteLayerDualityPairing_eq_cofinalHomSideNonpos` (`dual-4-3-1-3-1`).  This is
the finite-layer coordinate input the colimit-passage assembly `dual-4-3-1-4`
glues into `⇑e = thetaLeZeroCts …`. -/
-- blueprint.tex cf:nakayama-tate-profinite
-- (per-U layer-character agreement: theta side = NT side at inf(yU), i ≤ 0)
theorem codomainDualBridge_thetaLeZeroCts_apply_layer
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (V : (trivializingProperty A).FullSubcategory)
    (x : Additive ↥(homRepProfiniteGrp A C hlc i hi))
    (yU : ↥(groupCohomology
        (Rep.quotientToInvariants A ((trivializingProperty A).ι.obj V : Subgroup G))
        (2 - i).toNat)) :
    letI := aSideTopology A (2 - i)
    Additive.toMul
        (codomainDualBridge A hA i hi (thetaLeZeroCts A C fmC hCd i hi hlc eSrc x))
        (Multiplicative.ofAdd
          (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega)
            ((trivializingProperty A).ι.obj V)) yU))
      = Additive.toMul (nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x))
          (Multiplicative.ofAdd
            (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega)
              ((trivializingProperty A).ι.obj V)) yU)) := by
  let := aSideTopology A (2 - i)
  -- Abbreviations for the layer `U` and the inflated `A`-side class `inf(yU)`.
  -- (Kept syntactically explicit below so the `rw`s line up with `STEP A`.)
  -- ### Theta side: reduce to the finite-layer pairing value.
  -- `codomainDualBridge_apply_toMul` (evaluation-compatibility, `dual-4-3-1-1`) reads the
  -- bridged theta character into `Circle` via `qCircleHom`; then `thetaLeZeroCts_apply_apply`
  -- + `TateDisc.equiv` cancellation + `dualityPairing_reflection` give the finite-layer pairing.
  have hinner :
      QModZd.equiv (thetaLeZeroCts A C fmC hCd i hi hlc eSrc x
          ((TateDisc.equiv A (2 - i)).symm
            (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega)
              ((trivializingProperty A).ι.obj V)) yU)))
        = finiteLayerDualityPairing A C fmC i hi ((trivializingProperty A).ι.obj V)
            (ModuleCat.Hom.hom
              (tateProfiniteπ (homRep A C) i hi ((trivializingProperty A).ι.obj V)) (eSrc x))
            yU := by
    rw [thetaLeZeroCts_apply_apply, AddEquiv.apply_symm_apply, QModZd.equiv_apply,
      QModZd.ofHom_apply]
    exact dualityPairing_reflection A C fmC hCd i hi
      ((trivializingProperty A).ι.obj V) (eSrc x) yU
  rw [codomainDualBridge_apply_toMul, hinner]
  -- ### NT side: rewrite the whole-object evaluation at `inf(yU)` as the layer restriction
  -- `aLayerPontryaginDualLeg` evaluated at `yU` (colimit inflation legs are the same
  -- coprojection), then apply the layer-coordinate lemma and the reconciliation.
  have h1 : Additive.toMul (nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x))
        (Multiplicative.ofAdd
          (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega)
            ((trivializingProperty A).ι.obj V)) yU))
      = aLayerPontryaginDualLeg A (2 - i) (by omega) ((trivializingProperty A).ι.obj V)
          (Additive.toMul (nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x)))
          (Multiplicative.ofAdd yU) := by
    simp only [aLayerPontryaginDualLeg, PontryaginDual.map_apply, layerHomToMulCont_apply,
      toAdd_ofAdd]
    rfl
  rw [h1, aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos A hA fmC i hi V (eSrc x)]
  -- Both sides are now `qCircleHom (ofAdd (finiteLayerDualityPairing …))`; the two forms
  -- differ only by the reducible identity `homRep A C = (Rep.ihom A).obj C` and the
  -- `V.obj = (trivializingProperty A).ι.obj V` full-subcategory defeq, so `exact` closes.
  exact (finiteLayerDualityPairing_eq_cofinalHomSideNonpos A C hA fmC i hi
    V.obj V.property
    (tateProfiniteπ ((Rep.ihom A).obj C) i hi ((trivializingProperty A).ι.obj V) (eSrc x))
    yU).symm

end TateCohomology
