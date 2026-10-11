/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTatePosColimitLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginColimitLimitGeneral


/-!
# NT-side positive-degree layer coordinate bridge (`cf:nakayama-tate-profinite`, `i ≥ 2`)

This module is the `i ≥ 2` analogue of the nonpositive-degree STEP A cone-leg lemma
`aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos`
(`CFT/ClassFormations/Reciprocity.lean`), for the coordinate-agreement bridge
`dual-4-3-3-2` (`CFT/Duality/CoordinateAgreementPos.lean`).

## Why the coordinate reading is a *colimit injection*, not a limit projection

The nonpositive-degree STEP A reads the layer-`U` coordinate of
`nakayamaTateProfiniteNonpos` by *projecting*: the Hom-side (`i ≤ 0`) is a cofiltered
**limit**, so it has projections `tateProfiniteπ`, and the `A`-side dual (degree
`2 - i ≥ 2`, a **colimit**) has dual **limit** projections `aLayerPontryaginDualLeg`.

In the `i ≥ 2` regime **both regimes flip**:

* the Hom-side `Ĥⁱ(G, Hom(A,C))` (`i ≥ 1`) is the filtered inflation **colimit**
  `colimit (finiteLayerSystem (Hom A C) i.toNat)`, whose layer legs are the
  *injections* `aColimitLayerιHom (Hom A C) i _ U`, **not** projections
  (`tateProfiniteπ (Hom A C) i` requires `i ≤ 0` and does not typecheck for `i ≥ 2`);
* the `A`-side degree `2 - i ≤ 0` group `Ĥ^{2-i}(G, A)` is a compact **limit**, so its
  Pontryagin dual is a filtered **colimit** `colimit (layerPontryaginDualFunctor A
  (2 - i) _)`, whose layer legs are the *injections*
  `colimit.ι (layerPontryaginDualFunctor A (2 - i) _)`, **not** the limit projections
  `aLayerPontryaginDualLeg A (2 - i)` (which requires `1 ≤ 2 - i` and does not
  typecheck for `i ≥ 2`).

Hence the faithful `i ≥ 2` coordinate bridge is a **colimit-injection intertwining**
of `nakayamaTatePosColimitLeg` (the `e1 ∘ e2` colimit leg of
`nakayamaTateProfinitePosAddEquiv`): the Hom-side layer injection at `U`, transported
through `nakayamaTatePosColimitLeg`, equals the `A`-side dual layer injection at `U`
precomposed with the per-`U` cofinal layer Nakayama–Tate `MulEquiv`
`cofinalHomSidePosLayerPontryaginEquiv` (which is exactly the object component of the
natural iso `cofinalPosLayerAddNatIso` that `homLayerColimitDualEquiv` pushes through
the colimit).  This is the pos analogue of the nonpos cone-leg laws
(`val_homTateProfiniteGrpCofinalLimitIso_hom` / `limitπ_homTateContinuousAddEquiv`);
it is pure colimit bookkeeping, no new mathematics.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **NT-side positive-degree layer coordinate bridge (`i ≥ 2`).**  For an object `V`
of the cofinal trivializing subcategory (`U := (trivializingProperty A).ι.obj V`, so
`A^U = A` via `V.property`) and a finite-layer element `y` of `Ĥⁱ(G/U, Hom(A,C)^U)`,
the colimit-leg law of `nakayamaTatePosColimitLeg`: injecting `y` into the Hom-side
Tate colimit via `aColimitLayerιHom` and transporting through the colimit leg
`nakayamaTatePosColimitLeg` equals injecting into the `A`-side dual colimit
(`colimit.ι (layerPontryaginDualFunctor A (2 - i) _)`) the per-`U` cofinal layer
Nakayama–Tate dual `cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) V.property`
of `y`.

This is the `i ≥ 2` analogue of
`aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos`, expressed with the correct
colimit-injection legs (see the module docstring for why the naive limit-projection
mirror is not type-correct in this regime).

Proof route (pure colimit bookkeeping):
`nakayamaTatePosColimitLeg = homTatePosColimitEquiv.trans homLayerColimitDualEquiv`.
* `homTatePosColimitEquiv` (`eqToIso (tateProfinite_of_pos …)`) sends
  `(aColimitLayerιHom (Hom A C) i _ U).hom y` to `colimit.ι (finiteLayerSystem …) (op U) y`
  (the two `eqToHom`s cancel);
* `homLayerColimitDualEquiv` is `homColimitForgetEquiv` (`ι_preservesColimitIso_hom`)
  followed by `(Functor.Final.colimitIso (trivializingProperty A).ι.op …).symm`
  (`ι_colimitIso_inv` at `X = op V`, using `(trivializingProperty A).ι.op.obj (op V) = op U`),
  `HasColimit.isoOfNatIso (cofinalPosLayerAddNatIso …)`
  (`HasColimit.isoOfNatIso_ι_hom`, whose component at `op V` is
  `cofinalPosLayerAddIsoComponent`, i.e. `cofinalHomSidePosLayerPontryaginEquiv`), and
  `Functor.Final.colimitIso (trivializingProperty A).ι.op (layerPontryaginDualFunctor …)`
  (`ι_colimitIso_hom`), landing on `colimit.ι (layerPontryaginDualFunctor …) (op U)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (STEP A pos analogue: layer-U injection, i ≥ 2)
-- Length (~85 lines): necessary only in its bookkeeping — each of the five steps `hE`, `hf`, `hg`,
-- `hh2`, `hk` is a one-line lemma application (`ι_preservesColimitIso_hom`, `ι_colimitIso_inv`,
-- `ι_isoOfNatIso_hom`, `ι_colimitIso_hom`) whose statement must restate the long colimit
-- objects so the final `rw` chain matches. The one extractable piece, the component law of
-- `cofinalPosLayerAddNatIso` used by `hh2`, was extracted beside the definition
-- (`cofinalPosLayerAddNatIso_hom_app`, `cofinalPosLayerAddIsoComponent_hom_apply`). The
-- construction (`nakayamaTatePosColimitLeg` as a `trans` of four equivs) is the natural one and
-- the strategy is direct, not circular.
theorem nakayamaTatePosColimitLeg_aColimitLayerιHom
    (hA : IsDiscrete A) (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (V : (trivializingProperty A).FullSubcategory)
    (y : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj
        (op ((trivializingProperty A).ι.obj V)))) :
    nakayamaTatePosColimitLeg A hA fm i hi
        ((aColimitLayerιHom ((Rep.ihom A).obj C) i (by omega)
            ((trivializingProperty A).ι.obj V)).hom y)
      = (colimit.ι (layerPontryaginDualFunctor A (2 - i) (by omega))
            (op ((trivializingProperty A).ι.obj V))).hom
          (MulEquiv.toAdditiveRight
            (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
              (op ((trivializingProperty A).ι.obj V)) V.property) y) := by
  -- `trivializingProperty_ι_op_final` is stated for `Rep k G`, so its finiteness hypothesis is over
  -- `AddCommGroup.toIntModule`; ours is over `A.hV2` (the default since Mathlib #44219).
  have : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ A) using 2
    exact Subsingleton.elim _ _
  have := trivializingProperty_ι_op_final A hA
  -- Element-level cancellation of the two `tateProfinite_of_pos` `eqToHom` casts.
  have hcancel : ∀ {M N : ModuleCat.{0} ℤ} (hmn : M = N) (a : N),
      (eqToIso hmn).toLinearEquiv.toAddEquiv ((eqToHom hmn.symm).hom a) = a := by
    intro M N hmn a; subst hmn; simp
  -- `e1`: the Hom-side colimit identification carries the layer injection
  -- `aColimitLayerιHom` to the plain colimit injection `colimit.ι` (the two
  -- `eqToHom`s of `tateProfinite_of_pos` cancel).
  have hE : (homTatePosColimitEquiv A i hi)
        ((aColimitLayerιHom ((Rep.ihom A).obj C) i (by omega)
          ((trivializingProperty A).ι.obj V)).hom y)
      = (colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)
          (op ((trivializingProperty A).ι.obj V))).hom y := by
    rw [aColimitLayerιHom, homTatePosColimitEquiv, ModuleCat.hom_comp, LinearMap.comp_apply,
      hcancel]
  -- `e2` step 1 (`homColimitForgetEquiv`, `ι_preservesColimitIso_hom`): the forgetful
  -- functor carries the `ModuleCat` colimit injection to the `AddCommGrpCat` one
  -- (`forget₂` acts identically on carriers, so this is defeq bookkeeping).
  have hf : (preservesColimitIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)
          (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)).addCommGroupIsoToAddEquiv
        ((colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)
          (op ((trivializingProperty A).ι.obj V))).hom y)
      = (colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat)
          (op ((trivializingProperty A).ι.obj V))).hom y :=
    ConcreteCategory.congr_hom
      (ι_preservesColimitIso_hom (forget₂ (ModuleCat ℤ) AddCommGrpCat)
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)
        (op ((trivializingProperty A).ι.obj V))) y
  -- `e2` step 2 (`ι_colimitIso_inv`): transfer to the colimit over the cofinal index.
  have hg : (Functor.Final.colimitIso (trivializingProperty A).ι.op
          (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
            forget₂ (ModuleCat ℤ) AddCommGrpCat)).symm.addCommGroupIsoToAddEquiv
        ((colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
            forget₂ (ModuleCat ℤ) AddCommGrpCat)
          (op ((trivializingProperty A).ι.obj V))).hom y)
      = (colimit.ι ((trivializingProperty A).ι.op ⋙
          (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
            forget₂ (ModuleCat ℤ) AddCommGrpCat)) (op V)).hom y :=
    ConcreteCategory.congr_hom
      (Functor.Final.ι_colimitIso_inv (trivializingProperty A).ι.op
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat) (op V)) y
  -- `e2` step 3 (`isoOfNatIso_ι_hom` + component of `cofinalPosLayerAddNatIso`): the
  -- cofinal layer Nakayama–Tate natural iso sends the Hom-side injection to the
  -- A-side injection precomposed with `cofinalHomSidePosLayerPontryaginEquiv`.
  have hh2 : (HasColimit.isoOfNatIso
          (cofinalPosLayerAddNatIso A hA fm i hi)).addCommGroupIsoToAddEquiv
        ((colimit.ι ((trivializingProperty A).ι.op ⋙
            (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
              forget₂ (ModuleCat ℤ) AddCommGrpCat)) (op V)).hom y)
      = (colimit.ι ((trivializingProperty A).ι.op ⋙
          layerPontryaginDualFunctor A (2 - i) (by omega)) (op V)).hom
          ((MulEquiv.toAdditiveRight
            (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
              (op ((trivializingProperty A).ι.obj V)) V.property)) y) := by
    refine Eq.trans (ConcreteCategory.congr_hom
      (HasColimit.ι_isoOfNatIso_hom (cofinalPosLayerAddNatIso A hA fm i hi) (op V)) y) ?_
    rw [CategoryTheory.comp_apply, cofinalPosLayerAddNatIso_hom_app,
      cofinalPosLayerAddIsoComponent_hom_apply]
    simp only [Opposite.unop_op, ObjectProperty.ι_obj]
  -- `e2` step 4 (`ι_colimitIso_hom`): land on the full-index A-side injection.
  have hk : (Functor.Final.colimitIso (trivializingProperty A).ι.op
          (layerPontryaginDualFunctor A (2 - i) (by omega))).addCommGroupIsoToAddEquiv
        ((colimit.ι ((trivializingProperty A).ι.op ⋙
            layerPontryaginDualFunctor A (2 - i) (by omega)) (op V)).hom
          ((MulEquiv.toAdditiveRight
            (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
              (op ((trivializingProperty A).ι.obj V)) V.property)) y))
      = (colimit.ι (layerPontryaginDualFunctor A (2 - i) (by omega))
          (op ((trivializingProperty A).ι.obj V))).hom
          ((MulEquiv.toAdditiveRight
            (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
              (op ((trivializingProperty A).ι.obj V)) V.property)) y) :=
    ConcreteCategory.congr_hom
      (Functor.Final.ι_colimitIso_hom (trivializingProperty A).ι.op
        (layerPontryaginDualFunctor A (2 - i) (by omega)) (op V))
      ((MulEquiv.toAdditiveRight
        (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
          (op ((trivializingProperty A).ι.obj V)) V.property)) y)
  -- Assemble the colimit-injection intertwining.
  rw [nakayamaTatePosColimitLeg, AddEquiv.trans_apply, hE, homLayerColimitDualEquiv]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, homColimitForgetEquiv,
    hf, hg, hh2, hk]

end ClassFieldTheory
