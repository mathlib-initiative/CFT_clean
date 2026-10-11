/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalHomLayerReductionEquivNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosRelativeNTNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginLimitColimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalTrivializingSubsystem


/-!
# Per-transition intertwining of the cofinal positive-degree layer duality (`i ≥ 2`)

This module states the **pure per-transition intertwining lemma** underlying the
naturality square of `cofinalPosLayerAddNatIso`
(`NakayamaTatePosColimitLeg.lean`, `class-formations-8-1-1-1-2-1-3-1-2-1-1`).

For a morphism `f : V ⟶ W` of the opposite trivializing subsystem
`((trivializingProperty A).FullSubcategory)ᵒᵖ` (so both `V.unop.obj`, `W.unop.obj`
trivialize `A`), the additive form of the per-`U` cofinal layer Nakayama–Tate
`MulEquiv` `cofinalHomSidePosLayerPontryaginEquiv` (`CofinalLayerHomTNPos.lean`)
intertwines

* on the **source** (Hom) side, the finite-layer inflation transition
  `(finiteLayerSystem (Hom A C) i.toNat).map ((trivializingProperty A).ι.op.map f)`
  reinterpreted in `AddCommGrpCat`, and
* on the **target** (dualized A) side, the deflation-dual transition
  `(layerPontryaginDualFunctor A (2-i) _).map ((trivializingProperty A).ι.op.map f)`.

This is the **residual mathematical content** obtained after the naturality square
of `cofinalPosLayerAddNatIso` has been reduced (verified by `lake build` via a
`simp` glue that discharges all the `AddCommGrpCat`/`NatIso`/`Additive`/`MulEquiv`
packaging) to the underlying `AddEquiv` intertwining stated here.  Because both
endpoints trivialize `A`, this is genuinely provable — it is the
inflation/corestriction projection-formula square of finite Nakayama–Tate
(`TateCohomology.tn_nakayama_tate_naturality`) between two trivializing quotients,
reconciled through the Pontryagin/`CharacterModule` bridge — and does **not**
consume the refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`.

The proof is deferred to `class-formations-8-1-1-1-2-1-3-1-2-1-1-1`.  The suggested
route mirrors the all-`U` per-factor decomposition
(`homSidePosLayerReductionEquiv` / `homSidePosLayerRelativeNTEquiv` /
`homSidePosLayerASideEquiv` naturality, `LayerHomTNPosPerU*.lean`) but on the
trivializing subsystem the reduction group is `W = U.unop` itself (Noether-III
collapses to the identity), so the per-factor squares are considerably simpler.

Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

omit [TotallyDisconnectedSpace G] in
/-- **STEP 1: multiplicative per-`U` cofinal layer Nakayama–Tate naturality**
(`i ≥ 2`).  Mirror of the all-`U` `homSidePosLayerPontryaginEquiv_naturality`, but
on the cofinal trivializing subsystem.  For a transition `f : U ⟶ K` in
`(OpenNormalSubgroup G)ᵒᵖ` whose endpoints trivialize `A`, the bundled cofinal
equiv `cofinalHomSidePosLayerPontryaginEquiv` intertwines the finite-layer
inflation transition (source) with the honest deflation-dual transition
`PontryaginDual.map (layerHomToMulCont ((tateProfiniteDiagram A (2-i)).map f.unop))`
(target).

Proved by rewriting through the `_apply` characterization
(`cofinalHomSidePosLayerPontryaginEquiv_apply`) at both endpoints and chaining the
three per-factor squares: the reduction factor
(`cofinalHomSidePosLayerReductionEquiv_naturality`), the relative Nakayama–Tate
factor (`cofinalHomSidePosLayerRelativeNTEquiv_naturality`), and the A-side
dualization factor (`cofinalHomSidePosLayerASideEquiv_naturality`). -/
-- blueprint.tex cf:nakayama-tate-profinite (multiplicative per-`U` cofinal NT naturality, `i ≥ 2`)
theorem cofinalHomSidePosLayerPontryaginEquiv_naturality (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) (hAK : IsFixedBy A (K.unop : Subgroup G))
    (x : Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)) :
    cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi K hAK
        ((((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map f).hom.toAddMonoidHom
          |>.toMultiplicative) x)
      = PontryaginDual.map
          (layerHomToMulCont ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))
          (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi U hAU x) := by
  rw [cofinalHomSidePosLayerPontryaginEquiv_apply,
    cofinalHomSidePosLayerReductionEquiv_naturality A C fm i hi f hAU hAK,
    cofinalHomSidePosLayerRelativeNTEquiv_naturality A fm i hi f hAU,
    cofinalHomSidePosLayerASideEquiv_naturality A i hi f,
    cofinalHomSidePosLayerPontryaginEquiv_apply]
  rfl

set_option maxRecDepth 4000 in
omit [TotallyDisconnectedSpace G] in
/-- **Per-transition intertwining of the cofinal positive-degree layer duality**
(`i ≥ 2`).  For a morphism `f : V ⟶ W` of the opposite trivializing subsystem, the
additive form of the per-`U` cofinal layer Nakayama–Tate `MulEquiv`
`cofinalHomSidePosLayerPontryaginEquiv` intertwines the source-side finite-layer
inflation transition with the target-side deflation-dual transition.  This is the
element-level residual of the `cofinalPosLayerAddNatIso` naturality square after
the categorical/bridge packaging has been discharged. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, cofinal per-transition intertwining)
theorem cofinalPosLayerTransitionNaturality (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {V W : ((trivializingProperty A).FullSubcategory)ᵒᵖ} (f : V ⟶ W)
    (x : ↥(((trivializingProperty A).ι.op ⋙
        finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat).obj V)) :
    (MulEquiv.toAdditiveRight (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
        (Opposite.op W.unop.obj) W.unop.property))
      ((ConcreteCategory.hom ((forget₂ (ModuleCat ℤ) AddCommGrpCat).map
          ((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map
            ((trivializingProperty A).ι.op.map f)))) x)
      = (ConcreteCategory.hom ((layerPontryaginDualFunctor A (2 - i) (by omega)).map
          ((trivializingProperty A).ι.op.map f)))
          ((MulEquiv.toAdditiveRight (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
              (Opposite.op V.unop.obj) V.unop.property)) x) := by
  -- STEP 2: bridge the STEP 1 multiplicative identity to the additive/`AddCommGrpCat`
  -- residual.  The source-side finite-layer inflation and the target-side
  -- deflation-dual functor both unfold to `Multiplicative`/`Additive` transport of
  -- the same underlying maps, so the STEP 1 identity, pushed through `Additive.ofMul`,
  -- is the goal up to that (Mathlib-only) packaging.
  have key := cofinalHomSidePosLayerPontryaginEquiv_naturality A hA fm i hi
    ((trivializingProperty A).ι.op.map f) V.unop.property W.unop.property
    (Multiplicative.ofAdd x)
  exact congrArg Additive.ofMul key


end ClassFieldTheory
