/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNNatural


/-!
# General-`A` finite-layer Nakayama–Tate natural isomorphism (`i ≥ 2`, colimit side)

This is the **positive-degree (inflation/colimit)** transpose of
`ClassFieldTheory.layerNakayamaTateNatIso`
(`CFT/ClassFormations/LayerHomTNNatural.lean`, `i ≤ 0`), the layer-wise
Nakayama–Tate duality needed to discharge the `i ≥ 2` regime of
`cf:nakayama-tate-profinite` (`nakayamaTateProfinitePosAddEquiv`,
`class-formations-8-3-1`).

Fix a profinite group `G`, coefficients `C` with `fm : FormationModule C`, a
discrete `G`-module `A : Rep ℤ G` that is finitely generated and `ℤ`-free
(`[Module.Finite ℤ A] [Module.Free ℤ A]`, `hA : IsDiscrete A`), and a degree
`2 ≤ i` (so the A-side degree `2 - i ≤ 0`).

Whereas in the `i ≤ 0` sibling the finite-layer isos assemble along a cofiltered
(deflation/res) **limit**, here — since the Hom-side degree `i ≥ 2 ≥ 1` is
positive — they assemble along a filtered (inflation/cor) **colimit**.  Both
finite-layer functors are therefore indexed by the *opposite* category
`(OpenNormalSubgroup G)ᵒᵖ`, matching the index of `finiteLayerSystem`, whose
filtered colimit over `(OpenNormalSubgroup G)ᵒᵖ` is `tateProfinite (Hom A C) i`
(`profinite-cohom:colim`, `tateProfinite_of_pos`).

## The two finite-layer functors `(OpenNormalSubgroup G)ᵒᵖ ⥤ FiniteGrp`

* **Hom-side layer functor** `homSidePosFiniteLayerFunctor M n hfin` (this file):
  the lift to `FiniteGrp` of the inflation direct system
  `finiteLayerSystem M n : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat ℤ`
  (`M = Hom(A,C)`, `n = i.toNat`, positive degree so `Ĥⁿ = Hⁿ`), taken
  multiplicatively so it lands in `FiniteGrp`.  Finiteness of the internal-hom
  layers `Ĥⁱ(G/U, Hom(A,C)^U)` is supplied abstractly by `hfin` (deferred to the
  positive-degree finite Nakayama–Tate finiteness `finite_homSidePosFiniteLayer`).
  Its filtered colimit is `tateProfinite (Hom A C) i` via `tateProfinite_of_pos`.

* **A-side layer-dual functor** `aSidePosLayerDualFunctor A j hj` (this file,
  `j ≤ 0`): sends `U ↦ (Ĥʲ(G/U, A^U))ᵛ = PontryaginDual (Multiplicative
  Ĥʲ(G/U, A^U))`, the Pontryagin dual of the finite discrete layer
  `Ĥʲ(G/U, A^U)` (nonpositive degree `j`, the deflation Tate layer
  `tateProfiniteDiagram A j hj`).  Dualization reverses the deflation arrows of
  `tateProfiniteDiagram` (which is covariant on `OpenNormalSubgroup G`), so the
  dual diagram runs covariantly on `(OpenNormalSubgroup G)ᵒᵖ` — the same
  direction as the Hom-side layer functor.  Instantiated at `j = 2 - i ≤ 0` this
  is the A-side of the layer Nakayama–Tate duality of `cf:nakayama-tate-profinite`
  (`i ≥ 2`).

## Deliverable (this file supplies the two finite-layer functors)

The object-level component `layerNakayamaTatePosIsoComponent`
(`Ĥⁱ(G/U, Hom(A,C)^U) ≅ (Ĥ^{2-i}(G/U, A^U))ᵛ`, `class-formations-8-3-1-1-1`) and
the packaged `NatIso` `layerNakayamaTatePosNatIso`
(`class-formations-8-3-1-1-2`) are stated in the downstream module
`ClassFieldTheory.LayerHomTNPosPerU`: the component is the `FiniteGrp`
packaging of the per-`U` `MulEquiv` `homSidePosLayerPontryaginEquiv` defined
there, so placing it downstream avoids an import cycle.

The positive-degree finiteness of the internal-hom layers
`finite_homSidePosFiniteLayer` is deferred to `class-formations-8-3-1-1-3` (the
`i ≤ 0` route `tateProfiniteLayersFinite_homRep` does not cover `i ≥ 1`).

All statements carry the `[Module.Finite ℤ A]` / `[Module.Free ℤ A]` hypotheses
exactly, as demanded by the parent task.  This module lives in the
`ClassFormations` part and imports no `CFT/Duality/` module, avoiding the import
cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### Discreteness / finiteness of the nonpositive-degree deflation Tate layers -/

-- blueprint.tex profinite-cohom:topology (i) — discrete topology on the A-side layers
instance instTopTateProfiniteLayer (A : Rep ℤ G) (j : ℤ) (hj : j ≤ 0)
    (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U) := ⊥

-- blueprint.tex profinite-cohom:topology (i) — the A-side layer topology is discrete
instance instDiscreteTateProfiniteLayer (A : Rep ℤ G) (j : ℤ) (hj : j ≤ 0)
    (U : OpenNormalSubgroup G) :
    DiscreteTopology ↥((tateProfiniteDiagram A j hj).obj U) := ⟨rfl⟩

/-- Each nonpositive-degree deflation layer `Ĥʲ(G/U, A^U)` (`j ≤ 0`) of a finitely
generated `A` is **finite** (`finite_tateProfiniteLayer`). -/
-- blueprint.tex profinite-cohom:topology (i) (finiteness of the nonpositive-degree layers)
instance instFiniteTateProfiniteLayer (A : Rep ℤ G) [Module.Finite ℤ A] (j : ℤ)
    (hj : j ≤ 0) (U : OpenNormalSubgroup G) :
    Finite ↥((tateProfiniteDiagram A j hj).obj U) :=
  finite_tateProfiniteLayer A U j

/-! ### The A-side layer-dual functor `U ↦ (Ĥʲ(G/U, A^U))ᵛ` (`j ≤ 0`) -/

/-- **The A-side layer-dual functor** `U ↦ (Ĥʲ(G/U, A^U))ᵛ` as a covariant functor
`(OpenNormalSubgroup G)ᵒᵖ ⥤ FiniteGrp` (`j ≤ 0`).  Each value is the Pontryagin
dual of the finite discrete deflation layer `Ĥʲ(G/U, A^U)`
(`instFiniteTateProfiniteLayer`); a morphism `f : U ⟶ K` of `(OpenNormalSubgroup
G)ᵒᵖ` (i.e. `f.unop : K.unop ⟶ U.unop`) is sent to `PontryaginDual.map` of the
deflation transition `tateProfiniteDiagram` map, dualization reversing the arrow
so the diagram is covariant on `(OpenNormalSubgroup G)ᵒᵖ` — matching the direction
of the Hom-side layer functor.

Instantiated at `j = 2 - i ≤ 0` this is the A-side of the layer Nakayama–Tate
duality of `cf:nakayama-tate-profinite` (`i ≥ 2`). -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side layer-dual functor, `i ≥ 2`)
-- `@[implicit_reducible]`: `Functor.mk` of known objects (`FiniteGrp.of` of the Pontryagin
-- duals of the layers) and known maps (`PontryaginDual.map` of the layer maps); laws are Props.
@[implicit_reducible]
noncomputable def aSidePosLayerDualFunctor (A : Rep ℤ G) [Module.Finite ℤ A] (j : ℤ)
    (hj : j ≤ 0) : (OpenNormalSubgroup G)ᵒᵖ ⥤ FiniteGrp where
  obj U := FiniteGrp.of
    (PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U.unop)))
  map {U K} f := FiniteGrp.ofHom
    (PontryaginDual.map
      (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.unop))).toMonoidHom
  map_id U := by
    ext χ
    change PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U.unop)) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((tateProfiniteDiagram A j hj).map (𝟙 U).unop) y) = χ y
    simp only [unop_id, CategoryTheory.Functor.map_id, layerHomToMulCont_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, ofAdd_toAdd]
  map_comp {U K L} f g := by
    ext χ
    change PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U.unop)) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((tateProfiniteDiagram A j hj).map (f ≫ g).unop) y)
      = χ (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.unop)
            (layerHomToMulCont ((tateProfiniteDiagram A j hj).map g.unop) y))
    congr 1
    simp only [unop_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      layerHomToMulCont_apply, LinearMap.coe_comp, Function.comp_apply, toAdd_ofAdd]

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aSidePosLayerDualFunctor_map_apply (A : Rep ℤ G) [Module.Finite ℤ A]
    (j : ℤ) (hj : j ≤ 0) {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (z : PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U.unop))) :
    (aSidePosLayerDualFunctor A j hj).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.unop)) z := rfl

/-! ### The Hom-side positive-degree finite-layer functor -/

/-- **The Hom-side positive-degree finite-layer functor** `U ↦ Ĥⁿ(G/U, M^U)` as a
functor `(OpenNormalSubgroup G)ᵒᵖ ⥤ FiniteGrp` (`n ≥ 1`, so `Ĥⁿ = Hⁿ`), the lift
of the inflation direct system `finiteLayerSystem M n` to finite discrete groups:
each layer is taken multiplicatively (`Multiplicative`) and is finite by the
supplied per-layer finiteness `hfin`, with the inflation transition maps the
multiplicative reinterpretation (`AddMonoidHom.toMultiplicative`) of the additive
`ModuleCat ℤ` transition maps.

Its filtered colimit over `(OpenNormalSubgroup G)ᵒᵖ` is `tateProfinite M i`
(`M = Hom(A,C)`, `n = i.toNat`, `tateProfinite_of_pos`).  Finiteness is passed as
a hypothesis because for `M = Hom(A,C)` (not finitely generated over `ℤ`) it comes
from finite Nakayama–Tate duality, not from `[Module.Finite ℤ M]`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side positive-degree layer functor, `i ≥ 2`)
noncomputable def homSidePosFiniteLayerFunctor (M : Rep ℤ G) (n : ℕ)
    (hfin : ∀ U : (OpenNormalSubgroup G)ᵒᵖ, Finite ↥((finiteLayerSystem M n).obj U)) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ FiniteGrp where
  obj U :=
    haveI := hfin U
    FiniteGrp.of (Multiplicative ↥((finiteLayerSystem M n).obj U))
  map {U K} f :=
    haveI := hfin U
    haveI := hfin K
    FiniteGrp.ofHom (((finiteLayerSystem M n).map f).hom.toAddMonoidHom.toMultiplicative)
  map_id U := by
    have := hfin U
    ext x
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rfl
  map_comp {U K L} f g := by
    have := hfin U
    have := hfin K
    have := hfin L
    ext x
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    rfl

/-! ### The layer Nakayama–Tate natural isomorphism (`i ≥ 2`) -/

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Positive-degree finiteness of the internal-hom finite layers**
(`cf:nakayama-tate-profinite`, finiteness of the finite layers, `i ≥ 2`).  For a
profinite group `G`, a discrete `G`-module `A` finitely generated and `ℤ`-free,
coefficients `C` with a `FormationModule` structure, and `2 ≤ i`, every positive
degree finite layer `Ĥⁱ(G/U, Hom(A,C)^U) = Hⁱ(G/U, Hom(A,C)^U)` is finite.

This is the positive-degree analogue of `tateProfiniteLayersFinite_homRep` (which
covers only `i ≤ 0`); it follows from finite Nakayama–Tate duality
(`tn_nakayama_tate_finite`, valid in every degree) at the finite quotient `G/U`,
via the same `N`-fixed relative reduction, plus the positive-degree comparison
`Ĥⁱ ≅ Hⁱ` (`tateCohomologyIsoGroupCohomology`).  Proof deferred to
`class-formations-8-3-1-1-3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (finiteness of the finite layers, `i ≥ 2`)
theorem finite_homSidePosFiniteLayer (hA : IsDiscrete A) (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Finite ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U) := by
  classical
  -- `i.toNat ≠ 0` since `2 ≤ i`; needed for the positive-degree comparison `Ĥⁿ ≅ Hⁿ`.
  have : NeZero i.toNat := ⟨by omega⟩
  have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  -- Step 1: finiteness of the finite **Tate** layer `Θⁱ(G/U, Hom(A,C)^U)` in every
  -- degree (degree-general finite Nakayama–Tate finiteness, `finite_tateLayer_homRep`).
  have hTate : Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G))) :=
    finite_tateLayer_homRep A hA fm i U.unop
  -- Recast the degree along `(↑i.toNat : ℤ) = i`.
  have : Finite (_root_.tateCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) (i.toNat : ℤ)) := by
    rw [hcast]; exact hTate
  -- Step 2: transport across the positive-degree comparison `Ĥⁿ ≅ Hⁿ`
  -- (`tateCohomologyIsoGroupCohomology`), landing on `finiteLayerSystem`
  -- (= `groupCohomology`) rather than the Tate functor.
  exact Finite.of_equiv _
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G))
        i.toNat).toLinearEquiv.toEquiv

/-!
### Layer Nakayama–Tate object iso and natural iso

The object-level component `layerNakayamaTatePosIsoComponent` (proof
`class-formations-8-3-1-1-1`) and the packaged natural iso
`layerNakayamaTatePosNatIso` (naturality `class-formations-8-3-1-1-2`) live
downstream in `ClassFieldTheory.LayerHomTNPosPerU`, since the component
packages the per-`U` `MulEquiv` `homSidePosLayerPontryaginEquiv` defined there
(which in turn depends on `FiniteNakayamaTatePontryagin`).  Keeping them there
avoids an import cycle between this file (which supplies the two finite-layer
functors) and the per-`U` `MulEquiv`.
-/

end ClassFieldTheory
