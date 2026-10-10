/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit


/-!
# General-`A` finite-layer Nakayama–Tate natural isomorphism (`i ≤ 0`)

This is the general-`A` analogue of
`ContinuousCohomology.finiteLayerPontryaginDualNatIso`
(`CFT/ProfiniteCohomology/LayerPontryaginDualNatural.lean`), the layer-wise
Nakayama–Tate duality needed to discharge the `i ≤ 0` regime of
`cf:nakayama-tate-profinite` (`nakayamaTateProfiniteNonpos`,
`class-formations-8-1`).

Fix a profinite group `G`, coefficients `C` with `fm : FormationModule C`, a
discrete `G`-module `A : Rep ℤ G` that is finitely generated and `ℤ`-free
(`[Module.Finite ℤ A] [Module.Free ℤ A]`, `hA : IsDiscrete A`), and a degree
`i ≤ 0` (so `2 - i ≥ 2 ≥ 1`).

## The two finite-layer functors `OpenNormalSubgroup G ⥤ FiniteGrp`

* **Hom-side layer functor.**
  `tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
     (tateProfiniteLayersFinite_homRep A hA fm i hi)`
  sends `U ↦ Ĥⁱ(G/U, Hom(A,C)^U)` (`Multiplicative` of the finite layer,
  finite by finite Nakayama–Tate duality); this is the diagram whose cofiltered
  limit is `homTateProfiniteGrp A hA fm i hi`.

* **A-side layer-dual functor** `aSideLayerDualFunctor A n` (this file, `n : ℕ`,
  `[NeZero n]`) sends `U ↦ (Ĥⁿ(G/U, A^U))ᵛ = PontryaginDual (Multiplicative
  Ĥⁿ(G/U, A^U))`, a covariant functor `OpenNormalSubgroup G ⥤ FiniteGrp` (the
  dual reverses the inflation arrows of the opposite-category `finiteLayerSystem`,
  exactly as `finiteLayerPontryaginDualFunctor`).  Here `Ĥⁿ = Hⁿ` in positive
  degree, so we use `finiteLayerSystem A n` (ordinary cohomology) and instantiate
  at `n = (2 - i).toNat` (`2 - i ≥ 2 ≥ 1`).  This functor is reusable by the
  sibling dual-of-colimit reconciliation `class-formations-8-1-2`.

## Deliverable

* `aSideLayerDualFunctor` : the A-side layer-dual functor `U ↦ (Ĥⁿ(G/U, A^U))ᵛ`,
  plus the layer finiteness `finite_finiteLayerSystem` and the degree bookkeeping
  `neZero_twoSubToNat`.  These are consumed by the cofinal-subsystem `i ≤ 0`
  assembly (`NakayamaTateNonposLimitLeg.lean`, `Reciprocity.lean`).

NOTE (refutation).  The all-`U` object-level iso `layerNakayamaTateIsoComponent`
and its natural iso `layerNakayamaTateNatIso` (formerly the deliverables of
`class-formations-8-1-1-1` / `class-formations-8-1-1-2`, resting on the per-`U`
MulEquiv `class-formations-8-1-1-1-2`) have been **removed**: that per-`U` iso is
FALSE for `U` acting non-trivially on `A`.  The `i ≤ 0` profinite duality is
assembled over the cofinal `A^U = A` subsystem instead; see the elimination note
at the end of this file.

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

/-! ### Finiteness / discreteness of the general-`A` positive-degree layers -/

-- blueprint.tex profinite-cohom:colim — discrete topology on the general-`A` layers
instance instTopFiniteLayerGen (A : Rep ℤ G) (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    TopologicalSpace ↥((finiteLayerSystem A n).obj U) := ⊥

-- blueprint.tex profinite-cohom:colim — the layer topology is discrete
instance instDiscreteFiniteLayerGen (A : Rep ℤ G) (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    DiscreteTopology ↥((finiteLayerSystem A n).obj U) := ⟨rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- Each positive-degree finite layer `Ĥⁿ(G/U, A^U)` (`n ≥ 1`, so `Ĥⁿ = Hⁿ`) of a
finitely generated `A` is **finite**.  `G/U` is finite and `A^U` is finitely
generated over `ℤ`, so the Tate layer is finite (`finite_tateProfiniteLayer`); the
positive-degree comparison `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`)
transports finiteness to the ordinary-cohomology layer `finiteLayerSystem A n`. -/
-- blueprint.tex profinite-cohom:topology (i) (finiteness of the positive-degree layers)
theorem finite_finiteLayerSystem (A : Rep ℤ G) [Module.Finite ℤ A] (n : ℕ) [NeZero n]
    (U : OpenNormalSubgroup G) :
    Finite ↥((finiteLayerSystem A n).obj (op U)) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hfin : Finite ((_root_.tateCohomologyFunctor (n : ℤ)).obj
      (Rep.quotientToInvariants A (U : Subgroup G))) :=
    finite_tateProfiniteLayer A U (n : ℤ)
  have e := (forget (ModuleCat ℤ)).mapIso
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (U : Subgroup G)) n)
  exact Finite.of_equiv _ e.toEquiv

instance instFiniteFiniteLayerGen (A : Rep ℤ G) [Module.Finite ℤ A] (n : ℕ) [NeZero n]
    (U : OpenNormalSubgroup G) : Finite ↥((finiteLayerSystem A n).obj (op U)) :=
  finite_finiteLayerSystem A n U

/-! ### The A-side layer-dual functor `U ↦ (Ĥⁿ(G/U, A^U))ᵛ` -/

/-- **The A-side layer-dual functor** `U ↦ (Ĥⁿ(G/U, A^U))ᵛ` as a covariant functor
`OpenNormalSubgroup G ⥤ FiniteGrp` (`n ≥ 1`, so `Ĥⁿ = Hⁿ`).  Each value is the
Pontryagin dual of the finite discrete layer `Ĥⁿ(G/U, A^U)`
(`instFiniteFiniteLayerGen`); a morphism `U ⟶ K` (i.e. `U ≤ K`) is sent to
`PontryaginDual.map` of the inflation transition `finiteLayerSystem` map (running
`op K ⟶ op U`), dualization reversing the arrow so the diagram is covariant on
`OpenNormalSubgroup G` — matching the direction of `finiteLayerPontryaginDualFunctor`.

Instantiated at `n = (2 - i).toNat` this is the A-side of the layer Nakayama–Tate
duality of `cf:nakayama-tate-profinite` (`i ≤ 0`). -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side layer-dual functor)
-- `@[implicit_reducible]`: a transparent wrapper, `Functor.mk` of `FiniteGrp.of` /
-- `PontryaginDual.map` of known maps (the body of the tagged `aLayerPontryaginDualFunctor`).
@[implicit_reducible]
noncomputable def aSideLayerDualFunctor (A : Rep ℤ G) [Module.Finite ℤ A] (n : ℕ)
    [NeZero n] : OpenNormalSubgroup G ⥤ FiniteGrp where
  obj U := FiniteGrp.of
    (PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U))))
  map {U K} f := FiniteGrp.ofHom
    (PontryaginDual.map
      (layerHomToMulCont ((finiteLayerSystem A n).map f.op))).toMonoidHom
  map_id U := by
    ext χ
    change PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem A n).map (𝟙 U).op) y) = χ y
    simp only [op_id, CategoryTheory.Functor.map_id, layerHomToMulCont_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, ofAdd_toAdd]
  map_comp {U K L} f g := by
    ext χ
    change PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem A n).map (f ≫ g).op) y)
      = χ (layerHomToMulCont ((finiteLayerSystem A n).map f.op)
            (layerHomToMulCont ((finiteLayerSystem A n).map g.op) y))
    congr 1
    simp only [op_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      layerHomToMulCont_apply, LinearMap.coe_comp, Function.comp_apply, toAdd_ofAdd]

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aSideLayerDualFunctor_map_apply (A : Rep ℤ G) [Module.Finite ℤ A]
    (n : ℕ) [NeZero n] {U K : OpenNormalSubgroup G} (f : U ⟶ K)
    (z : PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U)))) :
    (aSideLayerDualFunctor A n).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem A n).map f.op)) z := rfl

/-! ### The layer Nakayama–Tate natural isomorphism -/

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

/-- `NeZero (2 - i).toNat` when `i ≤ 0` (indeed `2 - i ≥ 2`).  Needed to view the
A-side degree `2 - i ≥ 1` through the positive-degree finite-layer machinery. -/
theorem neZero_twoSubToNat {i : ℤ} (hi : i ≤ 0) : NeZero (2 - i).toNat := by
  have h : 1 ≤ (2 - i).toNat := by omega
  exact ⟨by omega⟩

/- **REFUTED + ELIMINATED (i ≤ 0).**  The all-`U` object-level layer
Nakayama–Tate iso `layerNakayamaTateIsoComponent` and its assembled natural iso
`layerNakayamaTateNatIso` (formerly deferred to `class-formations-8-1-1-1` /
`class-formations-8-1-1-2`) have been DELETED.  The per-`U` layer MulEquiv
`Ĥⁱ(G/U, Hom(A,C)^U) ≃* PD Ĥ^{2-i}(G/U, A^U)` for **all** open normal `U`
(`class-formations-8-1-1-1-2`) is FALSE for `U` acting non-trivially on `A`
(verified refutation, `class-formations-8-1-1-1-2-1-1-1-3`: for `Γ=(ℤ/2)²`,
`N=⟨a⟩` faithful, the two sides have mismatched orders).  Per blueprint
`cf:nakayama-tate-profinite` the profinite duality only uses the **cofinal**
subsystem of open normal `U` with `A^U = A`, on which the layer iso is a direct
full-group NT instance over `G/U`.  The `i ≤ 0` profinite iso
(`nakayamaTateProfiniteNonpos`, `Reciprocity.lean`) is now assembled over that
cofinal subsystem via `homTateProfiniteGrpCofinalLimitIso`
(`NakayamaTateNonposLimitLeg.lean`) — the exact mirror of the positive-degree
elimination in `class-formations-8-1-1-1-2-1-3-2`.  The finiteness / layer-dual
functor infrastructure above (`finite_finiteLayerSystem`, `aSideLayerDualFunctor`,
`neZero_twoSubToNat`) is kept: it is consumed by the cofinal route. -/

end ClassFieldTheory
