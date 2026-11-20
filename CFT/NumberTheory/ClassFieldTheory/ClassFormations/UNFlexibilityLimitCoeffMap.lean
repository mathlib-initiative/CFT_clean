/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCompositeZero


/-!
# Part 9: coefficient-functoriality of the faithful `\UN` flexibility limit

Task `class-formations-6-1-3-1`.  This module supplies the coefficient-naturality
infrastructure for the faithful `\UN` flexibility limit
(`UNFlexibleFamily.flexibilityLimit`, `UNFlexibleFamily.lean`): the induced
coefficient maps on flexibility limits and their projection-compatibility
lemmas, on both the source (`A → A''`) and residual (`A' → A`) sides of a
left-exact sequence `0 → A' →ⁱ A →ʲ A''`.

It is a prerequisite for `class-formations-6-1-3` (the projection-naturality
bridge feeding `class-formations-6-1`).

## Structure of the module

The formal *assembly* of a coefficient map on flexibility limits from a family of
layer maps that commute with the modified-deflation transitions is fully proved
here, generically, once and for all:

* `flexibilityLimitCoeffNatTrans` — the natural transformation of
  `flexibilityDiagram`s built from a layerwise coefficient family satisfying the
  transition-naturality square;
* `flexibilityLimitCoeffMapOfLayers` — the induced map on flexibility limits,
  `limMap` of that natural transformation;
* `flexibilityLimitCoeffMapOfLayers_π` — its projection compatibility
  (`limMap_π`).

The two *coefficient-naturality squares* that these assembly lemmas consume are
the honest mathematical content of coefficient-functoriality of the modified
deflation `restrictedDeflationTransition`:

* the source-side square `unNormImageRepHom_comm_transition` (the layer
  coefficient map `(unSurjColumn A A'' j U).g = unNormImageRepHom` commutes with
  the `\UN` transitions), and
* the residual-side square `unSurjColumnResidualCoeff_comm_transition` (the layer
  inclusion f-map `(unSurjColumn A A'' j U).f`, threaded through
  `unSurjColumnResidualLayerIso` into the faithful residual family coordinates).

Both squares are the naturality of the (modified) deflation transition in the
coefficient argument; their proofs are deferred to the children
`class-formations-6-1-3-1-1` (source) and `class-formations-6-1-3-1-2`
(residual), each stated faithfully here and consumed by the induced maps.

## Main definitions

* `unFlexibilityLimitCoeffMap` — the induced coefficient map
  `(unUnivNormFamily A).flexibilityLimit n hn ⟶
   (unUnivNormFamily A'').flexibilityLimit n hn` (source side, `n ≤ -1`), with
  projection compatibility `unFlexibilityLimitCoeffMap_π`.
* `unFlexibilityLimitCoeffMapResidual` — the induced coefficient map
  `(unResidualFamily A' A A'' i j hij).flexibilityLimit (n+1) hn1 ⟶
   (unUnivNormFamily A).flexibilityLimit (n+1) hn1` (residual side), with
  projection compatibility `unFlexibilityLimitCoeffMapResidual_π`, in exactly the
  coordinates the trailing leg of `class-formations-6-1-2-2` fact 2
  (`unSurjColumnδFlex'_comp_fmap`) consumes.

## Reuse

`unNormImageRepHom` / `unSurjColumn` (`UNSurjectivityColumn.lean`);
`UNFlexibleFamily.transition` / `.flexibilityDiagram` / `.flexibilityLimit` /
`.flexibilityLimitπ` (`UNFlexibleFamily.lean`);
`unSurjColumnResidualLayerIso` (`UNSurjectivityColumnLayerIso.lean`);
`CategoryTheory.Limits.limMap` / `limMap_π`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Generic assembly: a coefficient map on flexibility limits -/

/-- **The natural transformation of flexibility diagrams induced by a layerwise
coefficient family.**  Given two faithful flexible families `F : UNFlexibleFamily
A` and `F' : UNFlexibleFamily A'`, a degree `i ≤ -1`, and a family of layer
coefficient maps `φ U : Θⁱ(G/U, F.A(U)) ⟶ Θⁱ(G/U, F'.A(U))` that commutes with
the modified-deflation transitions of the two families (`hφ`), the `φ`'s assemble
into a natural transformation of the inverse systems
`F.flexibilityDiagram i hi ⟹ F'.flexibilityDiagram i hi`. -/
-- blueprint.tex cf:flexibility (coefficient natural transformation of the flexibility diagram)
-- Transparent wrapper (a `NatTrans` literal of the given legs):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def flexibilityLimitCoeffNatTrans {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A') (i : ℤ) (hi : i ≤ -1)
    (φ : ∀ U : OpenNormalSubgroup G,
      (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
        (tateCohomologyFunctor i).obj (F'.residualRep U))
    (hφ : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
      F.transition h i hi ≫ φ U = φ V ≫ F'.transition h i hi) :
    F.flexibilityDiagram i hi ⟶ F'.flexibilityDiagram i hi where
  app U := φ U
  naturality {_V _U} f := hφ (leOfHom f)

/-- **The coefficient map on flexibility limits** induced by a layerwise
coefficient family via `limMap` of `flexibilityLimitCoeffNatTrans`. -/
-- blueprint.tex cf:flexibility (induced coefficient map on flexibility limits)
noncomputable def flexibilityLimitCoeffMapOfLayers {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A') (i : ℤ) (hi : i ≤ -1)
    (φ : ∀ U : OpenNormalSubgroup G,
      (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
        (tateCohomologyFunctor i).obj (F'.residualRep U))
    (hφ : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
      F.transition h i hi ≫ φ U = φ V ≫ F'.transition h i hi) :
    F.flexibilityLimit i hi ⟶ F'.flexibilityLimit i hi :=
  limMap (flexibilityLimitCoeffNatTrans F F' i hi φ hφ)

/-- **Projection compatibility of the induced coefficient map on flexibility
limits.**  The limit projection followed by the layer coefficient map `φ U`
equals the induced coefficient map followed by the target limit projection
(`limMap_π`). -/
-- blueprint.tex cf:flexibility (projection compatibility of the induced coefficient map)
theorem flexibilityLimitCoeffMapOfLayers_π {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A') (i : ℤ) (hi : i ≤ -1)
    (φ : ∀ U : OpenNormalSubgroup G,
      (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
        (tateCohomologyFunctor i).obj (F'.residualRep U))
    (hφ : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
      F.transition h i hi ≫ φ U = φ V ≫ F'.transition h i hi)
    (U : OpenNormalSubgroup G) :
    F.flexibilityLimitπ i hi U ≫ φ U
      = flexibilityLimitCoeffMapOfLayers F F' i hi φ hφ ≫ F'.flexibilityLimitπ i hi U :=
  (limMap_π (flexibilityLimitCoeffNatTrans F F' i hi φ hφ) U).symm

/-! ## Source side (`A → A''`), degree `n ≤ -1` -/

/-- **Source-side coefficient-naturality square of the modified-deflation
transition.**  For `j : A ⟶ A''`, `V ≤ U`, `n ≤ -1`, the layer coefficient map
`(unSurjColumn A A'' j U).g = unNormImageRepHom A A'' j U` (the restriction of
`fixedRepMap A A'' j U` to the per-layer universal-norm submodules) commutes with
`UNFlexibleFamily.transition` of `unUnivNormFamily A` and `unUnivNormFamily A''`.

This is coefficient-functoriality of the restricted (modified) deflation
`restrictedDeflationTransition` w.r.t. the restricted coefficient map
`unNormImageMap` — the naturality of the deflation transition in the coefficient
argument. -/
-- blueprint.tex cf:tate-les-lc(i)
--   (coefficient-naturality of the `\UN` deflation transition, source side)
theorem unNormImageRepHom_comm_transition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (n : ℤ) (hn : n ≤ -1) :
    (unUnivNormFamily A).transition h n hn
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
      = (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j V)
        ≫ (unUnivNormFamily A'').transition h n hn := by
  -- The two `\UN` transitions are `restrictedDeflationTransition` at the
  -- `layerUniversalNorms` submodules of `A` / `A''` respectively, and
  -- `unNormImageRepHom` is the equivariant coefficient morphism between the
  -- residual layers whose underlying map (`unNormImageMap`, restriction of
  -- `fixedRepMap A A'' j`) intertwines the two restricted norm transitions
  -- (`unNormImageMap_unLayerTransition`, itself `fixedRepMap_layerNormTransition`).
  -- So this is the morphism-coefficient naturality of
  -- `restrictedDeflationTransition`, `restrictedDeflationTransition_naturality_hom`,
  -- specialised at `φ = unNormImageRepHom` (source ambient `A`, target `A''`).
  have hφ : ∀ x, (unNormImageRepHom A A'' j U).hom
        (restrictedNormTransition h (layerUniversalNorms A V) (layerUniversalNorms A U)
          ((unUnivNormFamily A).sub_le_comap V) ((unUnivNormFamily A).sub_le_comap U)
          ((unUnivNormFamily A).transition_le h) x)
      = restrictedNormTransition h (layerUniversalNorms A'' V) (layerUniversalNorms A'' U)
          ((unUnivNormFamily A'').sub_le_comap V) ((unUnivNormFamily A'').sub_le_comap U)
          ((unUnivNormFamily A'').transition_le h)
          ((unNormImageRepHom A A'' j V).hom x) := fun x => by
    apply Subtype.ext
    rw [unNormImageRepHom_hom_apply, unNormImageRepHom_hom_apply, unNormImageMap_coe,
      restrictedNormTransition_coe, restrictedNormTransition_coe, unNormImageMap_coe]
    exact Subtype.ext (fixedRepMap_layerNormTransition A A'' j h x)
  exact (restrictedDeflationTransition_naturality_hom h
    ((unUnivNormFamily A).sub_le_comap V) ((unUnivNormFamily A).sub_le_comap U)
    ((unUnivNormFamily A'').sub_le_comap V) ((unUnivNormFamily A'').sub_le_comap U)
    ((unUnivNormFamily A).transition_le h) ((unUnivNormFamily A'').transition_le h)
    (unNormImageRepHom A A'' j V) (unNormImageRepHom A A'' j U) hφ n hn).symm

/-- **The induced source-side coefficient map on flexibility limits.**  The
coefficient map
`(unUnivNormFamily A).flexibilityLimit n hn ⟶ (unUnivNormFamily A'').flexibilityLimit n hn`
assembled from the layer coefficient maps
`(tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g` via the source-side
naturality square `unNormImageRepHom_comm_transition`. -/
-- blueprint.tex cf:tate-les-lc(i) (induced source-side coefficient map on the flexibility limit)
noncomputable def unFlexibilityLimitCoeffMap (A A'' : Rep k G) (j : A ⟶ A'')
    (n : ℤ) (hn : n ≤ -1) :
    (unUnivNormFamily A).flexibilityLimit n hn ⟶
      (unUnivNormFamily A'').flexibilityLimit n hn :=
  flexibilityLimitCoeffMapOfLayers (unUnivNormFamily A) (unUnivNormFamily A'') n hn
    (fun U => (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U))
    (fun h => unNormImageRepHom_comm_transition A A'' j h n hn)

/-- **Projection compatibility of the source-side induced coefficient map.** -/
-- blueprint.tex cf:tate-les-lc(i) (projection compatibility, source side)
theorem unFlexibilityLimitCoeffMap_π (A A'' : Rep k G) (j : A ⟶ A'')
    (n : ℤ) (hn : n ≤ -1) (U : OpenNormalSubgroup G) :
    (unUnivNormFamily A).flexibilityLimitπ n hn U
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
      = unFlexibilityLimitCoeffMap A A'' j n hn
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U :=
  flexibilityLimitCoeffMapOfLayers_π (unUnivNormFamily A) (unUnivNormFamily A'') n hn
    (fun U => (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U))
    (fun h => unNormImageRepHom_comm_transition A A'' j h n hn) U

/-! ## Residual side (`A' → A`), target degree `n + 1 ≤ -1` -/

/-- **The residual-side layer coefficient map.**  For `A' →ⁱ A →ʲ A''` and a layer
`U`, the inclusion f-map `(unSurjColumn A A'' j U).f : A'(U) ↪ \UN_U(A)`, pulled
back into the faithful residual family coordinates through the residual layer iso
`unSurjColumnResidualLayerIso.inv`.  This is the map
`Θⁿ⁺¹(G/U, unResidualFamily.A'(U)) ⟶ Θⁿ⁺¹(G/U, unUnivNormFamily.\UN_U(A))`, in
exactly the coordinates the trailing leg of `unSurjColumnδFlex'_comp_fmap`
(`class-formations-6-1-2-2` fact 2) consumes. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer coefficient map, threaded through the layer iso)
noncomputable def unSurjColumnResidualCoeff (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : ℤ) :
    (tateCohomologyFunctor m).obj
        ((unResidualFamily A' A A'' i j hij).residualRep U) ⟶
      (tateCohomologyFunctor m).obj ((unUnivNormFamily A).residualRep U) :=
  (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U m).inv
    ≫ (tateCohomologyFunctor m).map (unSurjColumn A A'' j U).f

/-- **The residual-side layer coefficient rep morphism** `A'(U) ↪ \UN_U(A)`, in the
faithful residual family coordinates.  It is the residual layer identification iso
`unSurjColumnResidualLayerRepIso` (identifying `A'(U) ⊆ (A')^U` with the `X₁`
residual term `A'(U) ⊆ \UN_U(A)`) followed by the SES inclusion
`(unSurjColumn A A'' j U).f : X₁ ↪ X₂ = \UN_U(A)`.  Its Tate image is exactly
`unSurjColumnResidualCoeff` (see `unSurjColumnResidualCoeff_comm_transition`), so
naming it lets the coefficient-naturality square reduce to the general
coefficient-morphism naturality of `restrictedDeflationTransition`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer coefficient rep morphism, `A'(U) ↪ \UN_U(A)`)
noncomputable def unResidualCoeffHom (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    (unResidualFamily A' A A'' i j hij).residualRep U ⟶
      (unUnivNormFamily A).residualRep U :=
  (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
    ≫ (unSurjColumn A A'' j U).f

/-- **Underlying value of the residual layer coefficient rep morphism.**  On the
underlying `A^U`-values, `unResidualCoeffHom` acts as the equivariant layer map
`fixedRepMap A' A i U` (i.e. `i` on `U`-fixed points): threading through the layer
iso sends `v` to `i(v) ∈ A'(U) ⊆ \UN_U(A)`, then the `.f` inclusion keeps the
underlying value.  Immediate from `unSurjColumnResidualLayerRepIso_hom_coe`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer coefficient value = `fixedRepMap i`)
theorem unResidualCoeffHom_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G)
    (z : ((unResidualFamily A' A A'' i j hij).residualRep U).V) :
    (((unResidualCoeffHom A' A A'' i j hij hexact hmono U).hom z).val :
        Rep.quotientToInvariants A U.toSubgroup)
      = (fixedRepMap A' A i U.toSubgroup).hom (z.val : Rep.quotientToInvariants A' U.toSubgroup) :=
          by
  exact unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono U z

/-- **Norm-transition intertwining of the residual layer coefficient rep morphism.**
For `V ≤ U`, `unResidualCoeffHom` intertwines the restricted norm transition
`N_{U/V}` on the faithful residual family `A'(·) ⊆ (A')^·` with the one on the
universal-norm family `\UN_·(A) ⊆ A^·`.  On underlying values both routes equal
`fixedRepMap i` of the norm transition, so this is `fixedRepMap_layerNormTransition`
(naturality of `i` w.r.t. `N_{U/V}`).  This is exactly the intertwining hypothesis
`restrictedDeflationTransition_naturality_hom` consumes. -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient morphism vs `N_{U/V}`)
theorem unResidualCoeffHom_comm_normTransition (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (x : ((unResidualFamily A' A A'' i j hij).residualRep V).V) :
    (unResidualCoeffHom A' A A'' i j hij hexact hmono U).hom
        (restrictedNormTransition h ((unResidualFamily A' A A'' i j hij).sub V)
          ((unResidualFamily A' A A'' i j hij).sub U)
          ((unResidualFamily A' A A'' i j hij).sub_le_comap V)
          ((unResidualFamily A' A A'' i j hij).sub_le_comap U)
          ((unResidualFamily A' A A'' i j hij).transition_le h) x)
      = restrictedNormTransition h ((unUnivNormFamily A).sub V) ((unUnivNormFamily A).sub U)
          ((unUnivNormFamily A).sub_le_comap V) ((unUnivNormFamily A).sub_le_comap U)
          ((unUnivNormFamily A).transition_le h)
          ((unResidualCoeffHom A' A A'' i j hij hexact hmono V).hom x) := by
  -- On underlying `A^U`-values both routes are `fixedRepMap i` of the norm
  -- transition (`unResidualCoeffHom_coe` + `restrictedNormTransition_coe` are
  -- definitional), so the square is `fixedRepMap_layerNormTransition`.
  apply Subtype.ext
  rw [unResidualCoeffHom_coe, restrictedNormTransition_coe, restrictedNormTransition_coe,
    unResidualCoeffHom_coe]
  exact Subtype.ext
    (fixedRepMap_layerNormTransition A' A i h (x.val : Rep.quotientToInvariants A' V.toSubgroup))

/-- **Residual-side coefficient-naturality square of the modified-deflation
transition.**  For `A' →ⁱ A →ʲ A''`, `V ≤ U`, `m ≤ -1`, the residual layer
coefficient map `unSurjColumnResidualCoeff` commutes with
`UNFlexibleFamily.transition` of the faithful residual family
`unResidualFamily A' A A'' i j hij` (for `A'`) and `unUnivNormFamily A` (for `A`).

This is coefficient-functoriality of the modified deflation
`restrictedDeflationTransition` on the residual side, threaded through the
residual layer iso `unSurjColumnResidualLayerIso`. -/
-- blueprint.tex cf:tate-les-lc(i)
--   (coefficient-naturality of the `\UN` deflation transition, residual side)
theorem unSurjColumnResidualCoeff_comm_transition (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (m : ℤ) (hm : m ≤ -1) :
    (unResidualFamily A' A A'' i j hij).transition h m hm
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m
      = unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono V m
        ≫ (unUnivNormFamily A).transition h m hm := by
  have hcoeff : ∀ W : OpenNormalSubgroup G,
      unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono W m
        = (tateCohomologyFunctor m).map
            (unResidualCoeffHom A' A A'' i j hij hexact hmono W) := by
    intro W
    rw [unSurjColumnResidualCoeff, unSurjColumnResidualLayerIso, Functor.mapIso_inv,
      Iso.symm_inv, unResidualCoeffHom, Functor.map_comp]
  rw [hcoeff U, hcoeff V]
  exact (restrictedDeflationTransition_naturality_hom h
    ((unResidualFamily A' A A'' i j hij).sub_le_comap V)
    ((unResidualFamily A' A A'' i j hij).sub_le_comap U)
    ((unUnivNormFamily A).sub_le_comap V)
    ((unUnivNormFamily A).sub_le_comap U)
    ((unResidualFamily A' A A'' i j hij).transition_le h)
    ((unUnivNormFamily A).transition_le h)
    (unResidualCoeffHom A' A A'' i j hij hexact hmono V)
    (unResidualCoeffHom A' A A'' i j hij hexact hmono U)
    (fun x => unResidualCoeffHom_comm_normTransition A' A A'' i j hij hexact hmono h x)
    m hm).symm

/-- **The induced residual-side coefficient map on flexibility limits.**  The
coefficient map
`(unResidualFamily A' A A'' i j hij).flexibilityLimit (n+1) hn1 ⟶
 (unUnivNormFamily A).flexibilityLimit (n+1) hn1`
assembled from the residual layer coefficient maps `unSurjColumnResidualCoeff`
via the residual-side naturality square
`unSurjColumnResidualCoeff_comm_transition`. -/
-- blueprint.tex cf:tate-les-lc(i) (induced residual-side coefficient map on the flexibility limit)
noncomputable def unFlexibilityLimitCoeffMapResidual (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) :
    (unResidualFamily A' A A'' i j hij).flexibilityLimit m hm ⟶
      (unUnivNormFamily A).flexibilityLimit m hm :=
  flexibilityLimitCoeffMapOfLayers (unResidualFamily A' A A'' i j hij)
    (unUnivNormFamily A) m hm
    (fun U => unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m)
    (fun h => unSurjColumnResidualCoeff_comm_transition A' A A'' i j hij hexact hmono
      h m hm)

/-- **Projection compatibility of the residual-side induced coefficient map.** -/
-- blueprint.tex cf:tate-les-lc(i) (projection compatibility, residual side)
theorem unFlexibilityLimitCoeffMapResidual_π (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) (U : OpenNormalSubgroup G) :
    (unResidualFamily A' A A'' i j hij).flexibilityLimitπ m hm U
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m
      = unFlexibilityLimitCoeffMapResidual A' A A'' i j hij hexact hmono m hm
        ≫ (unUnivNormFamily A).flexibilityLimitπ m hm U :=
  flexibilityLimitCoeffMapOfLayers_π (unResidualFamily A' A A'' i j hij)
    (unUnivNormFamily A) m hm
    (fun U => unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m)
    (fun h => unSurjColumnResidualCoeff_comm_transition A' A A'' i j hij hexact hmono
      h m hm) U

end ClassFieldTheory
