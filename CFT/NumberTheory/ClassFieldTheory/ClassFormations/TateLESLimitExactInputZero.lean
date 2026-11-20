/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryConeZero


/-!
# Part 9: the degree-`0` finite-layer middle-node input for the Tate LES engine

Task `class-formations-6-2-2-2-1`.  This module is the **degree-`0`** analogue of
the negative-range middle-node assembly `unTateMiddle*`
(`TateLESLimitExactInput.lean`, task `class-formations-6-2-1-1`).  It provides the
degree-`0` middle-node finite-layer input for the cofiltered-limit exactness
engine `ClassFieldTheory.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`), over the cofinal `UNNormImageSurjAt` subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory`, for a left-exact
sequence `0 → A' →ⁱ A →ʲ A''` (`i ≫ j = 0`, `i` mono, `i`/`j` exact).

The essential difference from the negative range is that the degree-`0` finite
layers use the module-quotient model `UNFlexibleFamily.layerTateZeroSub`
(`= (A(U))^{G/U} / N_{G/U}(A(U))`) and the modified deflation
`UNFlexibleFamily.tateZeroSubTransition`, packaged as
`UNFlexibleFamily.flexibilityDiagramZero`.  The layerwise coefficient maps and the
per-object exactness are transported from the genuine finite-group Tate model
`tateCohomology (residualRep ·) 0` through the degree-`0` layer
identification `unLayerTateZeroIso` (`= tateCohomologyZeroIso`).

## What this delivers

* `unTateMiddleF₁Zero / F₂Zero / F₃Zero` — the degree-`0` restricted flexibility
  diagrams `ι ⋙ (unResidualFamily …).flexibilityDiagramZero` (residual `A'(V)`),
  `ι ⋙ (unUnivNormFamily A).flexibilityDiagramZero` (`\UN_V A`),
  `ι ⋙ (unUnivNormFamily A'').flexibilityDiagramZero` (`\UN_V A''`), restricted to
  the cofinal subcategory.
* `unTateMiddleιZero : F₁Zero ⟶ F₂Zero`, `unTateMiddlejZero : F₂Zero ⟶ F₃Zero` —
  the whiskered degree-`0` coefficient natural transformations, with `_app`
  lemmas.
* `unTateMiddle_comp_zeroZero : ιZero ≫ jZero = 0`.
* `unTateMiddleExactZero` — per-object exactness at the middle, transported from
  the ordinary Tate LES middle exactness `TateCohomology.tate_exact₂` at degree
  `0` (via `unTateMiddle_leg_exact … 0`).
* `unTateMiddleF₁Zero_finite` — the finiteness instance `∀ V, Finite (F₁Zero.obj V)`
  at `k = ℤ` / `Module.Finite ℤ A'`.

This is exactly the shape `shortComplex_limit_exact_of_finite α β hαβ hexact`
consumes at degree `0`; the consumer `class-formations-6-2-2-2`
(`tateLES_exact_at_A_zero`) glues the engine output to `tateLESComplexA i j hij 0`
via the degree-`0` identifications.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 finite-layer middle-node input assembly)
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer middle exactness at degree 0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Generic assembly: a coefficient nat. trans. of degree-`0` flexibility diagrams -/

/-- **The natural transformation of degree-`0` flexibility diagrams induced by a
layerwise coefficient family.**  Degree-`0` analogue of
`flexibilityLimitCoeffNatTrans`: given two faithful flexible families
`F : UNFlexibleFamily A` and `F' : UNFlexibleFamily A'` and a family of layer
coefficient maps `φ U : Θ⁰(G/U, A(U)) ⟶ Θ⁰(G/U, A'(U))` (module-quotient model)
that commutes with the degree-`0` modified-deflation transitions
(`tateZeroSubTransition`), the `φ`'s assemble into a natural transformation of the
inverse systems `F.flexibilityDiagramZero ⟹ F'.flexibilityDiagramZero`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 coefficient natural transformation)
noncomputable def flexZeroCoeffNatTrans {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A')
    (φ : ∀ U : OpenNormalSubgroup G,
      ModuleCat.of k (F.layerTateZeroSub U) ⟶ ModuleCat.of k (F'.layerTateZeroSub U))
    (hφ : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
      F.tateZeroSubTransition h ≫ φ U = φ V ≫ F'.tateZeroSubTransition h) :
    F.flexibilityDiagramZero ⟶ F'.flexibilityDiagramZero where
  app U := φ U
  naturality {_V _U} f := hφ (leOfHom f)

/-! ## Generic degree-`0` deflation naturality under a coefficient morphism -/

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the degree-`0` residual Tate deflation under an equivariant
coefficient morphism** (degree-`0` analogue, in the family/`unResidualTateZeroDeflation`
coordinates, of `restrictedDeflationTransition_naturality_hom`).  For two faithful
flexible families `F : UNFlexibleFamily A`, `F' : UNFlexibleFamily A'` and
equivariant residual coefficient morphisms `φV, φU` whose invariants maps
intertwine the residual invariants norm transitions (`hφ`), the degree-`0`
naturality square commutes.  Proved from `tateZeroπ`-surjectivity and the
invariants-level intertwining, via `tateZeroπ_comp_unResidualTateZeroDeflation`
and `tateZeroπ_comp_tateCohomologyFunctor_map`; this never uses invertibility of
`φ`, so it applies to genuine (non-iso) coefficient morphisms such as the norm
map `N_U(j)`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 deflation naturality under a coefficient morphism)
theorem unResidualTateZeroDeflation_naturality_hom {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (φV : F.residualRep V ⟶ F'.residualRep V)
    (φU : F.residualRep U ⟶ F'.residualRep U)
    (hφ : ∀ x : (F.residualRep V).ρ.invariants,
      ContinuousCohomology.coeffInvariantsMap φU (F.residualInvariantsTransition h x)
        = F'.residualInvariantsTransition h (ContinuousCohomology.coeffInvariantsMap φV x)) :
    unResidualTateZeroDeflation F h ≫ (tateCohomologyFunctor 0).map φU
      = (tateCohomologyFunctor 0).map φV ≫ unResidualTateZeroDeflation F' h := by
  -- Invariants-level intertwining, packaged as a `ModuleCat` square.
  have hinv : ModuleCat.ofHom (F.residualInvariantsTransition h)
        ≫ ModuleCat.ofHom (ContinuousCohomology.coeffInvariantsMap φU)
      = ModuleCat.ofHom (ContinuousCohomology.coeffInvariantsMap φV)
        ≫ ModuleCat.ofHom (F'.residualInvariantsTransition h) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    exact hφ x
  -- Cancel the epimorphism `tateZeroπ` of the shared source.
  have : Epi (ContinuousCohomology.tateZeroπ (F.residualRep V)) :=
    (ModuleCat.epi_iff_surjective _).2 (ContinuousCohomology.tateZeroπ_surjective _)
  rw [← cancel_epi (ContinuousCohomology.tateZeroπ (F.residualRep V))]
  conv_lhs => rw [← Category.assoc, tateZeroπ_comp_unResidualTateZeroDeflation,
    Category.assoc, ContinuousCohomology.tateZeroπ_comp_tateCohomologyFunctor_map,
    ← Category.assoc]
  conv_rhs => rw [← Category.assoc,
    ContinuousCohomology.tateZeroπ_comp_tateCohomologyFunctor_map,
    Category.assoc, tateZeroπ_comp_unResidualTateZeroDeflation, ← Category.assoc]
  rw [hinv]

/-! ## The restricted degree-`0` flexibility diagrams `F₁Zero F₂Zero F₃Zero` -/

/-- `F₁Zero` — the residual `A'(V)` degree-`0` layers `Θ⁰(G/V, A'(V))`, restricted
to the cofinal `UNNormImageSurjAt` subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 F₁: residual layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₁Zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι
    ⋙ (unResidualFamily A' A A'' i j hij).flexibilityDiagramZero

/-- `F₂Zero` — the `\UN_V(A)` degree-`0` layers `Θ⁰(G/V, \UN_V(A))`, restricted to
the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 F₂: middle `\UN` layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₂Zero (A A'' : Rep k G) (j : A ⟶ A'') :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ (unUnivNormFamily A).flexibilityDiagramZero

/-- `F₃Zero` — the `\UN_V(A'')` degree-`0` layers `Θ⁰(G/V, \UN_V(A''))`, restricted
to the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 F₃: right `\UN` layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₃Zero (A A'' : Rep k G) (j : A ⟶ A'') :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ (unUnivNormFamily A'').flexibilityDiagramZero

/-! ## The two layerwise coefficient maps at degree `0` -/

/-- The degree-`0` residual-side layer coefficient map `φ₁ U`, transported from
`unSurjColumnResidualCoeff … U 0` through the degree-`0` layer identifications
`unLayerTateZeroIso`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 residual layer coefficient map)
-- Transparent wrapper (an iso relabel: the known map conjugated by the layer isos):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleιZeroApp (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ModuleCat.of k ((unResidualFamily A' A A'' i j hij).layerTateZeroSub U) ⟶
      ModuleCat.of k ((unUnivNormFamily A).layerTateZeroSub U) :=
  (unLayerTateZeroIso (unResidualFamily A' A A'' i j hij) U).inv
    ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U 0
    ≫ (unLayerTateZeroIso (unUnivNormFamily A) U).hom

/-- The degree-`0` source-side layer coefficient map `φ₂ U`, transported from the
norm map `Θ⁰(unNormImageRepHom … U)` through the degree-`0` layer identifications
`unLayerTateZeroIso`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 source layer coefficient map)
-- Transparent wrapper (an iso relabel: the known map conjugated by the layer isos):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddlejZeroApp (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    ModuleCat.of k ((unUnivNormFamily A).layerTateZeroSub U) ⟶
      ModuleCat.of k ((unUnivNormFamily A'').layerTateZeroSub U) :=
  (unLayerTateZeroIso (unUnivNormFamily A) U).inv
    ≫ (tateCohomologyFunctor 0).map (unNormImageRepHom A A'' j U)
    ≫ (unLayerTateZeroIso (unUnivNormFamily A'') U).hom

/-! ## The two degree-`0` tate-model naturality squares -/

omit [TotallyDisconnectedSpace G] in
/-- `unSurjColumnResidualCoeff` at degree `0` is the Tate image of the residual
coefficient rep morphism `unResidualCoeffHom` (functoriality; no degree
restriction). -/
theorem unSurjColumnResidualCoeff_eq_map_zero (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U 0
      = (tateCohomologyFunctor 0).map
          (unResidualCoeffHom A' A A'' i j hij hexact hmono U) := by
  rw [unSurjColumnResidualCoeff, unSurjColumnResidualLayerIso, unResidualCoeffHom,
    Functor.mapIso_inv, Iso.symm_inv, Functor.map_comp]

omit [TotallyDisconnectedSpace G] in
/-- **Residual-side degree-`0` tate-model naturality square.** -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 residual coefficient vs modified deflation)
theorem unTateMiddle_leg_comm_transition_residZeroModel (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unResidualTateZeroDeflation (unResidualFamily A' A A'' i j hij) h
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U 0
      = unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono V 0
        ≫ unResidualTateZeroDeflation (unUnivNormFamily A) h := by
  rw [unSurjColumnResidualCoeff_eq_map_zero, unSurjColumnResidualCoeff_eq_map_zero]
  refine unResidualTateZeroDeflation_naturality_hom (unResidualFamily A' A A'' i j hij)
    (unUnivNormFamily A) h
    (unResidualCoeffHom A' A A'' i j hij hexact hmono V)
    (unResidualCoeffHom A' A A'' i j hij hexact hmono U) ?_
  intro x
  apply Subtype.ext
  rw [ContinuousCohomology.coeffInvariantsMap_coe,
    (unUnivNormFamily A).residualInvariantsTransition_coe,
    (unResidualFamily A' A A'' i j hij).residualInvariantsTransition_coe,
    ContinuousCohomology.coeffInvariantsMap_coe, UNFlexibleFamily.residualNormTransitionMap,
    UNFlexibleFamily.residualNormTransitionMap]
  exact unResidualCoeffHom_comm_normTransition A' A A'' i j hij hexact hmono h x.val

omit [TotallyDisconnectedSpace G] in
/-- **Source-side degree-`0` tate-model naturality square.** -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 source coefficient vs modified deflation)
theorem unTateMiddle_leg_comm_transition_srcZeroModel (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unResidualTateZeroDeflation (unUnivNormFamily A) h
        ≫ (tateCohomologyFunctor 0).map (unNormImageRepHom A A'' j U)
      = (tateCohomologyFunctor 0).map (unNormImageRepHom A A'' j V)
        ≫ unResidualTateZeroDeflation (unUnivNormFamily A'') h := by
  refine unResidualTateZeroDeflation_naturality_hom (unUnivNormFamily A)
    (unUnivNormFamily A'') h (unNormImageRepHom A A'' j V) (unNormImageRepHom A A'' j U) ?_
  intro x
  apply Subtype.ext
  rw [ContinuousCohomology.coeffInvariantsMap_coe,
    (unUnivNormFamily A'').residualInvariantsTransition_coe,
    (unUnivNormFamily A).residualInvariantsTransition_coe,
    ContinuousCohomology.coeffInvariantsMap_coe]
  apply Subtype.ext
  rw [unNormImageRepHom_hom_apply, unNormImageMap_coe,
    (unUnivNormFamily A).residualNormTransitionMap_coe,
    (unUnivNormFamily A'').residualNormTransitionMap_coe, unNormImageRepHom_hom_apply,
    unNormImageMap_coe]
  exact Subtype.ext (fixedRepMap_layerNormTransition A A'' j h x.val.val)

/-! ## The two degree-`0` layer-model transition squares -/

omit [TotallyDisconnectedSpace G] in
/-- **Conjugation bridge**: a degree-`0` layer-model transition square for two
conjugated coefficient maps `φ = isoF.inv ≫ c ≫ isoF'.hom` follows from the
corresponding tate-model naturality square for the abstract legs `c`.  Stated over
abstract morphisms `cV, cU` to keep the internal iso cancellations free of the
`residualRep`/`unLayerRep` definitional gremlins. -/
theorem flexZeroSquare_of_tateSquare {A A' : Rep k G}
    (F : UNFlexibleFamily A) (F' : UNFlexibleFamily A')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (cV : tateCohomology (F.residualRep V) 0 ⟶
      tateCohomology (F'.residualRep V) 0)
    (cU : tateCohomology (F.residualRep U) 0 ⟶
      tateCohomology (F'.residualRep U) 0)
    (htate : unResidualTateZeroDeflation F h ≫ cU
      = cV ≫ unResidualTateZeroDeflation F' h) :
    F.tateZeroSubTransition h
        ≫ ((unLayerTateZeroIso F U).inv ≫ cU ≫ (unLayerTateZeroIso F' U).hom)
      = ((unLayerTateZeroIso F V).inv ≫ cV ≫ (unLayerTateZeroIso F' V).hom)
        ≫ F'.tateZeroSubTransition h := by
  rw [← unResidualTateZeroDeflation_layerIso F h,
    ← unResidualTateZeroDeflation_layerIso F' h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% htate]

omit [TotallyDisconnectedSpace G] in
/-- **Residual-side degree-`0` layer-model transition square.** -/
theorem unTateMiddle_leg_comm_transition_residZero (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unResidualFamily A' A A'' i j hij).tateZeroSubTransition h
        ≫ unTateMiddleιZeroApp A' A A'' i j hij hexact hmono U
      = unTateMiddleιZeroApp A' A A'' i j hij hexact hmono V
        ≫ (unUnivNormFamily A).tateZeroSubTransition h :=
  flexZeroSquare_of_tateSquare (unResidualFamily A' A A'' i j hij) (unUnivNormFamily A) h
    (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono V 0)
    (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U 0)
    (unTateMiddle_leg_comm_transition_residZeroModel A' A A'' i j hij hexact hmono h)

omit [TotallyDisconnectedSpace G] in
/-- **Source-side degree-`0` layer-model transition square.** -/
theorem unTateMiddle_leg_comm_transition_srcZero (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unUnivNormFamily A).tateZeroSubTransition h
        ≫ unTateMiddlejZeroApp A A'' j U
      = unTateMiddlejZeroApp A A'' j V
        ≫ (unUnivNormFamily A'').tateZeroSubTransition h :=
  flexZeroSquare_of_tateSquare (unUnivNormFamily A) (unUnivNormFamily A'') h
    ((tateCohomologyFunctor 0).map (unNormImageRepHom A A'' j V))
    ((tateCohomologyFunctor 0).map (unNormImageRepHom A A'' j U))
    (unTateMiddle_leg_comm_transition_srcZeroModel A A'' j h)

/-! ## The two natural transformations `ιZero : F₁Zero ⟶ F₂Zero`, `jZero : F₂Zero ⟶ F₃Zero` -/

/-- `α = ιZero : F₁Zero ⟶ F₂Zero` — the residual-side degree-`0` coefficient natural
transformation, whiskered to the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 α = ι on layers)
noncomputable def unTateMiddleιZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    unTateMiddleF₁Zero A' A A'' i j hij ⟶ unTateMiddleF₂Zero A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (flexZeroCoeffNatTrans (unResidualFamily A' A A'' i j hij) (unUnivNormFamily A)
      (fun U => unTateMiddleιZeroApp A' A A'' i j hij hexact hmono U)
      (fun h => unTateMiddle_leg_comm_transition_residZero A' A A'' i j hij hexact hmono h))

/-- `β = jZero : F₂Zero ⟶ F₃Zero` — the source-side degree-`0` coefficient natural
transformation, whiskered to the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 β = j on layers)
noncomputable def unTateMiddlejZero (A A'' : Rep k G) (j : A ⟶ A'') :
    unTateMiddleF₂Zero A A'' j ⟶ unTateMiddleF₃Zero A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (flexZeroCoeffNatTrans (unUnivNormFamily A) (unUnivNormFamily A'')
      (fun U => unTateMiddlejZeroApp A A'' j U)
      (fun h => unTateMiddle_leg_comm_transition_srcZero A A'' j h))

omit [TotallyDisconnectedSpace G] in
/-- The leg of `ιZero` at `V` is the residual layer coefficient map (`rfl`). -/
theorem unTateMiddleιZero_app (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateMiddleιZero A' A A'' i j hij hexact hmono).app V
      = unTateMiddleιZeroApp A' A A'' i j hij hexact hmono V.obj :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The leg of `jZero` at `V` is the source layer coefficient map (`rfl`). -/
theorem unTateMiddlejZero_app (A A'' : Rep k G) (j : A ⟶ A'')
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateMiddlejZero A A'' j).app V = unTateMiddlejZeroApp A A'' j V.obj :=
  rfl

/-! ## Layer-level composite-zero and exactness at degree `0` -/

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level composite is zero** at degree `0`.  Transported from
`unTateMiddle_leg_zero … 0`. -/
-- blueprint.tex cf:tate-les-lc (i) (layerwise degree-0 α ≫ β = 0)
theorem unTateMiddle_leg_zeroZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    unTateMiddleιZeroApp A' A A'' i j hij hexact hmono U
        ≫ unTateMiddlejZeroApp A A'' j U = 0 := by
  have hz := unTateMiddle_leg_zero A' A A'' i j hij hexact hmono 0 U
  simp only [unTateMiddleιZeroApp, unTateMiddlejZeroApp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hz]
  simp only [zero_comp, comp_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level middle exactness** at degree `0`.  Transported from the ordinary
Tate LES middle exactness `unTateMiddle_leg_exact … 0` across the degree-`0` layer
identifications `unLayerTateZeroIso` and the residual layer iso. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (layerwise degree-0 middle exactness)
theorem unTateMiddle_leg_exactZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk (unTateMiddleιZeroApp A' A A'' i j hij hexact hmono U)
      (unTateMiddlejZeroApp A A'' j U)
      (unTateMiddle_leg_zeroZero A' A A'' i j hij hexact hmono U)).Exact := by
  have hmid := unTateMiddle_leg_exact A' A A'' i j hij hexact hmono 0 U hU
  refine ShortComplex.exact_of_iso ?_ hmid
  refine ShortComplex.isoMk
    (unLayerTateZeroIso (unResidualFamily A' A A'' i j hij) U)
    (unLayerTateZeroIso (unUnivNormFamily A) U)
    (unLayerTateZeroIso (unUnivNormFamily A'') U) ?_ ?_
  · -- `isoRes.hom ≫ ιZeroApp = coeff ≫ isoA.hom`
    simp only [unTateMiddleιZeroApp, Iso.hom_inv_id_assoc]
  · -- `isoA.hom ≫ jZeroApp = Θ⁰(g) ≫ isoA''.hom`
    simp only [unTateMiddlejZeroApp, Iso.hom_inv_id_assoc]

/-! ## `α ≫ β = 0` and per-object exactness -/

omit [TotallyDisconnectedSpace G] in
/-- **The composite `ιZero ≫ jZero` is zero.** -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 α ≫ β = 0)
theorem unTateMiddle_comp_zeroZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    unTateMiddleιZero A' A A'' i j hij hexact hmono ≫ unTateMiddlejZero A A'' j = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app, unTateMiddleιZero_app, unTateMiddlejZero_app]
  exact unTateMiddle_leg_zeroZero A' A A'' i j hij hexact hmono V.obj

omit [TotallyDisconnectedSpace G] in
/-- **Per-object degree-`0` middle exactness.**  For every object `V` of the
cofinal `UNNormImageSurjAt` subcategory, the short complex
`Θ⁰(G/V, A'(V)) →ⁱ Θ⁰(G/V, \UN_V(A)) →ʲ Θ⁰(G/V, \UN_V(A''))` is exact. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer degree-0 middle exactness)
theorem unTateMiddleExactZero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk ((unTateMiddleιZero A' A A'' i j hij hexact hmono).app V)
      ((unTateMiddlejZero A A'' j).app V)
      (by
        have h := unTateMiddle_comp_zeroZero A' A A'' i j hij hexact hmono
        have hV := NatTrans.congr_app h V
        simpa using hV)).Exact :=
  unTateMiddle_leg_exactZero A' A A'' i j hij hexact hmono V.obj V.property

/-! ## The finiteness obligation `[∀ V, Finite (F₁Zero.obj V)]` -/

section Finiteness

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Module-finiteness of a residual layer** at `k = ℤ`.  Degree-`0` companion of
the argument inside `finite_unFlexibilityDiagram_obj`: for `A : Rep ℤ G` with
`Module.Finite ℤ A`, each residual layer `F.residualRep U` is a finite `ℤ`-module,
being the injective image of the composite subtype inclusions into the Noetherian
`ℤ`-module `A`. -/
theorem moduleFinite_residualRep {A : Rep ℤ G} [Module.Finite ℤ A]
    (F : UNFlexibleFamily A) (U : OpenNormalSubgroup G) :
    Module.Finite ℤ (F.residualRep U) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hAN : IsNoetherian ℤ ↑A := isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A
  let ιUA : ↥(Rep.quotientToInvariants A U.toSubgroup) →+ ↑A :=
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp U.toSubgroup.subtype)).subtype.toAddMonoidHom
  let ιsub : ↑(F.residualRep U) →+ ↑A := ιUA.comp (F.sub U).subtype.toAddMonoidHom
  have hinj : Function.Injective ⇑ιsub := by
    have : ⇑ιsub = ⇑ιUA ∘ ⇑(F.sub U).subtype := by
      ext x; rfl
    rw [this]
    exact (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  -- `toIntLinearMap` lives over `AddCommGroup.toIntModule`; the hypothesis and goal are over `hV2`
  -- (the default since Mathlib #44219). Work over `toIntModule` with local instances, transport
  -- once.
  have hfin0 : Module.Finite ℤ A := inferInstance
  have key : @Module.Finite ℤ (↑(F.residualRep U)) _ _ (AddCommGroup.toIntModule _) := by
    let : Module ℤ (↑(F.residualRep U)) := AddCommGroup.toIntModule _
    let : Module ℤ (↑A) := AddCommGroup.toIntModule _
    have : Module.Finite ℤ (↑A) := by convert hfin0 using 2; exact Subsingleton.elim _ _
    have : IsNoetherian ℤ (↑A) := isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A
    exact Module.Finite.of_injective ιsub.toIntLinearMap hinj
  convert key using 2
  exact Subsingleton.elim _ _

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness of the degree-`0` middle-node leading layers**
`F₁Zero.obj V = Θ⁰(G/V, A'(V)) = layerTateZeroSub V`.  At `k = ℤ` with
`Module.Finite ℤ A'`: the genuine finite-group degree-`0` Tate group
`tateCohomology (residualRep V) 0` is finite (`finite_tateCohomology`), and
`unLayerTateZeroIso` transports finiteness to the module-quotient model. -/
-- blueprint.tex cf:tate-les-lc (i) (finiteness of the degree-0 F₁ layers)
theorem unTateMiddleF₁Zero_finite (A' A A'' : Rep ℤ G) [Module.Finite ℤ A']
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    Finite ((unTateMiddleF₁Zero A' A A'' i j hij).obj V) := by
  have : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  have hfin : Module.Finite ℤ ((unResidualFamily A' A A'' i j hij).residualRep V.obj) :=
    moduleFinite_residualRep (unResidualFamily A' A A'' i j hij) V.obj
  have hFin :
      Finite (tateCohomology
        ((unResidualFamily A' A A'' i j hij).residualRep V.obj) 0) :=
    TateCohomology.finite_tateCohomology
      ((unResidualFamily A' A A'' i j hij).residualRep V.obj) 0
  exact Finite.of_equiv _
    (unLayerTateZeroIso (unResidualFamily A' A A'' i j hij) V.obj).toLinearEquiv.toEquiv

end Finiteness

end ClassFieldTheory
