/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitCoeffMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso


/-!
# Part 9: the finite-layer input assembly for the level-compact Tate LES engine

Task `class-formations-6-2-1-1`.  This module provides the **middle-node**
finite-layer input for the cofiltered-limit exactness engine
`ClassFieldTheory.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`), packaging, over the cofinal `UNNormImageSurjAt`
subcategory `J := (unNormImageSurjProperty A A'' j).FullSubcategory`, the exact
finite-layer Tate cohomology short complexes

  `Θⁿ(G/V, A'(V)) →ⁱ Θⁿ(G/V, \UN_V(A)) →ʲ Θⁿ(G/V, \UN_V(A''))`   (`n ≤ -1`),

as a cofiltered system of exact short complexes of `ModuleCat.{u} k`.

## What this delivers (the `α`, `β`, `hαβ`, `hexact` consumed by the engine)

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` (`i ≫ j = 0`, `i` mono, `i`/`j`
exact) and a degree `n ≤ -1`:

* `unTateMiddleι` — the natural transformation `α : F₁ ⟶ F₂` between the restricted
  flexibility diagrams, where `F₁ = ι ⋙ (unResidualFamily …).flexibilityDiagram`
  (the residual `A'(V)` layers) and `F₂ = ι ⋙ (unUnivNormFamily A).flexibilityDiagram`
  (the `\UN_V(A)` layers).  It is the whiskering to `J` of the residual-side
  coefficient natural transformation `flexibilityLimitCoeffNatTrans` built from
  the layer maps `unSurjColumnResidualCoeff` (`= (unSurjColumn …).f` in the layer
  coordinates); naturality w.r.t. the modified-deflation transitions is
  `unSurjColumnResidualCoeff_comm_transition`.
* `unTateMiddlej` — the natural transformation `β : F₂ ⟶ F₃`, whiskered to `J` from
  the source-side coefficient natural transformation built from the layer maps
  `(tateCohomologyFunctor n).map (unNormImageRepHom …) = (tateCohomologyFunctor n).map
  (unSurjColumn …).g`; naturality is `unNormImageRepHom_comm_transition`.
* `unTateMiddle_comp_zero` — `α ≫ β = 0`: layerwise this is
  `(unSurjColumn …).f ≫ (unSurjColumn …).g = 0` (`(unSurjColumn …).zero`) under the
  functor `tateCohomologyFunctor n`.
* `unTateMiddleExact` — per-object exactness: for every `V` of the cofinal
  subcategory `(unNormImageSurjProperty A A'' j).FullSubcategory` the short complex
  `ShortComplex.mk (α.app V) (β.app V) …` is exact.  Since `V` lies in the
  subcategory precisely when `UNNormImageSurjAt A A'' j V.obj` holds, the residual
  short exact sequence `unSurjColumn A A'' j V.obj` is short exact
  (`unSurjColumn_shortExact`) and the middle exactness is the ordinary Tate LES
  middle exactness `foundations:tate-les` (`TateCohomology.tate_exact₂`),
  transported across the residual layer iso `unSurjColumnResidualLayerIso`.

This is exactly the shape `shortComplex_limit_exact_of_finite α β hαβ hexact`
consumes; the remaining engine hypothesis `[∀ V, Finite (F₁.obj V)]` (from
`finite_tateProfiniteLayer`) and the two connecting-map segments are filed as
follow-up children `class-formations-6-2-1-1-1` (finiteness) and
`class-formations-6-2-1-1-2` (connecting segments).

-- blueprint.tex cf:tate-les-lc (i) (finite-layer middle-node input assembly)
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer middle exactness)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The restricted flexibility diagrams `F₁ F₂ F₃` over the cofinal subcategory -/

/-- `F₁` — the residual `A'(V)` layers `Θⁿ(G/V, A'(V))`, restricted to the cofinal
`UNNormImageSurjAt` subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (F₁: residual layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₁ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) (n : ℤ) (hn : n ≤ -1) :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ (unResidualFamily A' A A'' i j hij).flexibilityDiagram n hn

/-- `F₂` — the `\UN_V(A)` layers `Θⁿ(G/V, \UN_V(A))`, restricted to the cofinal
subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (F₂: middle `\UN` layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₂ (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ (unUnivNormFamily A).flexibilityDiagram n hn

/-- `F₃` — the `\UN_V(A'')` layers `Θⁿ(G/V, \UN_V(A''))`, restricted to the cofinal
subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (F₃: right `\UN` layers)
-- Transparent wrapper (a functor composite):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddleF₃ (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ (unUnivNormFamily A'').flexibilityDiagram n hn

/-! ## The two natural transformations `α : F₁ ⟶ F₂` and `β : F₂ ⟶ F₃` -/

/-- `α : F₁ ⟶ F₂` — the residual-side coefficient natural transformation
(`unSurjColumnResidualCoeff`, layerwise the `.f` inclusion of the residual SES),
whiskered to the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (α = ι on layers)
noncomputable def unTateMiddleι (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1) :
    unTateMiddleF₁ A' A A'' i j hij n hn ⟶ unTateMiddleF₂ A A'' j n hn :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (flexibilityLimitCoeffNatTrans (unResidualFamily A' A A'' i j hij) (unUnivNormFamily A) n hn
      (fun U => unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n)
      (fun h => unSurjColumnResidualCoeff_comm_transition A' A A'' i j hij hexact hmono h n hn))

/-- `β : F₂ ⟶ F₃` — the source-side coefficient natural transformation
(`(tateCohomologyFunctor n).map (unNormImageRepHom …)`, layerwise the `.g` norm map
of the residual SES), whiskered to the cofinal subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (β = j on layers)
-- Transparent wrapper (a whiskered natural transformation):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unTateMiddlej (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    unTateMiddleF₂ A A'' j n hn ⟶ unTateMiddleF₃ A A'' j n hn :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (flexibilityLimitCoeffNatTrans (unUnivNormFamily A) (unUnivNormFamily A'') n hn
      (fun U => (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U))
      (fun h => unNormImageRepHom_comm_transition A A'' j h n hn))

omit [TotallyDisconnectedSpace G] in
/-- The leg of `α` at `V` is the residual layer coefficient map (`rfl`). -/
theorem unTateMiddleι_app (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateMiddleι A' A A'' i j hij hexact hmono n hn).app V
      = unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono V.obj n :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The leg of `β` at `V` is the source layer coefficient map (`rfl`). -/
theorem unTateMiddlej_app (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateMiddlej A A'' j n hn).app V
      = (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j V.obj) :=
  rfl

/-! ## Layer-level composite-zero and exactness -/

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level composite is zero.**  For a single layer `U`, the residual
coefficient map followed by the norm map is zero:
`unSurjColumnResidualCoeff = (iso).inv ≫ Θ(f)` and the second map is `Θ(g)`, so the
composite is `(iso).inv ≫ Θ(f ≫ g) = (iso).inv ≫ Θ(0) = 0`
(`(unSurjColumn A A'' j U).zero`). -/
-- blueprint.tex cf:tate-les-lc (i) (layerwise α ≫ β = 0: Θ(f ≫ g) = Θ(0))
theorem unTateMiddle_leg_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) :
    unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U) = 0 := by
  have : (tateCohomologyFunctor (R := k) (G := G ⧸ U.toSubgroup) n).Additive := by
    unfold _root_.tateCohomologyFunctor
    infer_instance
  have hfg : (unSurjColumn A A'' j U).f ≫ unNormImageRepHom A A'' j U = 0 :=
    (unSurjColumn A A'' j U).zero
  have hΘ : (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).f
      ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U) = 0 := by
    rw [← (tateCohomologyFunctor n).map_comp, hfg,
      (tateCohomologyFunctor n).map_zero]
  calc unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
      = (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).inv
        ≫ ((tateCohomologyFunctor n).map (unSurjColumn A A'' j U).f
          ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)) := by
            rw [unSurjColumnResidualCoeff, Category.assoc]
    _ = 0 := by rw [hΘ, comp_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level middle exactness.**  For a single layer `U` where the faithful
norm-image map is surjective (`UNNormImageSurjAt`), the residual SES
`unSurjColumn A A'' j U` is short exact (`unSurjColumn_shortExact`), so the
ordinary Tate LES middle exactness `TateCohomology.tate_exact₂` transports across
the residual layer iso `unSurjColumnResidualLayerIso` (an iso on the left term). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (layerwise middle exactness)
theorem unTateMiddle_leg_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n)
      ((tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U))
      (unTateMiddle_leg_zero A' A A'' i j hij hexact hmono n U)).Exact := by
  have hSE : (unSurjColumn A A'' j U).ShortExact :=
    unSurjColumn_shortExact A A'' j U hU
  have hmid := TateCohomology.tate_exact₂ hSE n
  -- `hmid` : `(ShortComplex.mk (Θ(f)) (Θ(g)) _).Exact`.
  refine ShortComplex.exact_of_iso ?_ hmid
  refine ShortComplex.isoMk
    (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n)
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · -- `iso.hom ≫ coeff = Θ(f) ≫ 𝟙`
    change (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).hom
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n
      = (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).f ≫ 𝟙 _
    rw [Category.comp_id]
    calc (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).hom
          ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U n
        = (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).hom
          ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).inv
          ≫ (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).f := by
            rw [unSurjColumnResidualCoeff]
      _ = (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).f := by
          rw [Iso.hom_inv_id_assoc]
  · -- `𝟙 ≫ Θ(g) = Θ(g) ≫ 𝟙`
    change 𝟙 _
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
      = (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-! ## `α ≫ β = 0` -/

omit [TotallyDisconnectedSpace G] in
/-- **The composite `α ≫ β` is zero.**  Layerwise this is `unTateMiddle_leg_zero`. -/
-- blueprint.tex cf:tate-les-lc (i) (α ≫ β = 0)
theorem unTateMiddle_comp_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1) :
    unTateMiddleι A' A A'' i j hij hexact hmono n hn ≫ unTateMiddlej A A'' j n hn = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app, unTateMiddleι_app, unTateMiddlej_app]
  exact unTateMiddle_leg_zero A' A A'' i j hij hexact hmono n V.obj

/-! ## Per-object middle exactness -/

omit [TotallyDisconnectedSpace G] in
/-- **Per-object middle exactness.**  For every object `V` of the cofinal
`UNNormImageSurjAt` subcategory, the short complex
`Θⁿ(G/V, A'(V)) →ⁱ Θⁿ(G/V, \UN_V(A)) →ʲ Θⁿ(G/V, \UN_V(A''))` is exact.

`V.property : UNNormImageSurjAt A A'' j V.obj` makes `unSurjColumn A A'' j V.obj`
short exact (`unSurjColumn_shortExact`), so the ordinary Tate LES middle
exactness `TateCohomology.tate_exact₂` gives exactness of
`ShortComplex.mk (Θ(f)) (Θ(g)) …`; the target short complex differs only by the
residual layer iso `unSurjColumnResidualLayerIso` on the left term, so exactness
transports by `ShortComplex.exact_of_iso`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer middle exactness)
theorem unTateMiddleExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk ((unTateMiddleι A' A A'' i j hij hexact hmono n hn).app V)
      ((unTateMiddlej A A'' j n hn).app V)
      (by
        have h := unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn
        have hV := NatTrans.congr_app h V
        simpa using hV)).Exact :=
  unTateMiddle_leg_exact A' A A'' i j hij hexact hmono n V.obj V.property

/-! ## The finiteness obligation `[∀ V, Finite (F₁.obj V)]` (task `-6-2-1-1-1`)

The cofiltered-limit exactness combinator
`ClassFieldTheory.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`) requires `[∀ V, Finite (F₁.obj V)]`: each finite layer
of the leading term is a finite module.  For the middle-node input diagrams the
leading layer object `F₁.obj V` is the finite-layer Tate group
`Θⁿ(G/V, A'(V))`, i.e. `(tateCohomologyFunctor n).obj ((unResidualFamily …).residualRep V.obj)`.

**Design decision.**  Finiteness of a finite-layer Tate group is only available
at `k = ℤ` under `Module.Finite ℤ`: it is the finite case of
`foundations:annihilation` (`TateCohomology.finite_tateCohomology`, the same
input behind `finite_tateProfiniteLayer`), which needs the coefficient module to
be finitely generated over `ℤ` and the acting group `G/V` finite.  The generic
input assembly above is stated over an arbitrary `CommRing k`, so a *global*
`Finite` instance cannot be attached to the generic `unTateMiddleF₁` term.  We
therefore supply the obligation as a **reusable lemma specialised at `k = ℤ`**
(`finite_unFlexibilityDiagram_obj` and its `unTateMiddleF₁` corollary), which the
three consumers `class-formations-6-2-2`, `-6-2-3`, `-6-2-4` discharge with
`haveI : ∀ V, Finite _ := fun V => unTateMiddleF₁_finite …` at the point where
they apply the combinator at `k = ℤ` / `Module.Finite ℤ A'`.  The same lemma
feeds the δ-segment leading terms of task `class-formations-6-2-1-1-2` (their
leading layers are again `UNFlexibleFamily.flexibilityDiagram` objects, at the
relevant degree). -/

section Finiteness

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness of a flexibility layer** (`cf:tate-les-lc`(i), finiteness input).
For `k = ℤ` with `Module.Finite ℤ A` and any `UNFlexibleFamily A`, each layer
object `(F.flexibilityDiagram i hi).obj U = Θⁱ(G/U, A(U))` is a finite module:
the layer coefficient `A(U) = F.sub U` is a submodule of the f.g. `ℤ`-module
`A^U ⊆ A`, hence f.g. over the Noetherian ring `ℤ`; `G/U` is finite; so the
finite case of `foundations:annihilation` (`TateCohomology.finite_tateCohomology`)
applies.  This is the `[∀ V, Finite (F₁.obj V)]` input that
`shortComplex_limit_exact_of_finite` needs. -/
-- blueprint.tex profinite-cohom:topology (i) / foundations:annihilation
--   (finiteness of `Θⁱ(G/U, A(U))`)
theorem finite_unFlexibilityDiagram_obj {A : Rep ℤ G} [Module.Finite ℤ A]
    (F : UNFlexibleFamily A) (i : ℤ) (hi : i ≤ -1) (U : OpenNormalSubgroup G) :
    Finite ((F.flexibilityDiagram i hi).obj U) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `A` is f.g. over the Noetherian ring `ℤ`, hence Noetherian.
  have hAN : IsNoetherian ℤ ↑A := isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A
  -- The residual layer `A(U) = F.sub U` sits inside `A^U = Rep.quotientToInvariants A U`, which
  -- sits inside `A` as the `U`-invariants submodule.  Compose these two `Submodule.subtype`
  -- inclusions into a single *additive* map `residualRep U → A`; being additive it is
  -- automatically `ℤ`-linear for the canonical `AddCommGroup.toIntModule` structures, so
  -- it avoids the `ℤ`-module diamonds between the `Rep`/submodule module instances and
  -- the canonical one that `finite_tateCohomology` consumes.  It is injective (a
  -- composite of injective subtype maps), and `A` is Noetherian, so
  -- `Module.Finite.of_injective` makes `residualRep U` a finite `ℤ`-module.
  let ιUA : ↥(Rep.quotientToInvariants A U.toSubgroup) →+ ↑A :=
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp U.toSubgroup.subtype)).subtype.toAddMonoidHom
  let ιsub : ↑(F.residualRep U) →+ ↑A := ιUA.comp (F.sub U).subtype.toAddMonoidHom
  have hinj : Function.Injective ⇑ιsub := by
    have : ⇑ιsub = ⇑ιUA ∘ ⇑(F.sub U).subtype := by
      ext x; rfl
    rw [this]
    exact (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  -- `toIntLinearMap` lives over `AddCommGroup.toIntModule`; the ambient finiteness hypothesis and
  -- the goal are over `hV2` (the default since Mathlib #44219). The ℤ-module structures agree.
  have hfinSub : Module.Finite ℤ (F.residualRep U) := by
    -- Work over `AddCommGroup.toIntModule` (what `toIntLinearMap` produces) with local instances,
    -- so synthesis agrees with the maps' types; then transport to `hV2` (ℤ-module structures
    -- agree).
    have hfin0 : Module.Finite ℤ A := inferInstance
    have key : @Module.Finite ℤ (↑(F.residualRep U)) _ _ (AddCommGroup.toIntModule _) := by
      let : Module ℤ (↑(F.residualRep U)) := AddCommGroup.toIntModule _
      let : Module ℤ (↑A) := AddCommGroup.toIntModule _
      have : Module.Finite ℤ (↑A) := by
        convert hfin0 using 2; exact Subsingleton.elim _ _
      have : IsNoetherian ℤ (↑A) := isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A
      exact Module.Finite.of_injective ιsub.toIntLinearMap hinj
    convert key using 2; exact Subsingleton.elim _ _
  -- `Θⁱ(G/U, A(U))` is finite by the finite case of `foundations:annihilation`.
  exact TateCohomology.finite_tateCohomology (F.residualRep U) i

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness of the middle-node leading layers** `F₁.obj V = Θⁿ(G/V, A'(V))`
(`cf:tate-les-lc`(i)).  Specialisation of `finite_unFlexibilityDiagram_obj` to the
leading term `unTateMiddleF₁` of the middle-node input assembly, at `k = ℤ` with
`Module.Finite ℤ A'`.  Consumers apply the exactness combinator by supplying
`haveI : ∀ V, Finite ((unTateMiddleF₁ …).obj V) := fun V => unTateMiddleF₁_finite …`. -/
-- blueprint.tex cf:tate-les-lc (i) (finiteness of the F₁ layers)
theorem unTateMiddleF₁_finite (A' A A'' : Rep ℤ G) [Module.Finite ℤ A']
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0) (n : ℤ) (hn : n ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    Finite ((unTateMiddleF₁ A' A A'' i j hij n hn).obj V) :=
  finite_unFlexibilityDiagram_obj (unResidualFamily A' A A'' i j hij) n hn V.obj

end Finiteness

end ClassFieldTheory
