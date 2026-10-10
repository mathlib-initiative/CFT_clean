/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecSES


/-!
# The shifted layer inflation natural transformation and the RIGHT-term kernel

This module builds, over the finite-layer index category `LayerInfResIndexCat U`,
the **source (LEFT) functor** of the *shifted* layer inflation

  `layerInfResShiftLeft B n U : V ↦ Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`,

together with the **shifted layer inflation natural transformation**

  `layerInfResShiftInf B n U : layerInfResShiftLeft B n U ⟶ layerInfResShiftMid B n U`

(componentwise the abstract inflation `inf (shiftUp (B^V)) (U⧸V) n`), and finally
re-exhibits the RIGHT term functor `layerKerInfRight B (m+1) U`
(`ContinuousInfResRecSES.lean`) as a **categorical kernel**

  `layerKerInfRightKernelIso B m U :`
  `  layerKerInfRight B (m+1) U ≅ kernel (layerInfResShiftInf B (m+2) U)`.

This is child `-1` of the dimension-shift bridge decomposition of
`layerKerInfRightSuccMidColimIso` (`ContinuousInfResRecColim.lean`): once the
RIGHT term is a categorical kernel of a natural transformation, the assembly
applies `PreservesKernel.iso` (AB5: filtered `colim` preserves kernels) and
`Limits.kernel.mapIso` at the COLIMIT level to descend the colimit-level
inflation intertwining to the kernels (no per-layer degree-`1` vanishing is
consumed).

## Faithfulness

The LEFT functor is stated with the **honest, non-constant** source term
`(shiftUp (B^V))^{U⧸V} = (layerInfResShiftFixed B V).quotientToInvariants (U⧸V)`,
which genuinely varies with `V` (there is no coefficient-level identification with
a constant `Hⁿ(G⧸U, (shiftUp B)^U)`).  Its transition maps are the honest
change-of-group inflation-source maps: the invariants change-of-group inclusion
`quotInvariantsChange` composed with the `quotientToInvariants`-functoriality of
the shifted coefficient inclusion `layerInfResShiftCoeffIncl`.  The inflation
natural transformation's component is verbatim `inf (shiftUp (B^V)) (U⧸V) n` (its
source is *exactly* the LEFT term, so no source left iso is required — unlike
`layerInfResInf`, whose constant left term needs `layerInfResLeftIso`).

## Main definitions

* `ContinuousCohomology.layerInfResShiftLeft` — the LEFT (inflation-source)
  functor `V ↦ Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`.
* `ContinuousCohomology.layerInfResShiftInf` — the shifted layer inflation
  `layerInfResShiftLeft ⟶ layerInfResShiftMid`.
* `ContinuousCohomology.layerKerInfRightKernelIso` — the identification of the
  RIGHT term with `kernel (layerInfResShiftInf B (m+2) U)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open TateCohomology (inf shiftUp quotMap quotInvariantsChange inf_change_of_group
  quotMap_comp_mk' shiftUpChange shiftUpMap shiftUpHom indChange indMap
  cokernelπ_shiftUpChange cokernelπ_shiftUpMap kerInflationFunctor kerInflationFunctorChange
  kerInflationShiftFunctorChange kerInflationFunctor_map_comp_ι kerInflationFunctorChange_comp_ι
  shiftUpFunctor shiftUpFunctor_map)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (B : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-! ## The coefficient morphism of the shifted inflation-source transition -/

/-- **The coefficient morphism of the shifted inflation-source transition map**
for `V' ≤ V ≤ U` (all open normal): the change-of-group invariants inclusion
`quotInvariantsChange` (on the invariants of `shiftUp (B^V)` along the quotient
surjection `q = QuotientGroup.map V' V id : G⧸V' ↠ G⧸V`) followed by the
`quotientToInvariants`-functoriality of the descended shifted coefficient
inclusion `layerInfResShiftCoeffIncl B h : Rep.res q (shiftUp (B^V)) ⟶
shiftUp (B^{V'})`.  Underlying map: the shifted change-of-group map
`layerInfResSESbX2RawFull` restricted to the invariants.

`@[implicit_reducible]`: a transparent wrapper — a composite of two known maps —
`quotInvariantsChange` and a functor image of `layerInfResShiftCoeffIncl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation-source coefficient morphism
@[implicit_reducible]
noncomputable def layerInfResShiftLeftCoeffMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    Rep.res (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
          (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
        ((layerInfResShiftFixed B V).quotientToInvariants (layerImgQuot U V)) ⟶
      (layerInfResShiftFixed B V').quotientToInvariants (layerImgQuot U V') :=
  quotInvariantsChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h)
      (layerInfResShiftFixed B V)
    ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U V')).map
        (layerInfResShiftCoeffIncl B h)

/-- The underlying vector action of the shifted inflation-source coefficient
morphism: on an invariant vector `x ∈ (shiftUp (B^V))^{U⧸V}`, it is the shifted
change-of-group map `layerInfResSESbX2RawFull B h` on the underlying vector. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[simp]
theorem layerInfResShiftLeftCoeffMap_val {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V)
    (x : ((layerInfResShiftFixed B V).quotientToInvariants (layerImgQuot U V)).V) :
    (((layerInfResShiftLeftCoeffMap B U h).hom x :
        ((layerInfResShiftFixed B V').quotientToInvariants (layerImgQuot U V')).V) :
        (layerInfResShiftFixed B V').V)
      = layerInfResSESbX2RawFull B h (x : (layerInfResShiftFixed B V).V) :=
  rfl

/-- Identity law of the shifted inflation-source coefficient morphism, on underlying
linear maps (the spelling of the coefficient goal of `groupCohomology.map_congr`): for
`V' = V` it is the identity (`layerInfResSESbX2RawFull_refl` on invariant vectors). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftLeftCoeffMap_refl_toLinearMap {V : Subgroup G} [V.Normal] :
    (layerInfResShiftLeftCoeffMap B U (le_refl V)).hom.toLinearMap = LinearMap.id := by
  ext x
  rw [LinearMap.id_apply]
  exact (layerInfResShiftLeftCoeffMap_val B U _ x).trans
    (LinearMap.congr_fun (layerInfResSESbX2RawFull_refl B V) _)

/-- Composition law of the shifted inflation-source coefficient morphisms, on underlying
linear maps (the spelling of the coefficient goal of `groupCohomology.map_congr` after
`Rep.hom_comp_toLinearMap`/`Rep.resMap_hom_toLinearMap`): `layerInfResSESbX2RawFull_comp`
on invariant vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftLeftCoeffMap_comp_toLinearMap {W V' V : Subgroup G}
    [W.Normal] [V'.Normal] [V.Normal] (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    (layerInfResShiftLeftCoeffMap B U h₂).hom.toLinearMap ∘ₗ
        (layerInfResShiftLeftCoeffMap B U h₁).hom.toLinearMap =
      (layerInfResShiftLeftCoeffMap B U (h₂.trans h₁)).hom.toLinearMap := by
  ext x
  rw [LinearMap.comp_apply]
  exact ((layerInfResShiftLeftCoeffMap_val B U h₂ _).trans
    (congrArg _ (layerInfResShiftLeftCoeffMap_val B U h₁ x))).trans
    ((LinearMap.congr_fun (layerInfResSESbX2RawFull_comp B h₁ h₂) _).trans
      (layerInfResShiftLeftCoeffMap_val B U (h₂.trans h₁) x).symm)

/-! ## The shifted inflation-source transition on cohomology -/

/-- **The shifted inflation-source transition** for `V' ≤ V ≤ U`:
`Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V}) ⟶
 Hⁿ((G⧸V')/(U⧸V'), (shiftUp (B^{V'}))^{U⧸V'})`, the `groupCohomology.map` of the
induced sub-quotient projection `q̄ = quotMap q (U⧸V') (U⧸V)` and the coefficient
morphism `layerInfResShiftLeftCoeffMap`.  These are the transition maps of the
LEFT (inflation-source) functor `layerInfResShiftLeft`.

`@[implicit_reducible]`: a transparent wrapper — `groupCohomology.map` of the known group hom and
`layerInfResShiftLeftCoeffMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation-source transition
@[implicit_reducible]
noncomputable def layerInfResShiftLeftInflMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (n : ℕ) :
    groupCohomology ((layerInfResShiftFixed B V).quotientToInvariants (layerImgQuot U V)) n ⟶
      groupCohomology ((layerInfResShiftFixed B V').quotientToInvariants (layerImgQuot U V')) n :=
  groupCohomology.map
    (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
    (layerInfResShiftLeftCoeffMap B U h) n

/-- Identity law of the shifted inflation-source transition: for `V' = V` the
induced sub-quotient projection is the identity and the coefficient morphism
reduces to `𝟙` (`layerInfResSESbX2RawFull_refl`), so `groupCohomology.map_id`
applies via `map_hom_congr`.  Mirrors `layerInfResShiftInflMap_refl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftLeftInflMap_refl {V : Subgroup G} [V.Normal] (n : ℕ) :
    layerInfResShiftLeftInflMap B U (le_refl V) n = 𝟙 _ := by
  have hf : quotMap (QuotientGroup.map V V (MonoidHom.id G) (by simp))
        (layerImgQuot U V) (layerImgQuot U V) (layerImgQuot_le_comap U (le_refl V))
      = MonoidHom.id ((G ⧸ V) ⧸ layerImgQuot U V) := by
    ext g
    rw [quotMap_comp_mk', MonoidHom.comp_assoc, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.map_mk, MonoidHom.id_apply]
  rw [layerInfResShiftLeftInflMap]
  refine Eq.trans (groupCohomology.map_congr hf ?_ n)
    (groupCohomology.map_id
      (B := (layerInfResShiftFixed B V).quotientToInvariants (layerImgQuot U V)) (n := n))
  rw [layerInfResShiftLeftCoeffMap_refl_toLinearMap]
  rfl

/-- Composition law of the shifted inflation-source transition (transitivity for
`W ≤ V' ≤ V`): `groupCohomology.map_comp` collapses the composite, whose group hom
composition is the sub-quotient projection-tower identity and whose coefficient
composition is the invariants-restricted `layerInfResSESbX2RawFull_comp`, bridged
by `map_hom_congr`.  Mirrors `layerInfResShiftInflMap_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftLeftInflMap_comp {W V' V : Subgroup G}
    [W.Normal] [V'.Normal] [V.Normal] (h₁ : V' ≤ V) (h₂ : W ≤ V') (n : ℕ) :
    layerInfResShiftLeftInflMap B U h₁ n ≫ layerInfResShiftLeftInflMap B U h₂ n
      = layerInfResShiftLeftInflMap B U (h₂.trans h₁) n := by
  have hf : (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁))
        (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h₁)).comp
      (quotMap (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
        (layerImgQuot U W) (layerImgQuot U V') (layerImgQuot_le_comap U h₂))
      = quotMap (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂.trans h₁))
        (layerImgQuot U W) (layerImgQuot U V) (layerImgQuot_le_comap U (h₂.trans h₁)) := by
    ext g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← MonoidHom.comp_apply (quotMap (QuotientGroup.map W V' _ _) _ _ _), quotMap_comp_mk',
      MonoidHom.comp_apply, ← MonoidHom.comp_apply (quotMap (QuotientGroup.map V' V _ _) _ _ _),
      quotMap_comp_mk', quotMap_comp_mk']
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.map_mk,
      MonoidHom.id_apply]
  have hcomp := groupCohomology.map_comp
    (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h₁))
    (quotMap (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
      (layerImgQuot U W) (layerImgQuot U V') (layerImgQuot_le_comap U h₂))
    (layerInfResShiftLeftCoeffMap B U h₁) (layerInfResShiftLeftCoeffMap B U h₂) n
  rw [layerInfResShiftLeftInflMap, layerInfResShiftLeftInflMap, layerInfResShiftLeftInflMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr hf ?_ n
  rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
    layerInfResShiftLeftCoeffMap_comp_toLinearMap]

/-! ## The LEFT (inflation-source) functor over `LayerInfResIndexCat U` -/

/-- The **object value** of the LEFT (inflation-source) functor at a layer
`V ≤ U`: `Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`, the source of the abstract
inflation `inf (shiftUp (B^V)) (U⧸V) n`.

`@[implicit_reducible]`: a transparent wrapper — `groupCohomology` of a known coefficient. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation-source layer object
@[implicit_reducible]
noncomputable def layerInfResShiftLeftObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  groupCohomology
    ((layerInfResShiftFixed B (V.obj.unop : Subgroup G)).quotientToInvariants
      (layerImgQuot U (V.obj.unop : Subgroup G))) n

/-- The **transition map** of the LEFT (inflation-source) functor for
`V' ≤ V ≤ U`: the shifted inflation-source transition `layerInfResShiftLeftInflMap`.

`@[implicit_reducible]`: a transparent wrapper — a relabel of `layerInfResShiftLeftInflMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation-source layer transition
@[implicit_reducible]
noncomputable def layerInfResShiftLeftMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResShiftLeftObj B n U V ⟶ layerInfResShiftLeftObj B n U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  layerInfResShiftLeftInflMap B U h n

theorem layerInfResShiftLeftMap_refl {V : LayerInfResIndexCat U} :
    layerInfResShiftLeftMap B n U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  exact layerInfResShiftLeftInflMap_refl B U n

theorem layerInfResShiftLeftMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResShiftLeftMap B n U h₁ ≫ layerInfResShiftLeftMap B n U h₂
      = layerInfResShiftLeftMap B n U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  exact layerInfResShiftLeftInflMap_comp B U h₁ h₂ n

/-- The **LEFT (inflation-source) functor** `V ↦ Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`
over `LayerInfResIndexCat U`, with the shifted inflation-source transition maps.
This is the source functor of the shifted layer inflation natural transformation
`layerInfResShiftInf`.  It is the honest, non-constant source term (mirroring
`layerInfResSESaX1Coh`, but with the *shifted* coefficient and honest
change-of-group transitions rather than the constant-value identification).

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `layerInfResShiftLeftObj` /
`layerInfResShiftLeftMap`, the laws being `Prop`s. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation-source functor
@[implicit_reducible]
noncomputable def layerInfResShiftLeft : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResShiftLeftObj B n U V
  map {P Q} f := layerInfResShiftLeftMap B n U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResShiftLeftMap_refl B n U
  map_comp _ _ := (layerInfResShiftLeftMap_comp B n U _ _).symm

@[simp]
theorem layerInfResShiftLeft_obj (V : LayerInfResIndexCat U) :
    (layerInfResShiftLeft B n U).obj V = layerInfResShiftLeftObj B n U V :=
  rfl

/-! ## The shifted layer inflation natural transformation -/

/-- **Component of the shifted layer inflation** `layerInfResShiftInf` at a layer
`V ≤ U`: the abstract inflation `inf (shiftUp (B^V)) (U⧸V) n`, whose source is
*exactly* the LEFT term `Hⁿ((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})` (so — unlike
`layerInfResInf`, whose constant left term needs `layerInfResLeftIso` — no source
left iso is required).

`@[implicit_reducible]`: a transparent wrapper — the inflation `inf` at a known coefficient. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation component at layer V
@[implicit_reducible]
noncomputable def layerInfResShiftInfApp (V : LayerInfResIndexCat U) :
    (layerInfResShiftLeft B n U).obj V ⟶ (layerInfResShiftMid B n U).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  inf (layerInfResShiftFixed B (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G)) n

/-- **Naturality of the shifted inflation** (subgroup form): the inflation
commutes-with-inflation square for the *shifted* coefficient along a quotient
surjection `q = QuotientGroup.map V' V id : G⧸V' ↠ G⧸V`.  Both composites unfold,
via `groupCohomology.map_comp`, to the map induced by the compatible group hom
`q̄ ∘ mk'(U⧸V') = mk'(U⧸V) ∘ q` (`quotMap_comp_mk'`) and the shifted coefficient
inclusion `layerInfResSESbX2RawFull` on the underlying vectors, so the square
commutes by `map_hom_congr`.  This is the shifted analog of `inf_change_of_group`
with the coefficient change of `layerInfResShiftInflMap` folded in. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation naturality (subgroup form)
theorem layerInfResShiftInf_naturality_aux {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (n : ℕ) :
    layerInfResShiftLeftInflMap B U h n
        ≫ inf (layerInfResShiftFixed B V') (layerImgQuot U V') n
      = inf (layerInfResShiftFixed B V) (layerImgQuot U V) n
          ≫ layerInfResShiftInflMap B h n := by
  rw [layerInfResShiftLeftInflMap, layerInfResShiftInflMap, inf, inf,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (quotMap_comp_mk' _ _ _ _) ?_ n
  ext x
  rfl

/-- **The shifted layer inflation natural transformation**
`layerInfResShiftLeft ⟶ layerInfResShiftMid`: componentwise the abstract
inflation `inf (shiftUp (B^V)) (U⧸V) n` (`layerInfResShiftInfApp`).  Naturality is
the shifted inflation-commutes-with-inflation square
`layerInfResShiftInf_naturality_aux`.  Mirrors `layerInfResInf` (whose left term
is constant) and `layerInfResShiftMidMap_comp`.

`@[implicit_reducible]`: a transparent wrapper — `NatTrans.mk` of `layerInfResShiftInfApp`,
naturality a `Prop`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted inflation natural transformation
@[implicit_reducible]
noncomputable def layerInfResShiftInf :
    layerInfResShiftLeft B n U ⟶ layerInfResShiftMid B n U where
  app V := layerInfResShiftInfApp B n U V
  naturality {X Y} f := by
    have : (X.obj.unop : Subgroup G).Normal := X.obj.unop.isNormal'
    have : (Y.obj.unop : Subgroup G).Normal := Y.obj.unop.isNormal'
    have h : (Y.obj.unop : Subgroup G) ≤ (X.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    exact layerInfResShiftInf_naturality_aux B U h n

@[simp]
theorem layerInfResShiftInf_app (V : LayerInfResIndexCat U) :
    (layerInfResShiftInf B n U).app V = layerInfResShiftInfApp B n U V := rfl

/-! ## The RIGHT term as a categorical kernel of the shifted layer inflation -/

/-- **Per-layer identification of the RIGHT term as an inflation kernel.**  At a
layer `V ≤ U`, the RIGHT-term object value
`(layerKerInfRight B (m+1) U).obj V = (kerInflationFunctor (U⧸V) (m+2)).obj
(shiftUp (B^V)) = kernel (inf (shiftUp (B^V)) (U⧸V) (m+2))` is isomorphic to the
pointwise kernel `(kernel (layerInfResShiftInf B (m+2) U)).obj V`.

Since `(layerInfResShiftInf B (m+2) U).app V` is *definitionally*
`inf (shiftUp (B^V)) (U⧸V) (m+2)` (there is no source left iso to cancel — the
LEFT term is the honest inflation source), the iso is the composite of the
kernel-congruence bridging the two syntactic forms of the inflation with the
evaluation-preserves-kernel iso `PreservesKernel.iso` (as in `layerKerInfMidObjIso`,
without the `kernelIsIsoComp` left-leg cancellation).

`@[implicit_reducible]`: a transparent wrapper — an iso composite of `eqToIso`, `kernelIsoOfEq`
and `PreservesKernel.iso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term per-layer kernel identification
@[implicit_reducible]
noncomputable def layerKerInfRightKernelObjIso (m : ℕ) (V : LayerInfResIndexCat U) :
    (layerKerInfRight B (m + 1) U).obj V ≅
      (kernel (layerInfResShiftInf B (m + 2) U)).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  eqToIso (by rw [layerKerInfRight_obj, TateCohomology.kerInflationFunctor_obj]) ≪≫
    (kernelIsoOfEq
      (f := inf (layerInfResShiftFixed B (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2))
      (g := (layerInfResShiftInf B (m + 2) U).app V)
      (layerInfResShiftInf_app B (m + 2) U V).symm) ≪≫
    (PreservesKernel.iso ((evaluation (LayerInfResIndexCat U) (ModuleCat.{u} k)).obj V)
      (layerInfResShiftInf B (m + 2) U)).symm

/-- **Kernel-inclusion decomposition of the RIGHT-term identification.**  Composing
the per-layer identification `layerKerInfRightKernelObjIso` with the pointwise
functor-category kernel inclusion `(kernel.ι (layerInfResShiftInf B (m+2) U)).app V`
unwinds all three legs of the iso (`eqToIso` bridging the two syntactic forms of
the RIGHT-term object, `kernel.congr`, and evaluation preserving the kernel via
`PreservesKernel.iso`), leaving the abstract inflation-kernel inclusion
`kernel.ι (inf (shiftUp (B^V)) (U⧸V) (m+2))` (up to the object bridge `eqToHom`).
This is the kernel-peeling half of the RIGHT-term naturality bridge; it mirrors
`layerKerInfMidObjIso_hom_comp_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT-iso vs. kernel.ι decomposition
theorem layerKerInfRightKernelObjIso_hom_comp_ι (m : ℕ) (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (layerKerInfRightKernelObjIso B U m V).hom
        ≫ (kernel.ι (layerInfResShiftInf B (m + 2) U)).app V
      = kernel.ι (inf (layerInfResShiftFixed B (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2)) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [layerKerInfRightKernelObjIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    Category.assoc, Category.assoc]
  rw [← evaluation_obj_map (LayerInfResIndexCat U) (ModuleCat.{u} k) V
      (kernel.ι (layerInfResShiftInf B (m + 2) U)), PreservesKernel.iso_inv_ι]
  -- The kernel inclusion is now `kernel.ι (((evaluation _ _).obj V).map _)`: instantiate
  -- `kernelIsoOfEq_hom_comp_ι` at that spelling (`g := …`) so a plain `rw` matches it.
  rw [kernelIsoOfEq_hom_comp_ι
    (g := ((evaluation (LayerInfResIndexCat U) (ModuleCat.{u} k)).obj V).map
      (layerInfResShiftInf B (m + 2) U))]
  -- Residual: `eqToHom (object bridge) ≫ kernel.ι = kernel.ι`, the bridge being defeq to `𝟙`.
  rw [eqToHom_comp_iff (by rw [layerKerInfRight_obj, TateCohomology.kerInflationFunctor_obj])]
  simp

omit [TopologicalSpace G] in
/-- **Fused shifted coefficient morphism = descended coefficient inclusion.**
The shifted change-of-group map `shiftUpChange q (B^V)` (with `q = G⧸V' ↠ G⧸V`)
composed with the `shiftUp`-functoriality of the whole-quotient coefficient
inclusion `fixedIncl h` equals the descended shifted coefficient morphism
`layerInfResShiftCoeffIncl B h`.  Both sides descend, through the module-level
cokernel projections `cokernel.π (shiftUpHom (B^·)) = layerInfResShiftUpProj`, the
raw coinduced change-of-group map `layerInfResSESaX2Raw`; the identity is exactly
the characterising square `layerInfResSESbX2RawFull_fac` of
`layerInfResSESbX2RawFull` (the underlying map of `layerInfResShiftCoeffIncl`).
Proved by cancelling the cokernel epi and applying the cokernel-projection ladders
`cokernelπ_shiftUpChange` / `cokernelπ_shiftUpMap` (cf. `shiftUpChange_naturality`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — fused shifted coefficient morphism = coeff incl
theorem shiftUpChange_comp_fixedIncl_eq {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    shiftUpChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
          (Rep.quotientToInvariants B V)
        ≫ shiftUpMap (fixedIncl h)
      = layerInfResShiftCoeffIncl B h := by
  set q := QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) with hq
  have : (Rep.resFunctor (k := k) q).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have : Epi ((Rep.resFunctor q).map (cokernel.π (shiftUpHom (Rep.quotientToInvariants B V)))) :=
    (Rep.resFunctor _).map_epi _
  refine (cancel_epi
    ((Rep.resFunctor q).map (cokernel.π (shiftUpHom (Rep.quotientToInvariants B V))))).1 ?_
  rw [← Category.assoc, cokernelπ_shiftUpChange, Category.assoc, cokernelπ_shiftUpMap]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  -- Pointwise, through the API lemmas `indChange_hom_apply` / `indMap_hom_apply`: the
  -- induced change map followed by `indMap (fixedIncl h)` is `layerInfResSESaX2Raw`.
  have hx : (TateCohomology.indMap (fixedIncl (A := B) h)).hom
      ((indChange q (Rep.quotientToInvariants B V)).hom x) = layerInfResSESaX2Raw B h x := by
    funext τ
    rw [TateCohomology.indMap_hom_apply, TateCohomology.indChange_hom_apply,
      layerInfResSESaX2Raw_apply]
    rfl
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [hx]
  have hf := layerInfResSESbX2RawFull_fac B h x
  rw [← layerInfResShiftCoeffIncl_hom_toLinearMap] at hf
  exact hf.symm

/-- **RIGHT-term transition vs. kernel inclusion (layer form).**  The hand-built
RIGHT transition `layerKerInfRightMap B (m+1) U h` (the shifted change map
`kerInflationShiftFunctorChange` post-composed with the coefficient functoriality
of `fixedIncl h`), composed with the abstract inflation-kernel inclusion
`kernel.ι (inf (shiftUp (B^{V'})) (U⧸V') (m+2))`, equals the domain inclusion
`kernel.ι (inf (shiftUp (B^V)) (U⧸V) (m+2))` followed by the shifted
inflation-source transition `layerInfResShiftLeftInflMap` on the invariants
cohomology.  This is the layer form of the `kernel.ι` compatibility lemma the
abstract engine leaves open for `kerInflationShiftFunctorChange`.

**Proof route.**  Peel the two coefficient-functoriality
factors (`kerInflationFunctor_map_comp_ι`, after fusing them via `Functor.map_comp`
and rewriting the fused coefficient morphism `shiftUpChange q (B^V) ≫ shiftUpMap
(fixedIncl h)` to `layerInfResShiftCoeffIncl B h` — a cokernel-descent identity via
`cokernelπ_shiftUpChange`, `cokernelπ_shiftUpMap`, `layerInfResSESbX2RawFull_fac`)
and the change factor (`kerInflationFunctorChange_comp_ι`); the residual is the
invariants-cohomology `map_hom_congr` identifying the fused change/coefficient map
with `layerInfResShiftLeftCoeffMap`.  Unfolding `kerInflationShiftFunctorChange`
(`shiftUp = cokernel …`) exposes composites whose middle objects are spelled
`(kerInflationFunctor _ _).obj _` rather than `kernel (inf _ _ _)`, so a bare
`rw [← Category.assoc]` / `rw [← groupCohomology.map_comp]` does not match; the change
factor is therefore peeled with the hand-associated
`kerInflationFunctorChange_comp_ι_assoc` and the residual composite is collapsed with
`groupCohomology.map_comp` applied as a term (`refine`), and closed by `congrArg`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT-term transition vs. kernel.ι (layer form)
-- Length (~50 lines). Necessary: peel two coefficient-functoriality factors and one change
-- factor off a kernel inclusion, then identify the residual `groupCohomology.map` composite;
-- the `hcoeff`/`tail` statements are long only because they spell out the produced objects so
-- the change map's codomain stays syntactically equal to the next domain. General lemma: the
-- `kernel.ι` compatibility of `kerInflationShiftFunctorChange` in `Foundations` would make this
-- a two-line corollary; not extracted here (it would touch the inherited Foundations module and
-- this layer form is its only consumer). Not circular.
theorem layerKerInfRightMap_comp_ι {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    layerKerInfRightMap B (m + 1) U h
        ≫ kernel.ι (inf (layerInfResShiftFixed B V') (layerImgQuot U V') (m + 2))
      = kernel.ι (inf (layerInfResShiftFixed B V) (layerImgQuot U V) (m + 2))
        ≫ layerInfResShiftLeftInflMap B U h (m + 2) := by
  -- Normalize the degree to the `m + 1 + 1` form produced by unfolding
  -- `layerKerInfRightMap` (defeq to `m + 2`).  Keeping the layer coefficient in the
  -- `layerInfResShiftFixed B ·` (reducible) form makes this `change` cheap.
  change layerKerInfRightMap B (m + 1) U h
        ≫ kernel.ι (inf (layerInfResShiftFixed B V') (layerImgQuot U V') (m + 1 + 1))
      = kernel.ι (inf (layerInfResShiftFixed B V) (layerImgQuot U V) (m + 1 + 1))
        ≫ layerInfResShiftLeftInflMap B U h (m + 1 + 1)
  rw [layerKerInfRightMap, TateCohomology.kerInflationShiftFunctorChange_eq]
  simp only [Functor.comp_map, shiftUpFunctor_map, Category.assoc]
  -- Fuse the two `kerInflationFunctor.map` factors and rewrite the fused coefficient
  -- morphism to the descended coefficient inclusion (`shiftUpChange_comp_fixedIncl_eq`).
  rw [← Category.assoc ((kerInflationFunctor (layerImgQuot U V') (m + 1 + 1)).map
        (shiftUpChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
          (Rep.quotientToInvariants B V))),
    ← Functor.map_comp, shiftUpChange_comp_fixedIncl_eq]
  -- Peel the fused coefficient functoriality against the codomain kernel inclusion.
  -- The peel is stated with the produced kernel object in the `Rep.res q (shiftUp …)`
  -- form (defeq to the `layerInfResShiftFixed`/functor-composite form) so that the
  -- change map's codomain stays *syntactically* equal to the new kernel domain — this
  -- is what sidesteps the `instances`-transparency motive landmine of a bare `rw`.
  have hcoeff :
      (kerInflationFunctor (layerImgQuot U V') (m + 1 + 1)).map (layerInfResShiftCoeffIncl B h)
          ≫ kernel.ι (inf (layerInfResShiftFixed B V') (layerImgQuot U V') (m + 1 + 1))
        = kernel.ι (inf (Rep.res (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
              (shiftUp (Rep.quotientToInvariants B V))) (layerImgQuot U V') (m + 1 + 1))
          ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U V')
              ⋙ groupCohomology.functor k ((G ⧸ V') ⧸ layerImgQuot U V') (m + 1 + 1)).map
              (layerInfResShiftCoeffIncl B h) :=
    kerInflationFunctor_map_comp_ι _ _ _
  rw [hcoeff]
  refine (TateCohomology.kerInflationFunctorChange_comp_ι_assoc _ _ _ _ _ _ _).trans ?_
  -- Residual: identify the fused change/coefficient `groupCohomology.map` composite
  -- with the shifted inflation-source transition via `map_hom_congr`.
  have tail :
      groupCohomology.map
          (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (layerImgQuot U V') (layerImgQuot U V)
            (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩))
          (quotInvariantsChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (layerImgQuot U V') (layerImgQuot U V)
            (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
            (shiftUp (Rep.quotientToInvariants B V))) (m + 1 + 1)
        ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U V')
            ⋙ groupCohomology.functor k ((G ⧸ V') ⧸ layerImgQuot U V') (m + 1 + 1)).map
            (layerInfResShiftCoeffIncl B h)
      = layerInfResShiftLeftInflMap B U h (m + 1 + 1) := by
    rw [Functor.comp_map, groupCohomology.functor_map]
    refine (groupCohomology.map_comp _ _ _ _ _).symm.trans ?_
    rw [layerInfResShiftLeftInflMap, layerInfResShiftLeftCoeffMap]
    refine groupCohomology.map_congr ?_ ?_ (m + 1 + 1)
    · ext g; rfl
    · ext x; rfl
  exact congrArg (kernel.ι _ ≫ ·) tail

/-- **The RIGHT term as a categorical kernel of the shifted layer inflation.**
The RIGHT-term functor `layerKerInfRight B (m+1) U` (per layer the degree-`(m+2)`
per-layer shifted inflation kernel) is isomorphic, as a functor on
`LayerInfResIndexCat U`, to the *categorical* kernel of the shifted layer
inflation natural transformation `layerInfResShiftInf B (m+2) U`.

This re-exhibits the hand-built RIGHT term (whose transition maps are the
abstract shifted change maps `layerKerInfRightMap`) as a kernel of a natural
transformation, so that the assembly child can apply `Limits.kernel.mapIso` to
descend the inflation intertwining (child `-2`) to the kernels.

The per-layer components are `layerKerInfRightKernelObjIso`.  Naturality — that
the hand-built RIGHT transition maps `layerKerInfRightMap` (the abstract shifted
change maps `kerInflationShiftFunctorChange` ∘ coefficient functoriality) agree,
under the per-layer kernel identifications, with `kernel.map` of the
`layerInfResShiftInf` naturality squares — is the residual analytic content,
proved below from `layerKerInfRightMap_comp_ι` (the layer form of the `kernel.ι`
compatibility lemma the abstract engine leaves open for
`kerInflationShiftFunctorChange`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term ≅ kernel(shifted layer inflation)
noncomputable def layerKerInfRightKernelIso (m : ℕ) :
    layerKerInfRight B (m + 1) U ≅ kernel (layerInfResShiftInf B (m + 2) U) :=
  NatIso.ofComponents (fun V => layerKerInfRightKernelObjIso B U m V) (by
    intro X Y f
    have : (X.obj.unop : Subgroup G).Normal := X.obj.unop.isNormal'
    have : (Y.obj.unop : Subgroup G).Normal := Y.obj.unop.isNormal'
    have h : (Y.obj.unop : Subgroup G) ≤ (X.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    -- Cancel the pointwise functor-category kernel inclusion at `Y` (a mono, since
    -- `kernel.ι (layerInfResShiftInf …)` is mono in the functor category and evaluation
    -- at `Y` preserves it via `PreservesKernel.iso`).
    have : Mono ((kernel.ι (layerInfResShiftInf B (m + 2) U)).app Y) :=
      (NatTrans.mono_iff_mono_app (kernel.ι (layerInfResShiftInf B (m + 2) U))).mp
        inferInstance Y
    refine (cancel_mono ((kernel.ι (layerInfResShiftInf B (m + 2) U)).app Y)).1 ?_
    rw [Category.assoc, layerKerInfRightKernelObjIso_hom_comp_ι B U m Y, Category.assoc,
      show (kernel (layerInfResShiftInf B (m + 2) U)).map f
            ≫ (kernel.ι (layerInfResShiftInf B (m + 2) U)).app Y
          = (kernel.ι (layerInfResShiftInf B (m + 2) U)).app X
            ≫ (layerInfResShiftLeft B (m + 2) U).map f from
        (kernel.ι (layerInfResShiftInf B (m + 2) U)).naturality f,
      ← Category.assoc (layerKerInfRightKernelObjIso B U m X).hom,
      layerKerInfRightKernelObjIso_hom_comp_ι B U m X]
    -- Goal: `(layerKerInfRight).map f ≫ kernel.ι (inf B^Y)`
    --      = `kernel.ι (inf B^X) ≫ (layerInfResShiftLeft).map f`.
    -- Re-elaborate to the hand-built transition forms (`change` recomputes the composite's
    -- middle object consistently), then close by `layerKerInfRightMap_comp_ι`.
    change layerKerInfRightMap B (m + 1) U h
          ≫ kernel.ι (inf (layerInfResShiftFixed B (Y.obj.unop : Subgroup G))
              (layerImgQuot U (Y.obj.unop : Subgroup G)) (m + 2))
        = kernel.ι (inf (layerInfResShiftFixed B (X.obj.unop : Subgroup G))
              (layerImgQuot U (X.obj.unop : Subgroup G)) (m + 2))
          ≫ layerInfResShiftLeftInflMap B U h (m + 2)
    exact layerKerInfRightMap_comp_ι B U (h := h)
  )

end ContinuousCohomology
