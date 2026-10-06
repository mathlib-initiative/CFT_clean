/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousInfResDiagram
import CFT.ProfiniteCohomology.RepForgetExact

/-!
# Part 7: the first term functor `X₁ = (A^V)^{U/V}` of SES (a) as a layer functor

This helper module is the shared home for the SES-(a) layer-functor scaffold
(parent task `triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-2-1-1`).  It builds, over
the index category `LayerInfResIndexCat U` of the finite-layer abstract
inflation–restriction diagram, the **first term functor** of the non-vanishing
dimension-shift short exact sequence

`(a)  0 → Aᴴ → Iᴴ → B → 0`

of `CFT.Foundations.invSESa`, instantiated at each layer `V ∈ LayerInfResIndexCat U`
at group `G ⧸ V`, module `Rep.quotientToInvariants A V = A^V`, and subgroup `layerImgQuot U V =
U/V`.

At each layer the first term is (by `invSESa`'s definition, unfolding
`shiftUpInvariantsShortComplex`)
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁ = (Rep.quotientToInvariants A
V).quotientToInvariants (U/V)`,
whose underlying `ModuleCat k` is `(A^V)^{U/V}`.  This module builds that term at
the *module* (`forget₂` to `ModuleCat k`) level:

* `layerInfResSESaX1Obj` — the object value at each `V`, the underlying module of
  `(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁`;
* `layerInfResSESaX1Map` — the transition map for `V' ≤ V`, the map on
  `(A^V)^{U/V} → (A^{V'})^{U/V'}` induced by the equivariant coefficient inclusion
  `A^V ↪ A^{V'}` (`layerInfResCoeffIncl`), restricted to the invariants terms;
* `layerInfResSESaX1` — the assembled functor `LayerInfResIndexCat U ⥤ ModuleCat k`.

This mirrors the `layerInfResRangeMap` / `layerInfResCoeffIncl` / `layerInfResRawInfl`
→ `layerInfResRightMap` → `layerInfResRight` assembly of
`ContinuousInfResDiagram.lean`, but on the underlying module (`forget₂`) rather
than on cohomology.  The transition maps are stated faithfully as those induced
by the coefficient inclusion `A^V ↪ A^{V'}`, not merely asserted constant.
-/

open CategoryTheory
open CFT.Foundations (ind ind_ρ_apply)

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- The **object value** of the SES-(a) first-term functor at a layer
`V ≤ U`: the underlying `ModuleCat k` of the first term
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁ = (Rep.quotientToInvariants A
V).quotientToInvariants (U/V)`,
i.e. `(A^V)^{U/V}`.  Taken literally as `forget₂` of the SES-(a) term of
`CFT.Foundations.invSESa`, so it is *definitionally* the first module of SES (a)
instantiated at this layer. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) first term (A^V)^{U/V}
@[implicit_reducible]
noncomputable def layerInfResSESaX1Obj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).X₁

theorem layerInfResSESaX1Obj_def (V : LayerInfResIndexCat U) :
    layerInfResSESaX1Obj A U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        ModuleCat.of k
          (Representation.invariants
            ((Rep.quotientToInvariants A (V.obj.unop : Subgroup G)).ρ.comp
              (layerImgQuot U (V.obj.unop : Subgroup G)).subtype)) :=
  rfl

/-- **Invariance content of the coefficient inclusion on the SES-(a) first term.**
For `V' ≤ V ≤ U` (open normal), the equivariant coefficient inclusion
`A^V ↪ A^{V'}` (underlying map of `layerInfResCoeffIncl`, the value-preserving
fixed-submodule inclusion) carries the `U/V`-invariants term `(A^V)^{U/V}` into
the `U/V'`-invariants term `(A^{V'})^{U/V'}`: a `U/V`-invariant vector is
`U`-invariant in `A` (`coeff_mem_U_invariants`), hence `U/V'`-invariant. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coeff inclusion preserves the invariants term
theorem layerInfResCoeffIncl_maps_invariants {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (hVU : V ≤ (U : Subgroup G)) :
    ∀ z ∈ Representation.invariants
        ((Rep.quotientToInvariants A V).ρ.comp (layerImgQuot U V).subtype),
      Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) z ∈
        Representation.invariants
          ((Rep.quotientToInvariants A V').ρ.comp (layerImgQuot U V').subtype) := by
  intro z hz
  rw [Representation.mem_invariants]
  intro q
  obtain ⟨a, ha, hag⟩ := q.2
  apply Subtype.ext
  rw [MonoidHom.comp_apply,
    show ((layerImgQuot U V').subtype q) = QuotientGroup.mk' V' a from hag.symm]
  change (A.ρ a) (z.1 : A.V) = (z.1 : A.V)
  exact (coeff_mem_U_invariants hVU ⟨z, hz⟩) ⟨a, ha⟩

/-- **The transition map of the SES-(a) first-term functor**
`(A^V)^{U/V} ⟶ (A^{V'})^{U/V'}` for `V' ≤ V ≤ U` (all open normal): the map
induced on the invariants term by the equivariant coefficient inclusion
`A^V ↪ A^{V'}` (`layerInfResCoeffIncl`), i.e. its restriction to the invariants
submodules (invariance witnessed by `layerInfResCoeffIncl_maps_invariants`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) first term transition map
@[implicit_reducible]
noncomputable def layerInfResSESaX1Map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX1Obj A U V ⟶ layerInfResSESaX1Obj A U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  ModuleCat.ofHom
    ((Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)).restrict
      (layerInfResCoeffIncl_maps_invariants A U h V.property))

/-- Identity law for the SES-(a) first-term transition map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX1Map_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaX1Map A U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

/-- Composition law for the SES-(a) first-term transition map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX1Map_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESaX1Map A U h₁ ≫ layerInfResSESaX1Map A U h₂
      = layerInfResSESaX1Map A U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

/-- The **SES-(a) first-term functor** `V ↦ (A^V)^{U/V}` of the finite-layer
abstract inflation–restriction diagram, with the invariants-restricted
coefficient inclusions as transition maps.  Its object value is
`layerInfResSESaX1Obj` (the underlying module of `(invSESa (Rep.quotientToInvariants A V)
(U/V)).X₁`);
its transition maps are `layerInfResSESaX1Map`, with functoriality laws
`layerInfResSESaX1Map_refl` / `layerInfResSESaX1Map_comp`.  This mirrors the shape
of `layerInfResRight`, but on the underlying module (`forget₂`) rather than on
cohomology. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) first term functor
@[implicit_reducible]
noncomputable def layerInfResSESaX1 : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESaX1Obj A U V
  map {P Q} f := layerInfResSESaX1Map A U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESaX1Map_refl A U
  map_comp _ _ := (layerInfResSESaX1Map_comp A U _ _).symm

@[simp]
theorem layerInfResSESaX1_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESaX1 A U).obj V = layerInfResSESaX1Obj A U V :=
  rfl

/-! ## The middle term functor `X₂ = I^{U/V}` (coinduced middle term)

At each layer `V ∈ LayerInfResIndexCat U` the middle term of SES (a) is
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₂`
`= (Rep.quotientToInvariantsFunctor k (U/V)).obj (ind (Rep.quotientToInvariants A V))`, i.e. the
`(U/V)`-invariants of the coinduced (`Ind_{G⧸V}`) middle module `Ind_{G⧸V}(A^V)`
— underlying module `I^{U/V}`, a submodule of `G⧸V → (A^V)`.

The transition map for `V' ≤ V` is the change-of-group map on the coinduced
module `Ind_{G⧸V}(A^V) → Ind_{G⧸V'}(A^{V'})` along the quotient tower
`q : G⧸V' ↠ G⧸V` (precomposition, `LinearMap.funLeft`) and the equivariant
coefficient inclusion `A^V ↪ A^{V'}` (postcomposition, `layerInfResCoeffIncl`),
restricted to `(U/V)`-invariants. -/

/-- **The raw change-of-group map on the coinduced middle module**
`Ind_{G⧸V}(A^V) → Ind_{G⧸V'}(A^{V'})` for `V' ≤ V`: precompose a function
`x : G⧸V → A^V` with the quotient projection `q : G⧸V' ↠ G⧸V`
(`LinearMap.funLeft`) and postcompose with the coefficient inclusion
`A^V ↪ A^{V'}` (`Submodule.inclusion (invariants_comp_subtype_mono h)`), i.e.
`x ↦ (τ' ↦ incl (x (q τ')))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coinduced change-of-group map
@[implicit_reducible]
noncomputable def layerInfResSESaX2Raw {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    ((ind (Rep.quotientToInvariants A V)).V) →ₗ[k] ((ind (Rep.quotientToInvariants A V')).V) :=
  (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)).compLeft (G ⧸ V') ∘ₗ
    LinearMap.funLeft k _ (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))

omit [TopologicalSpace G] in
@[simp]
theorem layerInfResSESaX2Raw_apply {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (x : (ind (Rep.quotientToInvariants A V)).V) (τ : G ⧸ V') :
    layerInfResSESaX2Raw A h x τ
      = Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
          (x (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) τ)) :=
  rfl

/-- **Invariance content of the coinduced change-of-group map** (the genuine
functorial input): for `V' ≤ V ≤ U`, the raw change-of-group map
`layerInfResSESaX2Raw A h` carries the `(U/V)`-invariants term `I^{U/V}` of
`Ind_{G⧸V}(A^V)` into the `(U/V')`-invariants term `I^{U/V'}` of
`Ind_{G⧸V'}(A^{V'})`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group preserves the invariants term
theorem layerInfResSESaX2Raw_maps_invariants {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (hVU : V ≤ (U : Subgroup G)) :
    ∀ z ∈ Representation.invariants
        ((ind (Rep.quotientToInvariants A V)).ρ.comp (layerImgQuot U V).subtype),
      layerInfResSESaX2Raw A h z ∈
        Representation.invariants
          ((ind (Rep.quotientToInvariants A V')).ρ.comp (layerImgQuot U V').subtype) := by
  -- `hVU` is part of the stated interface but not needed by the proof.
  have _ := hVU
  intro z hz
  rw [Representation.mem_invariants]
  intro u'
  funext τ
  change ((ind (Rep.quotientToInvariants A V')).ρ ((layerImgQuot U V').subtype u')
      (layerInfResSESaX2Raw A h z)) τ = layerInfResSESaX2Raw A h z τ
  simp only [ind_ρ_apply, layerInfResSESaX2Raw_apply]
  -- Equivariance of the coefficient inclusion along the layer-group tower map.
  have hcomm := Rep.hom_comm_apply (layerInfResCoeffIncl A U h) u'
    (z (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)
      (((layerImgQuot U V').subtype u')⁻¹ * τ)))
  simp only [Rep.res_obj_ρ, MonoidHom.comp_apply, layerInfResCoeffIncl,
    Rep.hom_ofHom] at hcomm
  refine hcomm.symm.trans ?_
  -- Now use `(U/V)`-invariance of `z` for the element `rangeMap u'`.
  have hzinv := hz (layerInfResRangeMap U h u')
  have hzv := congrFun hzinv
    (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) τ)
  simp only [MonoidHom.comp_apply, ind_ρ_apply] at hzv
  have harg : (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
        (((layerImgQuot U V').subtype u')⁻¹ * τ)
      = ((layerImgQuot U V).subtype (layerInfResRangeMap U h u'))⁻¹ *
          QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) τ := by
    rw [map_mul, map_inv]
    rw [show ((layerImgQuot U V).subtype (layerInfResRangeMap U h u') : G ⧸ V)
        = QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)
            ((layerImgQuot U V').subtype u') from layerInfResRangeMap_coe U h u']
  rw [harg]
  exact congrArg _ hzv

/-- The **object value** of the SES-(a) middle-term functor at a layer `V ≤ U`:
the underlying `ModuleCat k` of the middle term
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₂`, i.e. the coinduced-middle module `I^{U/V}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) middle term I^{U/V}
@[implicit_reducible]
noncomputable def layerInfResSESaX2Obj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).X₂

theorem layerInfResSESaX2Obj_def (V : LayerInfResIndexCat U) :
    layerInfResSESaX2Obj A U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        ModuleCat.of k
          (Representation.invariants
            ((ind (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))).ρ.comp
              (layerImgQuot U (V.obj.unop : Subgroup G)).subtype)) :=
  rfl

/-- **The transition map of the SES-(a) middle-term functor**
`I^{U/V} ⟶ I^{U/V'}` for `V' ≤ V ≤ U`: the map induced on the `(U/V)`-invariants
term by the coinduced change-of-group map `layerInfResSESaX2Raw` (invariance
witnessed by `layerInfResSESaX2Raw_maps_invariants`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) middle term transition map
@[implicit_reducible]
noncomputable def layerInfResSESaX2Map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX2Obj A U V ⟶ layerInfResSESaX2Obj A U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  ModuleCat.ofHom
    ((layerInfResSESaX2Raw A h).restrict
      (layerInfResSESaX2Raw_maps_invariants A U h V.property))

/-- Identity law for the SES-(a) middle-term transition map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Map_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaX2Map A U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  funext τ
  induction τ using QuotientGroup.induction_on with
  | _ g =>
    simp only [layerInfResSESaX2Map, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq]
    rfl

/-- Composition law for the SES-(a) middle-term transition map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Map_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESaX2Map A U h₁ ≫ layerInfResSESaX2Map A U h₂
      = layerInfResSESaX2Map A U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  funext τ
  induction τ using QuotientGroup.induction_on with
  | _ g =>
    simp only [layerInfResSESaX2Map]
    rfl

/-- The **SES-(a) middle-term functor** `V ↦ I^{U/V}` of the finite-layer
abstract inflation–restriction diagram, with the invariants-restricted coinduced
change-of-group maps as transition maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) middle term functor
@[implicit_reducible]
noncomputable def layerInfResSESaX2 : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESaX2Obj A U V
  map {P Q} f := layerInfResSESaX2Map A U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESaX2Map_refl A U
  map_comp _ _ := (layerInfResSESaX2Map_comp A U _ _).symm

@[simp]
theorem layerInfResSESaX2_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESaX2 A U).obj V = layerInfResSESaX2Obj A U V :=
  rfl

/-! ## The image term functor `X₃ = B_V` (image of the middle map)

At each layer `V ∈ LayerInfResIndexCat U` the right term of SES (a) is
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₃ = invSESaB (Rep.quotientToInvariants A V) (U/V)`
`= image ((shiftUpInvariantsShortComplex (Rep.quotientToInvariants A V) (U/V)).g)`, the image of
the middle map `g : Iᴴ → (A₁)ᴴ` — underlying module `B_V`.  The SES-(a) middle
map `g` is the image factorisation epi
`factorThruImage : Iᴴ ↠ B_V` (`(invSESa ..).g`), surjective on underlying
modules by `invSESa_shortExact`'s `epi_g` and `Rep.epi_iff_surjective`.

The transition map for `V' ≤ V` is the map on `B_V ⟶ B_{V'}` induced from the
middle-term (`X₂`) transition map `layerInfResSESaX2Map` via the universal
property of the epi `factorThruImage`: it is the unique map making the square
`proj_V ≫ (transition) = (X₂ transition) ≫ proj_{V'}` commute, constructed as the
descent of `X₂map ≫ proj_{V'}` through the surjection `proj_V` (which is
legitimate because `proj_V` and `proj_{V'}` factor `g`, and the `X₂`-transition
map carries `ker proj_V` into `ker proj_{V'}` — `layerInfResSESaX3Proj_ker_le`). -/

/-- The **object value** of the SES-(a) image-term functor at a layer `V ≤ U`:
the underlying `ModuleCat k` of the image term `(invSESa (Rep.quotientToInvariants A V) (U/V)).X₃
= invSESaB (Rep.quotientToInvariants A V) (U/V)`, i.e. the image module `B_V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image term B_V
@[implicit_reducible]
noncomputable def layerInfResSESaX3Obj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).X₃

theorem layerInfResSESaX3Obj_def (V : LayerInfResIndexCat U) :
    layerInfResSESaX3Obj A U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
            layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
          (CFT.Foundations.invSESaB (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))) :=
  rfl

/-- **The image factorisation epi `Iᴴ ↠ B_V` at module level** (`forget₂` of the
SES-(a) middle map `(invSESa (Rep.quotientToInvariants A V) (U/V)).g = factorThruImage`).  This is
the surjection through which the image-term transition maps are induced. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image factorisation Iᴴ ↠ B_V
@[implicit_reducible]
noncomputable def layerInfResSESaX3Proj (V : LayerInfResIndexCat U) :
    layerInfResSESaX2Obj A U V ⟶ layerInfResSESaX3Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).g

/-- The image factorisation epi is surjective on underlying modules
(`invSESa_shortExact`'s `epi_g` through `Rep.epi_iff_surjective`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3Proj_surjective (V : LayerInfResIndexCat U) :
    Function.Surjective (layerInfResSESaX3Proj A U V).hom := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  exact (Rep.epi_iff_surjective _).1
    (CFT.Foundations.invSESa_shortExact (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).epi_g

instance layerInfResSESaX3Proj_epi (V : LayerInfResIndexCat U) :
    Epi (layerInfResSESaX3Proj A U V) :=
  (ModuleCat.epi_iff_surjective _).2 (layerInfResSESaX3Proj_surjective A U V)

/-- **The SES-(a) `X₁ → X₂` inclusion at module level** (`forget₂` of the
SES-(a) first map `(invSESa (Rep.quotientToInvariants A V) (U/V)).f = (shiftUpInvariantsShortComplex
(Rep.quotientToInvariants A V) (U/V)).f`), the invariants of the coinduced/`ind` unit
`A^V → Ind_{G⧸V}(A^V)`: the map `Aᴴ ↪ Iᴴ` at the layer `V`.  It is the `f` of the
invariants dimension-shift short complex, whose (unconditional) middle-exactness
gives `ker g_V = range f_V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) X₁ → X₂ inclusion Aᴴ ↪ Iᴴ
@[implicit_reducible]
noncomputable def layerInfResSESaFMap (V : LayerInfResIndexCat U) :
    layerInfResSESaX1Obj A U V ⟶ layerInfResSESaX2Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).f

/-- **The kernel of the image factorisation equals the range of the `X₁ → X₂`
inclusion** (the exactness plumbing).  At each layer `V`, unconditional middle
exactness of the invariants dimension-shift short complex
`shiftUpInvariantsShortComplex (Rep.quotientToInvariants A V) (U/V)`
(`shiftUpInvariantsShortComplex_mono_f_and_exact`, transported to modules across
the faithful exact `forget₂`) gives `ker g_V = range f_V`; and
`proj_V = factorThruImage g_V` shares its kernel with `g_V` because
`g_V = factorThruImage g_V ≫ image.ι g_V` with `image.ι g_V` a mono (hence
injective on modules).  So `ker proj_V = range f_V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker proj_V = ker g_V = range f_V
theorem layerInfResSESaX3Proj_ker_eq_range (V : LayerInfResIndexCat U) :
    LinearMap.ker (layerInfResSESaX3Proj A U V).hom
      = LinearMap.range (layerInfResSESaFMap A U V).hom := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  set Aᵥ := Rep.quotientToInvariants A (V.obj.unop : Subgroup G) with hAv
  set H := layerImgQuot U (V.obj.unop : Subgroup G) with hH
  set F := forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ H)) (ModuleCat k) with hF
  set SC := CFT.Foundations.shiftUpInvariantsShortComplex Aᵥ H with hSC
  -- Unconditional middle-exactness of the invariants short complex, on modules.
  have hexact : SC.Exact :=
    (CFT.Foundations.shiftUpInvariantsShortComplex_mono_f_and_exact Aᵥ H).2
  have hSmap : (SC.map F).Exact :=
    (ShortComplex.exact_map_iff_of_faithful SC F).mpr hexact
  have hrange : LinearMap.range (F.map SC.f).hom = LinearMap.ker (F.map SC.g).hom := by
    have h := hSmap.moduleCat_range_eq_ker
    rwa [ShortComplex.map_f, ShortComplex.map_g] at h
  -- `ker g_V = ker (factorThruImage g_V)` via the mono `image.ι g_V`.
  have hkerι : LinearMap.ker (F.map (Limits.image.ι SC.g)).hom = ⊥ :=
    ModuleCat.ker_eq_bot_of_mono _
  have hkerg : LinearMap.ker (F.map SC.g).hom
      = LinearMap.ker (F.map (Limits.factorThruImage SC.g)).hom := by
    rw [show (F.map SC.g).hom = (F.map (Limits.image.ι SC.g)).hom.comp
          (F.map (Limits.factorThruImage SC.g)).hom from by
        rw [← ModuleCat.hom_comp, ← F.map_comp, Limits.image.fac]]
    exact LinearMap.ker_comp_of_ker_eq_bot _ hkerι
  -- Assemble: `ker proj_V = ker g_V = range f_V`.
  change LinearMap.ker (F.map (Limits.factorThruImage SC.g)).hom
      = LinearMap.range (F.map SC.f).hom
  rw [← hkerg, ← hrange]

/-- **f-naturality of the SES-(a) transition maps** (the genuine functorial
input deferred to a follow-up proof task).  For `V' ≤ V ≤ U` the `X₂`-transition
map `layerInfResSESaX2Map` intertwines the `X₁ → X₂` inclusions with the
`X₁`-transition map `layerInfResSESaX1Map`:
`X₁map ≫ f_{V'} = f_V ≫ X₂map`.  This holds because `f` is the invariants of the
coinduced/`ind` unit `A^V → Ind_{G⧸V}(A^V)` and the transition maps are the
coefficient inclusion `A^V ↪ A^{V'}` (on `X₁`) and the change-of-group map on
`Ind` (on `X₂`), compatible with the unit by construction. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — f-naturality of SES (a) transition maps
theorem layerInfResSESaFMap_naturality {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX1Map A U h ≫ layerInfResSESaFMap A U V'
      = layerInfResSESaFMap A U V ≫ layerInfResSESaX2Map A U h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- Both composites are morphisms of the underlying invariants modules; reduce to a
  -- pointwise computation on `G ⧸ V'`.  `f` is the invariants of the constant-inclusion
  -- unit `A^V → Ind_{G⧸V}(A^V)`, `x ↦ (τ ↦ x)`, so both routes send `x` to the constant
  -- function whose value is the coefficient inclusion `A^V ↪ A^{V'}` of `x`.
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  refine Subtype.ext ?_
  funext τ
  rfl

/-- **The descent (kernel-inclusion) content of the image-term transition map.**
For `V' ≤ V ≤ U`, the middle-term (`X₂`) transition map `layerInfResSESaX2Map`
carries the kernel of the image factorisation `proj_V : Iᴴ ↠ B_V` into the kernel
of `proj_{V'} : I^{U/V'} ↠ B_{V'}`.  Equivalently `X₂map` respects the middle map
`g` of the invariants dimension-shift SES (its kernel is `ker proj`), which holds
because `g = factorThruImage g` shares its kernel with the invariants of
`shiftUpShortComplex.g` and the `X₂`-transition map commutes with that map via
the change-of-group transition on the `(A₁)ᴴ` term.  This is the genuine
functorial input for the image-term transition maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — image-term descent condition
theorem layerInfResSESaX3Proj_ker_le {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    LinearMap.ker (layerInfResSESaX3Proj A U V).hom ≤
      LinearMap.ker ((layerInfResSESaX3Proj A U V').hom.comp
        (layerInfResSESaX2Map A U h).hom) := by
  rw [layerInfResSESaX3Proj_ker_eq_range]
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  -- f-naturality: `X₂map (f_V y) = f_{V'} (X₁map y)`.
  have key : (layerInfResSESaX1Map A U h ≫ layerInfResSESaFMap A U V').hom y
      = (layerInfResSESaFMap A U V ≫ layerInfResSESaX2Map A U h).hom y :=
    congrArg (fun m => (ModuleCat.Hom.hom m) y) (layerInfResSESaFMap_naturality A U h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  -- Rewrite the target `X₂map (f_V y)` and land in `range f_{V'} = ker proj_{V'}`.
  rw [← key]
  have hmem : (layerInfResSESaFMap A U V').hom ((layerInfResSESaX1Map A U h).hom y)
      ∈ LinearMap.range (layerInfResSESaFMap A U V').hom := ⟨_, rfl⟩
  rw [← layerInfResSESaX3Proj_ker_eq_range] at hmem
  exact LinearMap.mem_ker.mp hmem

/-- **The transition map of the SES-(a) image-term functor** `B_V ⟶ B_{V'}` for
`V' ≤ V ≤ U`: the map induced from the middle-term transition map
`layerInfResSESaX2Map` through the surjection `proj_V` (the image factorisation
`Iᴴ ↠ B_V`), i.e. the unique descent of `X₂map ≫ proj_{V'}` along the epi
`proj_V` (well-defined by `layerInfResSESaX3Proj_ker_le`).  It satisfies the
characterising square `proj_V ≫ (this) = X₂map ≫ proj_{V'}`
(`layerInfResSESaX3_fac`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image term transition map
@[implicit_reducible]
noncomputable def layerInfResSESaX3Map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX3Obj A U V ⟶ layerInfResSESaX3Obj A U V' :=
  ModuleCat.ofHom
    ((LinearMap.ker (layerInfResSESaX3Proj A U V).hom).liftQ
      ((layerInfResSESaX3Proj A U V').hom.comp (layerInfResSESaX2Map A U h).hom)
      (layerInfResSESaX3Proj_ker_le A U h) ∘ₗ
      (LinearMap.quotKerEquivOfSurjective (layerInfResSESaX3Proj A U V).hom
        (layerInfResSESaX3Proj_surjective A U V)).symm.toLinearMap)

/-- **Characterising square of the image-term transition map.**
`proj_V ≫ layerInfResSESaX3Map h = layerInfResSESaX2Map h ≫ proj_{V'}`: the
image-term transition map is the descent of the middle-term transition map along
the image factorisations. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3_fac {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX3Proj A U V ≫ layerInfResSESaX3Map A U h
      = layerInfResSESaX2Map A U h ≫ layerInfResSESaX3Proj A U V' := by
  have key :
      (layerInfResSESaX3Map A U h).hom.comp (layerInfResSESaX3Proj A U V).hom
        = (layerInfResSESaX3Proj A U V').hom.comp (layerInfResSESaX2Map A U h).hom := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (LinearMap.ker (layerInfResSESaX3Proj A U V).hom).liftQ
        ((layerInfResSESaX3Proj A U V').hom.comp (layerInfResSESaX2Map A U h).hom)
        (layerInfResSESaX3Proj_ker_le A U h)
        ((LinearMap.quotKerEquivOfSurjective (layerInfResSESaX3Proj A U V).hom
          (layerInfResSESaX3Proj_surjective A U V)).symm
          ((layerInfResSESaX3Proj A U V).hom x)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rfl
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, key]

/-- Identity law for the SES-(a) image-term transition map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3Map_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaX3Map A U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  rw [← cancel_epi (layerInfResSESaX3Proj A U V), layerInfResSESaX3_fac,
    layerInfResSESaX2Map_refl, Category.id_comp, Category.comp_id]

/-- Composition law for the SES-(a) image-term transition map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3Map_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESaX3Map A U h₁ ≫ layerInfResSESaX3Map A U h₂
      = layerInfResSESaX3Map A U (h₂.trans h₁) := by
  rw [← cancel_epi (layerInfResSESaX3Proj A U V), ← Category.assoc,
    layerInfResSESaX3_fac, Category.assoc, layerInfResSESaX3_fac,
    ← Category.assoc, layerInfResSESaX2Map_comp, layerInfResSESaX3_fac]

/-- The **SES-(a) image-term functor** `V ↦ B_V` of the finite-layer abstract
inflation–restriction diagram, with the image-factorisation-induced transition
maps.  Its object value is `layerInfResSESaX3Obj` (the underlying module of
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₃ = invSESaB`); its transition maps are
`layerInfResSESaX3Map`, with functoriality laws `layerInfResSESaX3Map_refl` /
`layerInfResSESaX3Map_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image term functor
@[implicit_reducible]
noncomputable def layerInfResSESaX3 : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESaX3Obj A U V
  map {P Q} f := layerInfResSESaX3Map A U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESaX3Map_refl A U
  map_comp _ _ := (layerInfResSESaX3Map_comp A U _ _).symm

@[simp]
theorem layerInfResSESaX3_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESaX3 A U).obj V = layerInfResSESaX3Obj A U V :=
  rfl

/-! ## Assembly: the SES-(a) natural transformations and the ShortComplex of functors

With the three term functors `layerInfResSESaX1` / `layerInfResSESaX2` /
`layerInfResSESaX3` in hand, we assemble the two SES-(a) maps `f : X₁ → X₂`
(the invariants of the constant inclusion `A ↪ Ind A`) and `g : X₂ → X₃`
(the image factorisation `Iᴴ ↠ B_V`) into natural transformations of layer
functors, then package them into a `ShortComplex (LayerInfResIndexCat U ⥤
ModuleCat k)`.  Evaluated at each layer `V` the resulting short complex is
`forget₂` of the finite SES (a) `(invSESa (Rep.quotientToInvariants A V) (U/V))`, hence short
exact by `invSESa_shortExact` transported across `repForget_exact`. -/

/-- **Component of the SES-(a) first natural transformation** `X₁ ⟶ X₂` at a
layer `V ≤ U`: the underlying-module map of the finite SES-(a) inclusion
`(invSESa (Rep.quotientToInvariants A V) (U/V)).f : (A^V)^{U/V} → I^{U/V}` (the invariants of the
constant inclusion `A ↪ Ind A`), i.e. `forget₂` of `invSESa.f`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) map f componentwise
@[implicit_reducible]
noncomputable def layerInfResSESaFApp (V : LayerInfResIndexCat U) :
    layerInfResSESaX1Obj A U V ⟶ layerInfResSESaX2Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).f

/-- **Naturality of the SES-(a) first map** against the term-functor transition
maps: for `V' ≤ V ≤ U`,
`X₁map h ≫ f_{V'} = f_V ≫ X₂map h`.  On underlying vectors this holds because
both sides send an invariant vector `z` to the constant function
`τ' ↦ (coeff-incl z)` of `Ind_{G⧸V'}(A^{V'})`: the left side first coerces `z`
through `A^V ↪ A^{V'}` and then takes constants, the right side first takes
constants (a function on `G⧸V`) and then precomposes with `G⧸V' ↠ G⧸V` and
postcomposes with the coefficient inclusion — a constant function is unchanged by
precomposition. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of SES (a) map f
theorem layerInfResSESaFApp_naturality {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX1Map A U h ≫ layerInfResSESaFApp A U V'
      = layerInfResSESaFApp A U V ≫ layerInfResSESaX2Map A U h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => Subtype.ext ?_
  funext τ
  induction τ using QuotientGroup.induction_on with
  | _ g => rfl

/-- **The SES-(a) first natural transformation** `layerInfResSESaX1 ⟶
layerInfResSESaX2` of layer functors, componentwise the `forget₂` of the finite
SES-(a) inclusion `invSESa.f` (`layerInfResSESaFApp`).  Naturality is
`layerInfResSESaFApp_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) natural transformation f
@[implicit_reducible]
noncomputable def layerInfResSESaF : layerInfResSESaX1 A U ⟶ layerInfResSESaX2 A U where
  app V := layerInfResSESaFApp A U V
  naturality {X Y} f := layerInfResSESaFApp_naturality A U
    (show (Y.obj.unop : Subgroup G) ≤ X.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)

@[simp]
theorem layerInfResSESaF_app (V : LayerInfResIndexCat U) :
    (layerInfResSESaF A U).app V = layerInfResSESaFApp A U V := rfl

/-- **The SES-(a) second natural transformation** `layerInfResSESaX2 ⟶
layerInfResSESaX3` of layer functors, componentwise the image factorisation epi
`Iᴴ ↠ B_V` (`layerInfResSESaX3Proj`, the `forget₂` of the finite SES-(a) map
`invSESa.g`).  Naturality is the characterising square `layerInfResSESaX3_fac`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) natural transformation g
@[implicit_reducible]
noncomputable def layerInfResSESaG : layerInfResSESaX2 A U ⟶ layerInfResSESaX3 A U where
  app V := layerInfResSESaX3Proj A U V
  naturality {X Y} f := (layerInfResSESaX3_fac A U
    (show (Y.obj.unop : Subgroup G) ≤ X.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)).symm

@[simp]
theorem layerInfResSESaG_app (V : LayerInfResIndexCat U) :
    (layerInfResSESaG A U).app V = layerInfResSESaX3Proj A U V := rfl

/-- **Componentwise zero-composite** `f_V ≫ g_V = 0` at each layer `V ≤ U`:
`forget₂` of the finite SES-(a) zero-composite `(invSESa ..).zero`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaFApp_comp_gApp_zero (V : LayerInfResIndexCat U) :
    layerInfResSESaFApp A U V ≫ layerInfResSESaX3Proj A U V = 0 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have key := congrArg
    (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).zero
  rw [Functor.map_comp, Functor.map_zero] at key
  exact key

/-- **The SES-(a) ShortComplex of layer functors**
`layerInfResSESaX1 → layerInfResSESaX2 → layerInfResSESaX3` over
`LayerInfResIndexCat U`, assembled from the two natural transformations
`layerInfResSESaF` and `layerInfResSESaG` with the componentwise zero-composite
`layerInfResSESaFApp_comp_gApp_zero`.  Analogous to `layerInfResDiagram`, but the
non-vanishing SES (a) `0 → Aᴴ → Iᴴ → B → 0` at module (`forget₂`) level. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the SES (a) layer ShortComplex
@[implicit_reducible]
noncomputable def layerInfResSESaDiagram :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (layerInfResSESaF A U) (layerInfResSESaG A U) (by
    refine NatTrans.ext (funext fun V => ?_)
    rw [NatTrans.comp_app, Limits.zero_app]
    exact layerInfResSESaFApp_comp_gApp_zero A U V)

/-- **Levelwise short-exactness of the SES-(a) layer ShortComplex.**
At each layer `V ≤ U`, evaluating `layerInfResSESaDiagram` at `V` gives the
`forget₂` (to `ModuleCat k`) of the finite SES (a)
`invSESa (Rep.quotientToInvariants A V) (U/V)`, which is short exact **unconditionally** (no
hypothesis on `A`) by `invSESa_shortExact`.  Exactness transports across the
forgetful functor via `repForget_exact`; `mono_f`/`epi_g` transport via
`Rep.mono_iff_injective` / `Rep.epi_iff_surjective`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — levelwise short-exactness of SES (a)
theorem layerInfResSESaDiagram_shortExact (V : LayerInfResIndexCat U) :
    ((layerInfResSESaDiagram A U).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U)
          (ModuleCat.{u} k)).obj V)).ShortExact := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have hSE := CFT.Foundations.invSESa_shortExact (Rep.quotientToInvariants A
      (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G))
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact repForget_exact hSE.exact
  · exact (ModuleCat.mono_iff_injective _).2
      ((Rep.mono_iff_injective _).1 hSE.mono_f)
  · exact layerInfResSESaX3Proj_epi A U V

/-! ## The SES-(b) middle term functor `X₂ = (A₁^V)^{U/V}` (invariants of the shifted term)

At each layer `V ∈ LayerInfResIndexCat U` the middle term of SES (b) is
`(invSESb (Rep.quotientToInvariants A V) (U/V)).X₂ = (shiftUpInvariantsShortComplex
(Rep.quotientToInvariants A V) (U/V)).X₃`
`= (Rep.quotientToInvariantsFunctor k (U/V)).obj (shiftUp (Rep.quotientToInvariants A V))`, the
`(U/V)`-invariants of the shifted module `A₁^V = shiftUp (Rep.quotientToInvariants A V) =
cokernel (shiftUpHom (Rep.quotientToInvariants A V))` (`CFT/Foundations/DimensionShift.lean`) —
underlying module `(A₁^V)^{U/V}`.

The transition map for `V' ≤ V` is the change-of-group map on the shifted
(`Ind`-cokernel) module `shiftUp (A^V) → shiftUp (A^{V'})` obtained by *descending*
the coinduced change-of-group map `layerInfResSESaX2Raw` along the two module-level
cokernel projections `Ind_{G⧸V}(A^V) ↠ A₁^V` / `Ind_{G⧸V'}(A^{V'}) ↠ A₁^{V'}` — the
constant-inclusion square `raw (const w) = const (incl w)`
(`layerInfResSESaX2Raw_shiftUpHom`) makes the descent well-defined — and then
restricting to the `(U/V)`-invariants term. -/

/-- The **module-level cokernel projection** `Ind_{G⧸V}(A^V) ↠ A₁^V`, i.e. the
underlying `k`-linear map of `cokernel.π (shiftUpHom (Rep.quotientToInvariants A V))` (which is
`shiftUp (Rep.quotientToInvariants A V)` by definition).  This is the surjection through which the
SES-(b) middle-term change-of-group map is descended. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def layerInfResShiftUpProj (V : Subgroup G) [V.Normal] :
    (ind (Rep.quotientToInvariants A V)).V →ₗ[k] (CFT.Foundations.shiftUp
        (Rep.quotientToInvariants A V)).V :=
  (Limits.cokernel.π (CFT.Foundations.shiftUpHom (Rep.quotientToInvariants A V))).hom.toLinearMap

omit [TopologicalSpace G] in
/-- The module-level cokernel projection is surjective (cokernel projection is an
epimorphism, transported across `Rep.epi_iff_surjective`). -/
-- blueprint.tex foundations:dim-shift
theorem layerInfResShiftUpProj_surjective (V : Subgroup G) [V.Normal] :
    Function.Surjective (layerInfResShiftUpProj A V) :=
  (Rep.epi_iff_surjective
    (Limits.cokernel.π (CFT.Foundations.shiftUpHom (Rep.quotientToInvariants A V)))).1 inferInstance

omit [TopologicalSpace G] in
/-- **Equivariance of the module-level cokernel projection** (`cokernel.π` is a
morphism of representations): `proj (Ind.ρ g x) = A₁.ρ g (proj x)`. -/
-- blueprint.tex foundations:dim-shift
theorem layerInfResShiftUpProj_comm (V : Subgroup G) [V.Normal] (g : G ⧸ V)
    (x : (ind (Rep.quotientToInvariants A V)).V) :
    layerInfResShiftUpProj A V ((ind (Rep.quotientToInvariants A V)).ρ g x)
      = (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V)).ρ g
          (layerInfResShiftUpProj A V x) :=
  Rep.hom_comm_apply (Limits.cokernel.π (CFT.Foundations.shiftUpHom
      (Rep.quotientToInvariants A V))) g x

omit [TopologicalSpace G] in
/-- **Kernel of the cokernel projection = range of the constant inclusion**
(`ker proj_V = range (shiftUpHom (Rep.quotientToInvariants A V))`), from exactness of the defining
shift-up short complex `0 → A^V → Ind(A^V) → A₁^V → 0`
(`shiftUpShortComplex_shortExact`), transported to modules across the exact
`forget₂`. -/
-- blueprint.tex foundations:dim-shift
theorem layerInfResShiftUpProj_ker (V : Subgroup G) [V.Normal] :
    LinearMap.ker (layerInfResShiftUpProj A V)
      = LinearMap.range (CFT.Foundations.shiftUpHom
          (Rep.quotientToInvariants A V)).hom.toLinearMap := by
  have hSE := CFT.Foundations.shiftUpShortComplex_shortExact (Rep.quotientToInvariants A V)
  have h := (repForget_exact hSE.exact).moduleCat_range_eq_ker
  rw [ShortComplex.map_f, ShortComplex.map_g] at h
  simp only [Rep.forget₂_moduleCat_map, ModuleCat.hom_ofHom] at h
  exact h.symm

omit [TopologicalSpace G] in
/-- **The constant-inclusion square** relating the coinduced change-of-group map to
the two constant inclusions: `raw (shiftUpHom_V w) = shiftUpHom_{V'} (incl w)`,
where `incl` is the coefficient inclusion `A^V ↪ A^{V'}`.  This is exactly what
makes the shifted (cokernel) descent well-defined, since it carries
`ker proj_V = range shiftUpHom_V` into `ker proj_{V'} = range shiftUpHom_{V'}`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Raw_shiftUpHom {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (w : (Rep.quotientToInvariants A V).V) :
    layerInfResSESaX2Raw A h ((CFT.Foundations.shiftUpHom
        (Rep.quotientToInvariants A V)).hom.toLinearMap w)
      = (CFT.Foundations.shiftUpHom (Rep.quotientToInvariants A V')).hom.toLinearMap
          (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) w) := by
  funext τ
  simp only [layerInfResSESaX2Raw_apply]
  rfl

omit [TopologicalSpace G] in
/-- **The descent (kernel-inclusion) condition** for the shifted change-of-group
map: for `V' ≤ V`, the coinduced change-of-group map `layerInfResSESaX2Raw`
followed by `proj_{V'}` kills `ker proj_V`.  Equivalently `raw` carries
`range shiftUpHom_V = ker proj_V` into `range shiftUpHom_{V'} = ker proj_{V'}`,
which is the constant-inclusion square `layerInfResSESaX2Raw_shiftUpHom`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftUpProj_ker_le {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    LinearMap.ker (layerInfResShiftUpProj A V) ≤
      LinearMap.ker ((layerInfResShiftUpProj A V').comp (layerInfResSESaX2Raw A h)) := by
  rw [layerInfResShiftUpProj_ker]
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, layerInfResSESaX2Raw_shiftUpHom]
  have : (CFT.Foundations.shiftUpHom (Rep.quotientToInvariants A V')).hom.toLinearMap
        (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) w)
      ∈ LinearMap.ker (layerInfResShiftUpProj A V') := by
    rw [layerInfResShiftUpProj_ker]; exact ⟨_, rfl⟩
  exact this

omit [TopologicalSpace G] in
/-- **Identity law of the raw coinduced change-of-group map** at module level:
for `V' = V` it is the identity. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Raw_refl (V : Subgroup G) [V.Normal] :
    layerInfResSESaX2Raw A (le_refl V) = LinearMap.id := by
  apply LinearMap.ext; intro x; funext τ
  induction τ using QuotientGroup.induction_on with
  | _ g => simp only [layerInfResSESaX2Raw_apply, LinearMap.id_coe, id_eq]; rfl

omit [TopologicalSpace G] in
/-- **Composition law of the raw coinduced change-of-group map** at module level
(transitivity for `W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Raw_comp {W V' V : Subgroup G} [V.Normal] [V'.Normal] [W.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    (layerInfResSESaX2Raw A h₂).comp (layerInfResSESaX2Raw A h₁)
      = layerInfResSESaX2Raw A (h₂.trans h₁) := by
  apply LinearMap.ext; intro x; funext τ
  induction τ using QuotientGroup.induction_on with
  | _ g => simp only [LinearMap.comp_apply, layerInfResSESaX2Raw_apply]; rfl

/-- **The raw (full, non-invariants) shifted change-of-group map**
`A₁^V → A₁^{V'}` for `V' ≤ V`: the descent of `raw ≫ proj_{V'}` along the
surjection `proj_V`, i.e. the unique map with `rawFull ∘ proj_V = proj_{V'} ∘ raw`
(`layerInfResSESbX2RawFull_fac`), well-defined by `layerInfResShiftUpProj_ker_le`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def layerInfResSESbX2RawFull {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V)).V →ₗ[k]
      (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V')).V :=
  (LinearMap.ker (layerInfResShiftUpProj A V)).liftQ
      ((layerInfResShiftUpProj A V').comp (layerInfResSESaX2Raw A h))
      (layerInfResShiftUpProj_ker_le A h) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective (layerInfResShiftUpProj A V)
      (layerInfResShiftUpProj_surjective A V)).symm.toLinearMap

omit [TopologicalSpace G] in
/-- **Characterising square of the shifted change-of-group map**:
`rawFull (proj_V x) = proj_{V'} (raw x)`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2RawFull_fac {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (x : (ind (Rep.quotientToInvariants A V)).V) :
    layerInfResSESbX2RawFull A h (layerInfResShiftUpProj A V x)
      = layerInfResShiftUpProj A V' (layerInfResSESaX2Raw A h x) := by
  change (LinearMap.ker (layerInfResShiftUpProj A V)).liftQ
      ((layerInfResShiftUpProj A V').comp (layerInfResSESaX2Raw A h))
      (layerInfResShiftUpProj_ker_le A h)
      ((LinearMap.quotKerEquivOfSurjective (layerInfResShiftUpProj A V)
        (layerInfResShiftUpProj_surjective A V)).symm (layerInfResShiftUpProj A V x)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

omit [TopologicalSpace G] in
/-- Identity law of the shifted change-of-group map (`V' = V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2RawFull_refl (V : Subgroup G) [V.Normal] :
    layerInfResSESbX2RawFull A (le_refl V) = LinearMap.id := by
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := layerInfResShiftUpProj_surjective A V y
  rw [layerInfResSESbX2RawFull_fac, layerInfResSESaX2Raw_refl]
  simp

omit [TopologicalSpace G] in
/-- Composition law of the shifted change-of-group map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2RawFull_comp {W V' V : Subgroup G} [V.Normal] [V'.Normal]
    [W.Normal] (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    (layerInfResSESbX2RawFull A h₂).comp (layerInfResSESbX2RawFull A h₁)
      = layerInfResSESbX2RawFull A (h₂.trans h₁) := by
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := layerInfResShiftUpProj_surjective A V y
  rw [LinearMap.comp_apply, layerInfResSESbX2RawFull_fac,
    layerInfResSESbX2RawFull_fac, layerInfResSESbX2RawFull_fac]
  congr 1
  rw [← LinearMap.comp_apply, layerInfResSESaX2Raw_comp]

/-- **General intertwining of the raw coinduced change-of-group map along the
layer-group tower**: for `u' ∈ U/V'`, `raw (Ind_V.ρ (rangeMap u') x) =
Ind_{V'}.ρ u' (raw x)`.  Content: equivariance of the coefficient inclusion
`A^V ↪ A^{V'}` (`layerInfResCoeffIncl`) along the tower map `layerInfResRangeMap`.
Unlike `layerInfResSESaX2Raw_maps_invariants` this needs no invariance hypothesis;
it is the input for pushing invariance through the cokernel descent. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — raw change-of-group intertwines along the tower
theorem layerInfResSESaX2Raw_intertwine {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (u' : layerImgQuot U V') (x : (ind (Rep.quotientToInvariants A V)).V) :
    layerInfResSESaX2Raw A h
        ((ind (Rep.quotientToInvariants A V)).ρ
          ((layerImgQuot U V).subtype (layerInfResRangeMap U h u')) x)
      = (ind (Rep.quotientToInvariants A V')).ρ ((layerImgQuot U V').subtype u')
          (layerInfResSESaX2Raw A h x) := by
  funext τ
  simp only [ind_ρ_apply, layerInfResSESaX2Raw_apply]
  have hcomm := Rep.hom_comm_apply (layerInfResCoeffIncl A U h) u'
    (x (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)
      (((layerImgQuot U V').subtype u')⁻¹ * τ)))
  simp only [Rep.res_obj_ρ, MonoidHom.comp_apply, layerInfResCoeffIncl,
    Rep.hom_ofHom] at hcomm
  refine Eq.trans ?_ hcomm
  have harg : QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)
        (((layerImgQuot U V').subtype u')⁻¹ * τ)
      = ((layerImgQuot U V).subtype (layerInfResRangeMap U h u'))⁻¹ *
          QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) τ := by
    rw [map_mul, map_inv,
      show ((layerImgQuot U V).subtype (layerInfResRangeMap U h u') : G ⧸ V)
          = QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)
              ((layerImgQuot U V').subtype u') from layerInfResRangeMap_coe U h u']
  rw [← harg]
  rfl

/-- **The raw shifted change-of-group map preserves the invariants term**: for
`V' ≤ V ≤ U`, `rawFull` carries `(A₁^V)^{U/V}` into `(A₁^{V'})^{U/V'}`.  Proof:
any invariant `y = proj_V x`; `rawFull y = proj_{V'} (raw x)`; pushing the
`(U/V')`-action through `proj_{V'}` and intertwining `raw` along the tower reduces
to `proj_V (Ind_V.ρ (rangeMap u') x) = proj_V x` (invariance of `y`), whence the
difference lands in `ker proj_V`, so `raw` sends it into `ker proj_{V'}`
(`layerInfResShiftUpProj_ker_le`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted change-of-group preserves invariants
theorem layerInfResSESbX2RawFull_maps_invariants {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (_hVU : V ≤ (U : Subgroup G)) :
    ∀ y ∈ Representation.invariants
        ((CFT.Foundations.shiftUp (Rep.quotientToInvariants A V)).ρ.comp
            (layerImgQuot U V).subtype),
      layerInfResSESbX2RawFull A h y ∈
        Representation.invariants
          ((CFT.Foundations.shiftUp (Rep.quotientToInvariants A V')).ρ.comp
              (layerImgQuot U V').subtype) := by
  intro y hy
  obtain ⟨x, rfl⟩ := layerInfResShiftUpProj_surjective A V y
  rw [Representation.mem_invariants]
  intro u'
  rw [layerInfResSESbX2RawFull_fac]
  change (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V')).ρ
      ((layerImgQuot U V').subtype u')
      (layerInfResShiftUpProj A V' (layerInfResSESaX2Raw A h x)) = _
  rw [← layerInfResShiftUpProj_comm, ← layerInfResSESaX2Raw_intertwine A U h u' x]
  -- Goal: proj_{V'} (raw (Ind_V.ρ (rangeMap u') x)) = proj_{V'} (raw x).
  have hpv : layerInfResShiftUpProj A V ((ind (Rep.quotientToInvariants A V)).ρ
        ((layerImgQuot U V).subtype (layerInfResRangeMap U h u')) x)
      = layerInfResShiftUpProj A V x := by
    rw [layerInfResShiftUpProj_comm]
    exact hy (layerInfResRangeMap U h u')
  have hker : (ind (Rep.quotientToInvariants A V)).ρ
        ((layerImgQuot U V).subtype (layerInfResRangeMap U h u')) x - x
      ∈ LinearMap.ker (layerInfResShiftUpProj A V) := by
    rw [LinearMap.mem_ker, map_sub, hpv, sub_self]
  have hk := layerInfResShiftUpProj_ker_le A h hker
  rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub] at hk
  exact sub_eq_zero.mp hk

/-- **Intertwining of the shifted change-of-group map along the layer-group
tower**: for `u' ∈ U/V'`, `rawFull (shiftUp_V.ρ (rangeMap u') x) =
shiftUp_{V'}.ρ u' (rawFull x)`.  This is the descent (through the cokernel
projections `proj_V` / `proj_{V'}`) of the coinduced intertwining
`layerInfResSESaX2Raw_intertwine`, via the characterising square
`layerInfResSESbX2RawFull_fac` and the projection equivariance
`layerInfResShiftUpProj_comm`.  It is the equivariance content of the shifted
coefficient morphism `layerInfResSESbShiftCoeffIncl` (the SES-(b) middle-term
coefficient map `φ₃` for change of group along the tower). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted change-of-group intertwines along the
-- tower
theorem layerInfResSESbX2RawFull_intertwine {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (u' : layerImgQuot U V')
    (x : (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V)).V) :
    layerInfResSESbX2RawFull A h
        ((CFT.Foundations.shiftUp (Rep.quotientToInvariants A V)).ρ
          ((layerImgQuot U V).subtype (layerInfResRangeMap U h u')) x)
      = (CFT.Foundations.shiftUp (Rep.quotientToInvariants A V')).ρ ((layerImgQuot U V').subtype u')
          (layerInfResSESbX2RawFull A h x) := by
  obtain ⟨p, rfl⟩ := layerInfResShiftUpProj_surjective A V x
  rw [← layerInfResShiftUpProj_comm, layerInfResSESbX2RawFull_fac,
    layerInfResSESaX2Raw_intertwine A U h, layerInfResShiftUpProj_comm,
    layerInfResSESbX2RawFull_fac]

/-- **The shifted coefficient morphism `φ₃`** `A₁^V ⟶ A₁^{V'}` for `V' ≤ V`,
equivariant for the layer-group tower map `layerInfResRangeMap U h` (`U/V' →*
U/V`): the raw shifted change-of-group map `layerInfResSESbX2RawFull` as a
morphism of the `U/V'`-restricted shifted modules, its equivariance the
intertwining `layerInfResSESbX2RawFull_intertwine`.  This is the degree-`0`
shifted-term coefficient map used in the change-of-group morphism of the
invariants dimension-shift defining SES (feeding `map_comm_δ`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shifted coefficient morphism φ₃
@[implicit_reducible]
noncomputable def layerInfResSESbShiftCoeffIncl {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    Rep.res (layerInfResRangeMap U h)
        (Rep.res (layerImgQuot U V).subtype
          (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A V)).X₃) ⟶
      Rep.res (layerImgQuot U V').subtype
        (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A V')).X₃ :=
  Rep.ofHom ⟨layerInfResSESbX2RawFull A h, fun g => by
    ext x
    exact layerInfResSESbX2RawFull_intertwine A U h g x⟩

/-- The **object value** of the SES-(b) middle-term functor at a layer `V ≤ U`:
the underlying `ModuleCat k` of `(invSESb (Rep.quotientToInvariants A V) (U/V)).X₂ =
(shiftUpInvariantsShortComplex (Rep.quotientToInvariants A V) (U/V)).X₃`, i.e. the
`(U/V)`-invariants `(A₁^V)^{U/V}` of the shifted module. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) middle term (A₁^V)^{U/V}
@[implicit_reducible]
noncomputable def layerInfResSESbX2Obj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  ModuleCat.of k
    (Representation.invariants
      ((CFT.Foundations.shiftUp (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))).ρ.comp
        (layerImgQuot U (V.obj.unop : Subgroup G)).subtype))

/-- The SES-(b) middle-term object value is definitionally the `forget₂` of the
finite SES-(b) middle term `(invSESb (Rep.quotientToInvariants A V) (U/V)).X₂ =
(shiftUpInvariantsShortComplex (Rep.quotientToInvariants A V) (U/V)).X₃`, i.e. the underlying
module of the `(U/V)`-invariants of the shifted term. -/
theorem layerInfResSESbX2Obj_eq (V : LayerInfResIndexCat U) :
    layerInfResSESbX2Obj A U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        haveI : (U : Subgroup G).Normal := U.isNormal'
        (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
            layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
          (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₂ :=
  rfl

/-- **The transition map of the SES-(b) middle-term functor**
`(A₁^V)^{U/V} ⟶ (A₁^{V'})^{U/V'}` for `V' ≤ V ≤ U`: the shifted change-of-group
map `layerInfResSESbX2RawFull` restricted to the invariants terms (invariance
witnessed by `layerInfResSESbX2RawFull_maps_invariants`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) middle term transition map
@[implicit_reducible]
noncomputable def layerInfResSESbX2Map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESbX2Obj A U V ⟶ layerInfResSESbX2Obj A U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  ModuleCat.ofHom
    ((layerInfResSESbX2RawFull A h).restrict
      (layerInfResSESbX2RawFull_maps_invariants A U h V.property))

/-- Identity law for the SES-(b) middle-term transition map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2Map_refl {V : LayerInfResIndexCat U} :
    layerInfResSESbX2Map A U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => Subtype.ext ?_
  simp only [layerInfResSESbX2Map, ModuleCat.hom_id,
    LinearMap.id_coe, id_eq, layerInfResSESbX2RawFull_refl]
  rfl

/-- Composition law for the SES-(b) middle-term transition map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2Map_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESbX2Map A U h₁ ≫ layerInfResSESbX2Map A U h₂
      = layerInfResSESbX2Map A U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => Subtype.ext ?_
  simp only [layerInfResSESbX2Map]
  exact LinearMap.congr_fun (layerInfResSESbX2RawFull_comp A h₁ h₂) _

/-- The **SES-(b) middle-term functor** `V ↦ (A₁^V)^{U/V}` of the finite-layer
abstract inflation–restriction diagram, with the invariants-restricted shifted
change-of-group maps as transition maps.  This is the genuinely functorial
dimension-shift middle term (analogue of `layerInfResSESaX2` for SES (a)). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) middle term functor
@[implicit_reducible]
noncomputable def layerInfResSESbX2 : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESbX2Obj A U V
  map {P Q} f := layerInfResSESbX2Map A U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESbX2Map_refl A U
  map_comp _ _ := (layerInfResSESbX2Map_comp A U _ _).symm

@[simp]
theorem layerInfResSESbX2_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESbX2 A U).obj V = layerInfResSESbX2Obj A U V :=
  rfl

/-! ## SES (b) right term functor `X₃ = H¹(U/V, A^V)` over `LayerInfResIndexCat U`

The right term of SES (b) at each layer `V ∈ LayerInfResIndexCat U` is
`(invSESb (Rep.quotientToInvariants A V) (U/V)).X₃ = Rep.of (conjQuotientRepresentation
(Rep.quotientToInvariants A V) (U/V) 1)`, the `(G/V)⧸(U/V)`-conjugation representation on
`H¹(U/V, A^V)` (`CFT.Foundations.conjQuotientRepresentation`).  Its underlying
`ModuleCat k` is `H¹(U/V, A^V) = groupCohomology (Rep.res (U/V).subtype
(Rep.quotientToInvariants A V)) 1`.

This is the *same* conjugation representation carried by the invariants right
term functor `layerInfResRight` of `ContinuousInfResDiagram.lean`, but here we
take the **bare underlying module** (not its `(G/V)⧸(U/V)`-invariants).  The
transition maps are therefore the abstract layer inflation `layerInfResRawInfl A
U h 1` itself — the raw `groupCohomology.map` on `H¹` — *without* the final
restriction-to-invariants step of `layerInfResRightMap`.  We reuse
`layerInfResRawInfl` and its identity/composition laws
(`layerInfResRawInfl_refl` / `layerInfResRawInfl_comp`) directly.  The domain and
codomain of `layerInfResRawInfl A U h 1` are definitionally the `forget₂`
underlying modules of the corresponding `invSESb` `X₃` terms, so no bridging
isomorphism is needed. -/

/-- The **object value** of the SES-(b) right-term functor at a layer `V ≤ U`:
the underlying `ModuleCat k` of the right term
`(invSESb (Rep.quotientToInvariants A V) (U/V)).X₃ = Rep.of (conjQuotientRepresentation
(Rep.quotientToInvariants A V) (U/V) 1)`, i.e. `H¹(U/V, A^V)`.  Taken literally as `forget₂` of
the SES-(b) `X₃` term of `CFT.Foundations.invSESb`, so it is *definitionally* the
underlying module of the conjugation representation on `H¹(U/V, A^V)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) right term H¹(U/V, A^V)
@[implicit_reducible]
noncomputable def layerInfResSESbX3Obj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
    (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).X₃

/-- Faithfulness of the SES-(b) right-term object value: it is `forget₂` of the
underlying module of `Rep.of (conjQuotientRepresentation (Rep.quotientToInvariants A V) (U/V) 1)`,
namely the `(G/V)⧸(U/V)`-conjugation representation on `H¹(U/V, A^V)`.  This holds
by `rfl` because `(invSESb ..).X₃` is *defined* as that `Rep.of`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX3Obj_def (V : LayerInfResIndexCat U) :
    layerInfResSESbX3Obj A U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
            layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).obj
          (Rep.of (CFT.Foundations.conjQuotientRepresentation
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) 1)) :=
  rfl

/-- **The transition map of the SES-(b) right-term functor**
`H¹(U/V, A^V) ⟶ H¹(U/V', A^{V'})` for `V' ≤ V ≤ U` (all open normal): the
abstract layer inflation `layerInfResRawInfl A U h 1` on `H¹`, taken on the bare
underlying module (the same raw inflation whose invariants-restriction is
`layerInfResRightMap`; here the restriction-to-invariants step is dropped).  The
domain/codomain match `layerInfResSESbX3Obj` definitionally. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) right term transition map
@[implicit_reducible]
noncomputable def layerInfResSESbX3Map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESbX3Obj A U V ⟶ layerInfResSESbX3Obj A U V' :=
  layerInfResRawInfl A U h 1

/-- Identity law for the SES-(b) right-term transition map (reuses
`layerInfResRawInfl_refl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX3Map_refl {V : LayerInfResIndexCat U} :
    layerInfResSESbX3Map A U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ :=
  layerInfResRawInfl_refl A U 1

/-- Composition law for the SES-(b) right-term transition map (transitivity for
`W ≤ V' ≤ V`; reuses `layerInfResRawInfl_comp`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX3Map_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESbX3Map A U h₁ ≫ layerInfResSESbX3Map A U h₂
      = layerInfResSESbX3Map A U (h₂.trans h₁) :=
  layerInfResRawInfl_comp A U h₁ h₂ 1

/-- The **SES-(b) right-term functor** `V ↦ H¹(U/V, A^V)` of the finite-layer
abstract inflation–restriction diagram, with the (bare-module) abstract layer
inflations as transition maps.  Its object value is `layerInfResSESbX3Obj` (the
underlying module of `(invSESb (Rep.quotientToInvariants A V) (U/V)).X₃`); its transition maps
are `layerInfResSESbX3Map`, with functoriality laws `layerInfResSESbX3Map_refl` /
`layerInfResSESbX3Map_comp`.  This mirrors `layerInfResRight` (the invariants
right term) at the module level, dropping the restriction-to-invariants step. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) right term functor
@[implicit_reducible]
noncomputable def layerInfResSESbX3 : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESbX3Obj A U V
  map {P Q} f := layerInfResSESbX3Map A U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESbX3Map_refl A U
  map_comp _ _ := (layerInfResSESbX3Map_comp A U _ _).symm

@[simp]
theorem layerInfResSESbX3_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESbX3 A U).obj V = layerInfResSESbX3Obj A U V :=
  rfl

/-! ## Assembly: the SES-(b) natural transformations and the ShortComplex of functors

With the three SES-(b) term functors in hand — `X₁ = layerInfResSESaX3` (the
SES-(a) image term `B_V`, REUSED, not redefined), `X₂ = layerInfResSESbX2`
(`(A₁^V)^{U/V}`) and `X₃ = layerInfResSESbX3` (`H¹(U/V, A^V)`) — we assemble the
two SES-(b) maps `f : X₁ → X₂` (the image inclusion `B_V ↪ (A₁^V)^{U/V}`) and
`g : X₂ → X₃` (the connecting map `invConnecting`) into natural transformations
of layer functors, then package them into a
`ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat k)`.  Evaluated at each layer
`V` the resulting short complex is `forget₂` of the finite SES (b)
`invSESb (Rep.quotientToInvariants A V) (U/V)`, hence short exact **unconditionally** (no
hypothesis on `A`) by `invSESb_shortExact` transported across `repForget_exact`. -/

/-- **Component of the SES-(b) first natural transformation** `X₁ ⟶ X₂` at a
layer `V ≤ U`: the underlying-module map of the finite SES-(b) inclusion
`(invSESb (Rep.quotientToInvariants A V) (U/V)).f = image.ι (shiftUpInvariantsShortComplex
(Rep.quotientToInvariants A V) (U/V)).g : B_V → (A₁^V)^{U/V}` (the image inclusion), i.e.
`forget₂` of `invSESb.f`.  Its domain `layerInfResSESaX3Obj` is the underlying
module of `(invSESb ..).X₁ = invSESaB` (reused SES-(a) image term) and its
codomain `layerInfResSESbX2Obj` is the underlying module of `(invSESb ..).X₂ =
(A₁^V)^{U/V}`, both by definitional unfolding. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) map f componentwise (B_V ↪ A₁ᴴ)
@[implicit_reducible]
noncomputable def layerInfResSESbFApp (V : LayerInfResIndexCat U) :
    layerInfResSESaX3Obj A U V ⟶ layerInfResSESbX2Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).f

/-- **Component of the SES-(b) second natural transformation** `X₂ ⟶ X₃` at a
layer `V ≤ U`: the underlying-module map of the finite SES-(b) connecting map
`(invSESb (Rep.quotientToInvariants A V) (U/V)).g = invConnecting (Rep.quotientToInvariants A V)
(U/V)`, i.e.
`forget₂` of `invSESb.g`.  Its domain `layerInfResSESbX2Obj` is the underlying
module of `(invSESb ..).X₂ = (A₁^V)^{U/V}` and its codomain `layerInfResSESbX3Obj`
is the underlying module of `(invSESb ..).X₃ = H¹(U/V, A^V)`, both by definitional
unfolding. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) map g componentwise (invConnecting)
@[implicit_reducible]
noncomputable def layerInfResSESbGApp (V : LayerInfResIndexCat U) :
    layerInfResSESbX2Obj A U V ⟶ layerInfResSESbX3Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).g

/-- **The invariants-level cokernel projection `gShift`** `Iᴴ ↠ (A₁^V)^{U/V}` at a
layer `V ≤ U`: `forget₂` of the invariants dimension-shift middle map
`(shiftUpInvariantsShortComplex (Rep.quotientToInvariants A V) (U/V)).g` (the `(U/V)`-invariants of
the cokernel projection `Ind(A^V) ↠ A₁^V`).  It factors the SES-(a) image
factorisation and the SES-(b) inclusion: `proj_V ≫ f_b(V) = gShift V`
(`layerInfResSESaX3Proj_comp_SESbFApp`), and its underlying map is the
invariants-restriction of `layerInfResShiftUpProj`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — invariants cokernel projection Iᴴ ↠ A₁ᴴ
@[implicit_reducible]
noncomputable def layerInfResSESbGShift (V : LayerInfResIndexCat U) :
    layerInfResSESaX2Obj A U V ⟶ layerInfResSESbX2Obj A U V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.shiftUpInvariantsShortComplex
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).g

/-- **`proj_V ≫ f_b(V) = gShift V`**: the SES-(a) image factorisation
`Iᴴ ↠ B_V` (`layerInfResSESaX3Proj`, `forget₂` of `factorThruImage g`) followed by
the SES-(b) image inclusion `B_V ↪ (A₁^V)^{U/V}` (`layerInfResSESbFApp`, `forget₂`
of `image.ι g`) is the invariants cokernel projection `gShift V`
(`forget₂` of `g`), because `factorThruImage g ≫ image.ι g = g` (`image.fac`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — image factorisation ∘ inclusion = g
theorem layerInfResSESaX3Proj_comp_SESbFApp (V : LayerInfResIndexCat U) :
    layerInfResSESaX3Proj A U V ≫ layerInfResSESbFApp A U V
      = layerInfResSESbGShift A U V := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have hkey :
      (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).g
        ≫ (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).f
        = (CFT.Foundations.shiftUpInvariantsShortComplex
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).g :=
    CategoryTheory.Limits.image.fac _
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _ hkey)

/-- **Underlying map of `gShift`**: the invariants cokernel projection is the
invariants-restriction of the module cokernel projection `layerInfResShiftUpProj`
(both are `forget₂` of the cokernel projection `Ind(A^V) ↠ A₁^V`), so on an
invariant vector `y` it is `layerInfResShiftUpProj A V y.1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbGShift_apply (V : LayerInfResIndexCat U)
    (y : layerInfResSESaX2Obj A U V) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (((layerInfResSESbGShift A U V).hom y).1 : (CFT.Foundations.shiftUp
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))).V)
      = layerInfResShiftUpProj A (V.obj.unop : Subgroup G) y.1 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  rfl

/-- Underlying-vector form of the SES-(a) middle-term transition map: it is the
invariants-restriction of the coinduced change-of-group map
`layerInfResSESaX2Raw`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX2Map_apply {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (y : layerInfResSESaX2Obj A U V) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    ((layerInfResSESaX2Map A U h).hom y).1
      = layerInfResSESaX2Raw A h y.1 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  rfl

/-- Underlying-vector form of the SES-(b) middle-term transition map: it is the
invariants-restriction of the shifted change-of-group map
`layerInfResSESbX2RawFull`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2Map_apply {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (z : layerInfResSESbX2Obj A U V) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    ((layerInfResSESbX2Map A U h).hom z).1
      = layerInfResSESbX2RawFull A h z.1 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  rfl

/-- **`gShift` naturality against the change-of-group tower** (the module-level
commuting square feeding the SES-(b) `f`-naturality).  For `V' ≤ V ≤ U`,
`X₂ᵃmap h ≫ gShift V' = gShift V ≫ X₂ᵇmap h`, where `X₂ᵃmap = layerInfResSESaX2Map`
(coinduced change of group on `Iᴴ`, the restriction of `layerInfResSESaX2Raw`),
`X₂ᵇmap = layerInfResSESbX2Map` (shifted change of group, the restriction of
`layerInfResSESbX2RawFull`) and `gShift` is the invariants cokernel projection
`layerInfResShiftUpProj`.  On an invariant vector this is exactly the descent
square `layerInfResSESbX2RawFull_fac`: `rawFull (proj_V x) = proj_{V'} (raw x)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — gShift commutes with change of group
theorem layerInfResSESbGShift_naturality {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX2Map A U h ≫ layerInfResSESbGShift A U V'
      = layerInfResSESbGShift A U V ≫ layerInfResSESbX2Map A U h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => Subtype.ext ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, layerInfResSESbGShift_apply,
    layerInfResSESaX2Map_apply, layerInfResSESbX2Map_apply,
    layerInfResSESbX2RawFull_fac]

/-- **Naturality of the SES-(b) first map** against the term-functor transition
maps: for `V' ≤ V ≤ U`,
`X₁map h ≫ f_{V'} = f_V ≫ X₂map h`, where `X₁map = layerInfResSESaX3Map`
(the reused SES-(a) `B_V` transition) and `X₂map = layerInfResSESbX2Map` (the
shifted change-of-group map).  Since the image factorisation `proj_V` is epi, it
suffices to precompose with `proj_V`; then `layerInfResSESaX3_fac` turns the
`B_V`-transition into the coinduced `X₂ᵃ`-transition and
`layerInfResSESaX3Proj_comp_SESbFApp` collapses both `proj ≫ f_b` composites to
the invariants cokernel projections `gShift`, reducing the square to
`layerInfResSESbGShift_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of SES (b) map f
theorem layerInfResSESbFApp_naturality {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX3Map A U h ≫ layerInfResSESbFApp A U V'
      = layerInfResSESbFApp A U V ≫ layerInfResSESbX2Map A U h := by
  rw [← cancel_epi (layerInfResSESaX3Proj A U V), ← Category.assoc,
    layerInfResSESaX3_fac, Category.assoc, layerInfResSESaX3Proj_comp_SESbFApp,
    ← Category.assoc, layerInfResSESaX3Proj_comp_SESbFApp]
  exact layerInfResSESbGShift_naturality A U h

/-- The underlying `k`-linear map of the invariants connecting map
`CFT.Foundations.invConnecting B H` is the composite `resH0NatIso⁻¹ ≫ δ` it is built from: the
API lemma through which consumers read `invConnecting` (its equivariance field is a `Prop`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — underlying map of the invariants δ
theorem invConnecting_forget₂_map {Q : Type u} [Group Q] (B : Rep k Q) (H : Subgroup Q)
    [H.Normal] :
    (forget₂ (Rep k (Q ⧸ H)) (ModuleCat k)).map (CFT.Foundations.invConnecting B H)
      = (CFT.Foundations.resH0NatIso H).inv.app (CFT.Foundations.shiftUpShortComplex B).X₃
        ≫ groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_res_shortExact B H) 0 1 rfl :=
  rfl

/-- **`layerInfResSESbGApp` as `M ≫ δ⁰`.**  At each layer `V ≤ U` the SES-(b)
connecting component is `forget₂ (invConnecting (Rep.quotientToInvariants A V) (U/V))`, whose
underlying `k`-linear map is the composite of the identification
`(A₁^V)^{U/V} ≅ H⁰(U/V, A₁^V)` (`resH0NatIso`, inverse) with the degree-`0`→`1`
long-exact-sequence connecting map `δ⁰` of the `(U/V)`-restricted defining SES
`0 → A^V → Ind(A^V) → A₁^V → 0`.  This is the layer instantiation of the
definitional unfolding used in `invConnectingNaturality` (`hcA`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbGApp_eq (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    layerInfResSESbGApp A U V
      = (CFT.Foundations.resH0NatIso (layerImgQuot U (V.obj.unop : Subgroup G))).inv.app
            (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A
                (V.obj.unop : Subgroup G))).X₃
        ≫ groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_res_shortExact
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))) 0 1 rfl := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  simp only [layerInfResSESbGApp, CFT.Foundations.invSESb]
  exact invConnecting_forget₂_map _ _

-- Mathlib states `map_H0Iso_hom_f` on `(shortComplexH0 B).f`, whose source `(shortComplexH0 B).X₁`
-- is `↧B.ρ.invariants` only after unfolding `groupCohomology.shortComplexH0` (Mathlib declares the
-- lemma under the same flag); the `cancel_mono` rewrite needs that unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- Degree-`0` functoriality read through `H0Iso⁻¹`: a map `g` of invariants compatible with a
coefficient morphism `φ` along the invariants inclusions satisfies
`g ≫ (H0Iso C).inv = (H0Iso B).inv ≫ map f φ 0`. The inverse form of Mathlib's
`groupCohomology.map_H0Iso_hom_f`. -/
theorem H0Iso_inv_comp_map {H K : Type u} [Group H] [Group K] {B : Rep k K} {C : Rep k H}
    (f : H →* K) (φ : Rep.res f B ⟶ C)
    (g : ModuleCat.of k B.ρ.invariants ⟶ ModuleCat.of k C.ρ.invariants)
    (hg : g ≫ (groupCohomology.shortComplexH0 C).f
      = (groupCohomology.shortComplexH0 B).f ≫ φ.toModuleCatHom) :
    g ≫ (groupCohomology.H0Iso C).inv
      = (groupCohomology.H0Iso B).inv ≫ groupCohomology.map f φ 0 := by
  rw [← cancel_mono (groupCohomology.H0Iso C).hom,
    ← cancel_mono (groupCohomology.shortComplexH0 C).f]
  simp only [Category.assoc, groupCohomology.map_H0Iso_hom_f, Iso.inv_hom_id_assoc]
  exact hg

-- `map_H0Iso_hom_f` (the degree-0 functoriality bridge) is declared under
-- `backward.isDefEq.respectTransparency false`; match it so `simp` can fire it.
set_option backward.isDefEq.respectTransparency false in
/-- **The H⁰-level change-of-group square** feeding the connecting-map naturality.
For `V' ≤ V ≤ U`, the shifted change-of-group map `layerInfResSESbX2Map` on
`(A₁^V)^{U/V}` composed with the identification `(A₁^{V'})^{U/V'} ≅
H⁰(U/V', A₁^{V'})` (`resH0NatIso` inverse at `V'`) equals the identification at
`V` followed by the degree-`0` change-of-group map
`groupCohomology.map (layerInfResRangeMap U h) (layerInfResSESbShiftCoeffIncl A U h) 0`.
This identifies the invariants-level change of group with the degree-`0`
cohomology change of group under the `H⁰(H,-) ≅ (-)ᴴ` bridge, via
`groupCohomology.map_H0Iso_hom_f`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — H⁰-level change-of-group square
theorem layerInfResSESbGApp_naturality_H0 {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    layerInfResSESbX2Map A U h
        ≫ (CFT.Foundations.resH0NatIso (layerImgQuot U (V'.obj.unop : Subgroup G))).inv.app
            (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A
                (V'.obj.unop : Subgroup G))).X₃
      = (CFT.Foundations.resH0NatIso (layerImgQuot U (V.obj.unop : Subgroup G))).inv.app
            (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A
                (V.obj.unop : Subgroup G))).X₃
        ≫ groupCohomology.map (layerInfResRangeMap U h)
            (layerInfResSESbShiftCoeffIncl A U h) 0 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `resH0NatIso`'s components are `H0Iso (Rep.res H.subtype X)`; the square is the degree-`0`
  -- functoriality `H0Iso_inv_comp_map` applied to the pure `k`-linear content: `X₂ᵇmap`
  -- followed by the invariants inclusion equals the inclusion followed by `φ₃`, both sending an
  -- invariant vector `y` to `layerInfResSESbX2RawFull A h y.1`.
  simpa only [CFT.Foundations.resH0NatIso, NatIso.ofComponents_inv_app] using
    H0Iso_inv_comp_map (layerInfResRangeMap U h) (layerInfResSESbShiftCoeffIncl A U h)
      (layerInfResSESbX2Map A U h) (by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun y => ?_
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, groupCohomology.shortComplexH0_f,
          ModuleCat.hom_ofHom]
        rfl)

/-- **The coinduced middle-term coefficient morphism `φ₂`** `Ind_{G⧸V}(A^V) ⟶
Ind_{G⧸V'}(A^{V'})` for `V' ≤ V`, equivariant for the layer-group tower map
`layerInfResRangeMap U h` (`U/V' →* U/V`): the raw coinduced change-of-group map
`layerInfResSESaX2Raw` as a morphism of the restricted `Ind` modules, its
equivariance the intertwining `layerInfResSESaX2Raw_intertwine`.  This is the
middle (`X₂`) coefficient map of the change-of-group morphism of the
`(U/V)`-restricted defining SES `0 → A^V → Ind(A^V) → A₁^V → 0` fed to
`map_comm_δ` (mirrors `layerInfResSESbShiftCoeffIncl`, the `X₃` shifted map). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coinduced coefficient morphism φ₂
@[implicit_reducible]
noncomputable def layerInfResSESbCoindCoeffIncl {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    Rep.res (layerInfResRangeMap U h)
        (Rep.res (layerImgQuot U V).subtype
          (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A V)).X₂) ⟶
      Rep.res (layerImgQuot U V').subtype
        (CFT.Foundations.shiftUpShortComplex (Rep.quotientToInvariants A V')).X₂ :=
  Rep.ofHom ⟨layerInfResSESaX2Raw A h, fun g => by
    ext x
    exact layerInfResSESaX2Raw_intertwine A U h g x⟩

/-- **The δ-level change-of-group square** feeding the connecting-map naturality.
For `V' ≤ V ≤ U`, the degree-`0` change-of-group map on `H⁰(U/V, A₁^V)` composed
with the connecting map `δ⁰_{V'}` equals `δ⁰_V` followed by the raw layer
inflation `layerInfResSESbX3Map = layerInfResRawInfl A U h 1` on `H¹`.  This is
`map_comm_δ` applied to the change-of-group morphism of the `(U/V)`-restricted
defining SES induced by the layer tower `U/V' ↠ U/V` (coefficient maps: the
inclusion `A^V ↪ A^{V'}` = `layerInfResCoeffIncl` on `X₁`, the coinduced change of
group on the middle `Ind` term, and `layerInfResSESbShiftCoeffIncl` on `X₃ =
A₁`).  Deferred to a follow-up proof task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ-level change-of-group square (map_comm_δ)
theorem layerInfResSESbGApp_naturality_δ {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    groupCohomology.map (layerInfResRangeMap U h)
          (layerInfResSESbShiftCoeffIncl A U h) 0
        ≫ groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_res_shortExact
            (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))) 0 1 rfl
      = groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_res_shortExact
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))) 0 1 rfl
        ≫ layerInfResSESbX3Map A U h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `map_comm_δ` for `f = layerInfResRangeMap U h`, coefficient maps
  -- `φ₁ = layerInfResCoeffIncl` (on `A^V`), `φ₂ = layerInfResSESbCoindCoeffIncl`
  -- (coinduced, on `Ind(A^V)`), `φ₃ = layerInfResSESbShiftCoeffIncl` (on `A₁^V`).
  -- `map f φ₁ 1 = layerInfResRawInfl A U h 1 = layerInfResSESbX3Map A U h` by defn.
  exact CFT.Foundations.map_comm_δ (layerInfResRangeMap U h)
    (CFT.Foundations.shiftUpShortComplex_res_shortExact
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (layerImgQuot U
          (V.obj.unop : Subgroup G)))
    (CFT.Foundations.shiftUpShortComplex_res_shortExact
      (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G)) (layerImgQuot U
          (V'.obj.unop : Subgroup G)))
    (layerInfResCoeffIncl A U h)
    (layerInfResSESbCoindCoeffIncl A U h)
    (layerInfResSESbShiftCoeffIncl A U h)
    -- h₁₂: `(res f) X.f ≫ φ₂ = φ₁ ≫ Y.f`, i.e. the constant-inclusion square
    -- `raw (shiftUpHom_V w) = shiftUpHom_{V'} (incl w)`.
    (by
      ext x
      exact layerInfResSESaX2Raw_shiftUpHom A h x)
    -- h₂₃: `(res f) X.g ≫ φ₃ = φ₂ ≫ Y.g`, i.e. the descent square
    -- `rawFull (proj_V x) = proj_{V'} (raw x)`.
    (by
      ext x
      exact layerInfResSESbX2RawFull_fac A h x)
    0 1 rfl

/-- **Purely categorical assembly** of the connecting-map naturality square from
the H⁰-square and the δ-square.  For arrows `a, M, M', p, d, d', b` in any
category with `a ≫ M' = M ≫ p` and `p ≫ d' = d ≫ b`, the factored square
`a ≫ (M' ≫ d') = (M ≫ d) ≫ b` holds by associativity.  Isolating the
reassociation here (over rigid arrow fvars) keeps it clear of the
`resH0NatIso ≫ groupCohomology.δ` object seam in the instantiation. -/
private theorem layerInfResSESbGApp_naturality_assemble {C : Type*} [Category C]
    {X₂ X₂' Y Y' Z Z' : C} (a : X₂ ⟶ X₂') (M : X₂ ⟶ Y) (M' : X₂' ⟶ Y')
    (p : Y ⟶ Y') (d : Y ⟶ Z) (d' : Y' ⟶ Z') (b : Z ⟶ Z')
    (hM : a ≫ M' = M ≫ p) (hδ : p ≫ d' = d ≫ b) :
    a ≫ (M' ≫ d') = (M ≫ d) ≫ b := by
  rw [← Category.assoc, hM, Category.assoc, hδ, ← Category.assoc]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of SES (b) connecting map g
theorem layerInfResSESbGApp_naturality {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESbX2Map A U h ≫ layerInfResSESbGApp A U V'
      = layerInfResSESbGApp A U V ≫ layerInfResSESbX3Map A U h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Factor `g = M ≫ δ⁰` at both layers.  The composites `M ≫ δ⁰` are formed once
  -- (at default transparency) inside `layerInfResSESbGApp_eq`; reusing those exact
  -- terms below means the `resH0NatIso ≫ groupCohomology.δ` object seam is never re-crossed by
  -- `rw`/`calc`.  (ELABORATION.md technique 1/11: consume already-elaborated eqs.)
  have eV := layerInfResSESbGApp_eq A U V
  have eV' := layerInfResSESbGApp_eq A U V'
  rw [eV, eV']
  -- Goal: `X₂map ≫ (M' ≫ δ') = (M ≫ δ) ≫ X₃map`.  The H⁰-square and the δ-square
  -- feed the purely categorical `assemble` lemma; the only defeq crossing the seam
  -- is the (now syntactic) match of `M' ≫ δ'` against the composite reused verbatim
  -- from `layerInfResSESbGApp_eq`.
  have hM := layerInfResSESbGApp_naturality_H0 A U h
  have hδ := layerInfResSESbGApp_naturality_δ A U h
  exact layerInfResSESbGApp_naturality_assemble
    (layerInfResSESbX2Map A U h) _ _ _ _ _ (layerInfResSESbX3Map A U h) hM hδ

/-- **The SES-(b) first natural transformation** `layerInfResSESaX3 ⟶
layerInfResSESbX2` (`X₁ = B_V ⟶ X₂ = (A₁^V)^{U/V}`) of layer functors,
componentwise the `forget₂` of the finite SES-(b) image inclusion `invSESb.f`
(`layerInfResSESbFApp`).  Naturality is `layerInfResSESbFApp_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) natural transformation f
@[implicit_reducible]
noncomputable def layerInfResSESbF : layerInfResSESaX3 A U ⟶ layerInfResSESbX2 A U where
  app V := layerInfResSESbFApp A U V
  naturality {X Y} f := layerInfResSESbFApp_naturality A U
    (show (Y.obj.unop : Subgroup G) ≤ X.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)

@[simp]
theorem layerInfResSESbF_app (V : LayerInfResIndexCat U) :
    (layerInfResSESbF A U).app V = layerInfResSESbFApp A U V := rfl

/-- **The SES-(b) second natural transformation** `layerInfResSESbX2 ⟶
layerInfResSESbX3` (`X₂ = (A₁^V)^{U/V} ⟶ X₃ = H¹(U/V, A^V)`) of layer functors,
componentwise the `forget₂` of the finite SES-(b) connecting map `invSESb.g =
invConnecting` (`layerInfResSESbGApp`).  Naturality is
`layerInfResSESbGApp_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) natural transformation g
@[implicit_reducible]
noncomputable def layerInfResSESbG : layerInfResSESbX2 A U ⟶ layerInfResSESbX3 A U where
  app V := layerInfResSESbGApp A U V
  naturality {X Y} f := layerInfResSESbGApp_naturality A U
    (show (Y.obj.unop : Subgroup G) ≤ X.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)

@[simp]
theorem layerInfResSESbG_app (V : LayerInfResIndexCat U) :
    (layerInfResSESbG A U).app V = layerInfResSESbGApp A U V := rfl

/-- **Componentwise zero-composite** `f_V ≫ g_V = 0` at each layer `V ≤ U`:
`forget₂` of the finite SES-(b) zero-composite `(invSESb ..).zero`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbFApp_comp_gApp_zero (V : LayerInfResIndexCat U) :
    layerInfResSESbFApp A U V ≫ layerInfResSESbGApp A U V = 0 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have key := congrArg
    (forget₂ (Rep k ((G ⧸ (V.obj.unop : Subgroup G)) ⧸
      layerImgQuot U (V.obj.unop : Subgroup G))) (ModuleCat k)).map
    (CFT.Foundations.invSESb (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).zero
  rw [Functor.map_comp, Functor.map_zero] at key
  exact key

/-- **The SES-(b) ShortComplex of layer functors**
`layerInfResSESaX3 → layerInfResSESbX2 → layerInfResSESbX3` over
`LayerInfResIndexCat U`, assembled from the two natural transformations
`layerInfResSESbF` and `layerInfResSESbG` with the componentwise zero-composite
`layerInfResSESbFApp_comp_gApp_zero`.  Analogous to `layerInfResDiagram` and to
the SES-(a) `layerInfResSESaDiagram`, but the non-vanishing SES (b)
`0 → B_V → (A₁^V)^{U/V} → H¹(U/V, A^V) → 0` at module (`forget₂`) level. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the SES (b) layer ShortComplex
@[implicit_reducible]
noncomputable def layerInfResSESbDiagram :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (layerInfResSESbF A U) (layerInfResSESbG A U) (by
    refine NatTrans.ext (funext fun V => ?_)
    rw [NatTrans.comp_app, Limits.zero_app]
    exact layerInfResSESbFApp_comp_gApp_zero A U V)

/-- **Levelwise short-exactness of the SES-(b) layer ShortComplex.**
At each layer `V ≤ U`, evaluating `layerInfResSESbDiagram` at `V` gives the
`forget₂` (to `ModuleCat k`) of the finite SES (b)
`invSESb (Rep.quotientToInvariants A V) (U/V)`, which is short exact **unconditionally** (no
hypothesis on `A`) by `invSESb_shortExact`.  Exactness transports across the
forgetful functor via `repForget_exact`; `mono_f`/`epi_g` transport via
`Rep.mono_iff_injective` / `Rep.epi_iff_surjective`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — levelwise short-exactness of SES (b)
theorem layerInfResSESbDiagram_shortExact (V : LayerInfResIndexCat U) :
    ((layerInfResSESbDiagram A U).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U)
          (ModuleCat.{u} k)).obj V)).ShortExact := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have hSE := CFT.Foundations.invSESb_shortExact (Rep.quotientToInvariants A
      (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G))
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact repForget_exact hSE.exact
  · exact (ModuleCat.mono_iff_injective _).2
      ((Rep.mono_iff_injective _).1 hSE.mono_f)
  · exact (ModuleCat.epi_iff_surjective _).2
      ((Rep.epi_iff_surjective _).1 hSE.epi_g)

/-! ## The SES-(a) image-term *cohomology* object `Hⁿ((G/V)/(U/V), B_V)`

This is the SOURCE side of the colimit-level connecting map `δ^{(a)}` (parent
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-2-2`).  At each layer `V ≤ U` we take the
degree-`n` group cohomology of the honest SES-(a) image term
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₃ = B_V`, computed over the group
`(G/V)/(U/V)`.  This is exactly the source of `CFT.Foundations.invSESa_δ`.

Only the **object value** of the layer-indexed cohomology functor
`layerInfResSESaX3Coh` is provided here; its transition maps and functor laws are
the follow-up children
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-2-2-1-1` (the Rep-level compatible-pair
coefficient morphism `res f (X₃_V) ⟶ X₃_{V'}` — the honest coefficient for
`groupCohomology.map`) and `triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-2-2-1-2` (the
cohomology transition map via `groupCohomology.map` along the compatible pair and
the assembled functor with its `map_id`/`map_comp` laws). -/

/-- The **object value** of the SES-(a) image-term cohomology functor at a layer
`V ≤ U`: the degree-`n` group cohomology
`Hⁿ((G/V)/(U/V), B_V) = groupCohomology (invSESa (Rep.quotientToInvariants A V) (U/V)).X₃ n` of
the honest SES-(a) image term, computed over the group `(G/V)/(U/V)`.  Taken
literally as `groupCohomology` of the `X₃` term of `CFT.Foundations.invSESa`, so
it is *definitionally* the source object of `CFT.Foundations.invSESa_δ` at this
layer. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image-term cohomology
@[implicit_reducible]
noncomputable def layerInfResSESaX3CohObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  groupCohomology (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G))).X₃ n

/-- Faithfulness of the SES-(a) image-term cohomology object value: it is the
degree-`n` group cohomology of the honest SES-(a) image term
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₃`, i.e. the exact source of the connecting map
`CFT.Foundations.invSESa_δ (Rep.quotientToInvariants A V) (U/V) n`.  Holds by `rfl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3CohObj_def (V : LayerInfResIndexCat U) :
    layerInfResSESaX3CohObj A n U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        haveI : (U : Subgroup G).Normal := U.isNormal'
        groupCohomology (CFT.Foundations.invSESa (Rep.quotientToInvariants A
            (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).X₃ n :=
  rfl

/-! ## SES (a) first-term cohomology functor `V ↦ Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})`

This section builds the **layer-indexed cohomology functor** of the SES-(a)
first term, the TARGET side of the colimit-level connecting map `δ^{(a)}`.  At
each layer `V ∈ LayerInfResIndexCat U` the value is the degree-`(n+1)` group
cohomology of the SES-(a) first term `(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁` over the
group `(G/V)/(U/V)`, i.e.
`Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})` — the exact target of `invSESa_δ`.

Because `(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁` is *definitionally*
`(Rep.quotientToInvariants A V).quotientToInvariants (U/V) = (A^V)^{U/V}`, this cohomology is
identified with the constant value `Hⁿ⁺¹(G/U, A^U)` via the per-layer left iso
`layerInfResLeftIso` (`ContinuousInfResDiagram.lean`, itself built from
`layerQuotQuotEquiv` / `layerCoeffIso` through
`groupCohomologyIsoOfCompatiblePair`).  The object value is stated honestly as
the finite `groupCohomology (invSESa ..).X₁ (n+1)`; the transition maps are the
canonical isos `leftIso_V ≫ leftIso_{V'}.symm`, i.e. the identification of both
layers with the common `Hⁿ⁺¹(G/U, A^U)` (the same identification the abstract
inflation induces on the left term — cf. `inf_comp_layerInfResLeftIso_inv`).
Functoriality follows by iso cancellation, mirroring `layerInfResRightMap_refl` /
`layerInfResRightMap_comp`. -/

/-- The **object value** of the SES-(a) first-term cohomology functor at a layer
`V ≤ U`: the degree-`(n+1)` group cohomology of the SES-(a) first term
`(invSESa (Rep.quotientToInvariants A V) (U/V)).X₁`, i.e.
`Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})`.  Taken literally as
`groupCohomology (invSESa ..).X₁ (n+1)`, so it is *definitionally* the exact
target of the finite connecting map `invSESa_δ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) target Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})
@[implicit_reducible]
noncomputable def layerInfResSESaX1CohObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  groupCohomology
    (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).X₁ (n + 1)

/-- Faithfulness of the object value: `(invSESa ..).X₁` is *definitionally*
`(Rep.quotientToInvariants A V).quotientToInvariants (U/V) = (A^V)^{U/V}`, so the object value is
the degree-`(n+1)` cohomology of that invariants term.  Holds by `rfl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX1CohObj_def (V : LayerInfResIndexCat U) :
    layerInfResSESaX1CohObj A n U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        groupCohomology
          ((Rep.quotientToInvariants A (V.obj.unop : Subgroup G)).quotientToInvariants
            (layerImgQuot U (V.obj.unop : Subgroup G))) (n + 1) :=
  rfl

/-- **The transition map of the SES-(a) first-term cohomology functor**
`Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V}) ⟶ Hⁿ⁺¹((G/V')/(U/V'), (A^{V'})^{U/V'})` for
`V' ≤ V ≤ U` (all open normal): the composite of the per-layer left isos through
the common constant value `Hⁿ⁺¹(G/U, A^U)`,
`leftIso_V ≫ leftIso_{V'}.symm`.  This is the identification the abstract
inflation induces on the SES-(a) first (left) term along the group tower
`(G/V')/(U/V') → (G/V)/(U/V)` and the coefficient inclusion
`(A^V)^{U/V} ↪ (A^{V'})^{U/V'}` (`inf_comp_layerInfResLeftIso_inv`), stated via
`layerInfResLeftIso` / `layerCoeffIso` per this task's note. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) first-term cohomology transition
@[implicit_reducible]
noncomputable def layerInfResSESaX1CohMap {V V' : LayerInfResIndexCat U}
    (_h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX1CohObj A n U V ⟶ layerInfResSESaX1CohObj A n U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
      V.property (n + 1)).hom ≫
    (layerInfResLeftIso (A := A) (V := (V'.obj.unop : Subgroup G)) (U := (U : Subgroup G))
      V'.property (n + 1)).inv

/-- Identity law for the SES-(a) first-term cohomology transition map (both
left isos coincide, `Iso.hom_inv_id`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX1CohMap_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaX1CohMap A n U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `Iso.hom_inv_id` of the named left iso, applied as a term: the endpoint `𝟙` is the iso's own
  -- domain, so no `simp` rewrite has to match the `(invSESa _ _).X₁` spelling of the object. The
  -- terminal ascription to that spelling unfolds Mathlib's `Rep.quotientToInvariantsFunctor`
  -- (upstream seam, annotated).
  exact (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
    V.property (n + 1)).hom_inv_id

/-- Composition law for the SES-(a) first-term cohomology transition map
(transitivity for `W ≤ V' ≤ V`; the middle left iso cancels, `Iso.inv_hom_id`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX1CohMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESaX1CohMap A n U h₁ ≫ layerInfResSESaX1CohMap A n U h₂
      = layerInfResSESaX1CohMap A n U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- The middle left iso cancels (`Iso.inv_hom_id_assoc`), stated on the left isos' own objects
  -- so no rewrite has to match the `(invSESa _ _).X₁` / `Rep.quotientToInvariants` spellings; only
  -- the terminal ascription crosses them (Mathlib's `Rep.quotientToInvariantsFunctor`, annotated).
  let eV := layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
    (U := (U : Subgroup G)) V.property (n + 1)
  let eV' := layerInfResLeftIso (A := A) (V := (V'.obj.unop : Subgroup G))
    (U := (U : Subgroup G)) V'.property (n + 1)
  let eW := layerInfResLeftIso (A := A) (V := (W.obj.unop : Subgroup G))
    (U := (U : Subgroup G)) W.property (n + 1)
  exact ((Category.assoc eV.hom eV'.inv (eV'.hom ≫ eW.inv)).trans
    (eV.hom ≫= eV'.inv_hom_id_assoc eW.inv) :)

/-- The **SES-(a) first-term cohomology functor**
`V ↦ Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})` of the finite-layer abstract
inflation–restriction diagram, the TARGET side of the colimit-level connecting
map `δ^{(a)}`.  Its object value is `layerInfResSESaX1CohObj` (the honest finite
`groupCohomology (invSESa ..).X₁ (n+1)`); its transition maps are
`layerInfResSESaX1CohMap` (the per-layer identifications with the constant
`Hⁿ⁺¹(G/U, A^U)`), with functoriality laws `layerInfResSESaX1CohMap_refl` /
`layerInfResSESaX1CohMap_comp`.  This mirrors the shape of `layerInfResRight`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) first-term cohomology functor
@[implicit_reducible]
noncomputable def layerInfResSESaX1Coh : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESaX1CohObj A n U V
  map {P Q} f := layerInfResSESaX1CohMap A n U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESaX1CohMap_refl A n U
  map_comp _ _ := (layerInfResSESaX1CohMap_comp A n U _ _).symm

@[simp]
theorem layerInfResSESaX1Coh_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESaX1Coh A n U).obj V = layerInfResSESaX1CohObj A n U V :=
  rfl
variable (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G)

/-! ## The Rep-level compatible-pair coefficient morphism on SES-(a) `X₃`

For `V' ≤ V ≤ U` (all open normal) this section builds the honest `Rep` morphism
`res f (X₃_V) ⟶ X₃_{V'}` over the **layer group hom**
`f : (G/V')/(U/V') →* (G/V)/(U/V)`, the coefficient consumed by
`groupCohomology.map f _ n` to form the SES-(a) `X₃` cohomology transition map
(child `triviality-…-2-2-1-2`).  `f` is the transport of `MonoidHom.id (G/U)`
across the Noether-third isos `layerQuotQuotEquiv` (`(G/V)/(U/V) ≅ G/U`).  The
equivariance content is proven honestly: the middle-term (`X₂ = Iᴴ`)
change-of-group map `layerInfResSESaX2Map` intertwines the two quotient-group
actions along `f` (reduced through the coefficient inclusion `A^V ↪ A^{V'}`
equivariance and the coinduced action on `Ind`), and the image-term (`X₃ = B_V`)
equivariance is derived from that middle-term intertwining through the SES-(a)
image factorisation `layerInfResSESaX3_fac`. -/

/-- **The layer group hom** `f : (G/V')/(U/V') →* (G/V)/(U/V)` for `V' ≤ V ≤ U`
(all open normal): the transport of `MonoidHom.id (G/U)` across the Noether-third
isos `layerQuotQuotEquiv`, i.e.
`(layerQuotQuotEquiv h_V).symm ∘ (layerQuotQuotEquiv h_V')`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer group hom (G/V')/(U/V') → (G/V)/(U/V)
@[implicit_reducible]
noncomputable def layerInfResSESaLayerHom {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)) →*
      ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) :=
  -- `h` is kept in the signature (it documents `V' ≤ V`, and every caller supplies it) but the
  -- map itself does not depend on it; `haveI` inlines, so this adds nothing to the term.
  haveI _ := h
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (layerQuotQuotEquiv V.property).symm.toMonoidHom.comp
    (layerQuotQuotEquiv V'.property).toMonoidHom

-- blueprint.tex foundations:inf-res (Prop. 1.29) — value of the layer group hom on cosets
theorem layerInfResSESaLayerHom_mk_mk {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) (g : G) :
    layerInfResSESaLayerHom U h
        (((g : G ⧸ (V'.obj.unop : Subgroup G)) :
          (G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)))
      = ((g : G ⧸ (V.obj.unop : Subgroup G)) :
          (G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  change (layerQuotQuotEquiv V.property).symm
      ((layerQuotQuotEquiv V'.property) _) = _
  rw [layerQuotQuotEquiv_mk_mk, MulEquiv.symm_apply_eq, layerQuotQuotEquiv_mk_mk]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law of the layer group hom
theorem layerInfResSESaLayerHom_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaLayerHom U (le_refl (V.obj.unop : Subgroup G)) = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ q =>
    induction q using QuotientGroup.induction_on with
    | _ g =>
      rw [layerInfResSESaLayerHom_mk_mk]
      rfl

-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law of the layer group hom
theorem layerInfResSESaLayerHom_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    (layerInfResSESaLayerHom U h₁).comp (layerInfResSESaLayerHom U h₂)
      = layerInfResSESaLayerHom U (h₂.trans h₁) := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ q =>
    induction q using QuotientGroup.induction_on with
    | _ g =>
      rw [MonoidHom.comp_apply, layerInfResSESaLayerHom_mk_mk,
        layerInfResSESaLayerHom_mk_mk, layerInfResSESaLayerHom_mk_mk]

omit [TopologicalSpace G] in
/-- Coefficient-inclusion equivariance for the full quotient action along
`p = QuotientGroup.map V' V id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient inclusion equivariance
theorem layerInfResCoeffIncl_equivariant {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (τ' : G ⧸ V') (w : (Rep.quotientToInvariants A V).V) :
    Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
        ((Rep.quotientToInvariants A V).ρ (QuotientGroup.map V' V (MonoidHom.id G)
            (by simpa using h) τ') w)
      = (Rep.quotientToInvariants A V').ρ τ'
          (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) w) := by
  induction τ' using QuotientGroup.induction_on with
  | _ g => rfl

omit [TopologicalSpace G] in
/-- Change-of-group equivariance of the raw coinduced map, at the `ind` level,
along `p = QuotientGroup.map V' V id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coinduced change-of-group equivariance
theorem layerInfResSESaX2Raw_equivariant {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (τ' : G ⧸ V') (z : (ind (Rep.quotientToInvariants A V)).V) :
    layerInfResSESaX2Raw A h ((ind (Rep.quotientToInvariants A V)).ρ
        (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) τ') z)
      = (ind (Rep.quotientToInvariants A V')).ρ τ' (layerInfResSESaX2Raw A h z) := by
  funext τ
  simp only [ind_ρ_apply, layerInfResSESaX2Raw_apply]
  rw [← map_inv, ← map_mul]
  exact layerInfResCoeffIncl_equivariant A h τ'
    (z (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) (τ'⁻¹ * τ)))

/-- Pointwise intertwining of the SES-(a) middle-term transition map with the two
quotient-group actions along `f = layerInfResSESaLayerHom`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₂ term intertwining along f
theorem layerInfResSESaX2_intertwining {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (γ : (G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G))
    (v : (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₂.V) :
    (layerInfResSESaX2Map A U h).hom
        ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₂.ρ
          (layerInfResSESaLayerHom U h γ) v)
      = (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).X₂.ρ γ
          ((layerInfResSESaX2Map A U h).hom v) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  induction γ using QuotientGroup.induction_on with
  | _ q =>
    induction q using QuotientGroup.induction_on with
    | _ g =>
      rw [layerInfResSESaLayerHom_mk_mk]
      apply Subtype.ext
      exact layerInfResSESaX2Raw_equivariant A h (g : G ⧸ (V'.obj.unop : Subgroup G)) v.1

/-- The **Rep-level compatible-pair coefficient morphism on the SES-(a) middle
term** `res f (X₂_V) ⟶ X₂_{V'}` over the layer group hom `f`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₂ compatible-pair coefficient morphism
@[implicit_reducible]
noncomputable def layerInfResSESaX2RepMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    Rep.res (layerInfResSESaLayerHom U h)
        (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).X₂ ⟶
      (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
        (layerImgQuot U (V'.obj.unop : Subgroup G))).X₂ :=
  Rep.ofHom ((layerInfResSESaX2Map A U h).hom.intertwiningMap_of_isIntertwiningMap _ _
    (fun γ v => layerInfResSESaX2_intertwining A U h γ v))

@[simp]
theorem layerInfResSESaX2RepMap_hom_toLinearMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (layerInfResSESaX2RepMap A U h).hom.toLinearMap = (layerInfResSESaX2Map A U h).hom :=
  rfl

/-- Pointwise intertwining of the SES-(a) image-term transition map, derived from
the middle-term intertwining and the image factorisation. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₃ term intertwining along f
theorem layerInfResSESaX3_intertwining {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (γ : (G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G))
    (b : (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₃.V) :
    (layerInfResSESaX3Map A U h).hom
        ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₃.ρ
          (layerInfResSESaLayerHom U h γ) b)
      = (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).X₃.ρ γ
          ((layerInfResSESaX3Map A U h).hom b) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- proj equivariance at each layer (proj is forget₂ of the SES-(a) `g`, a Rep hom)
  have hprojV : ∀ (σ) (w),
      (layerInfResSESaX3Proj A U V).hom
          ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₂.ρ σ w)
        = (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₃.ρ σ
            ((layerInfResSESaX3Proj A U V).hom w) := fun σ w =>
    Rep.hom_comm_apply (CFT.Foundations.invSESa (Rep.quotientToInvariants A
        (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))).g σ w
  have hprojV' : ∀ (σ) (w),
      (layerInfResSESaX3Proj A U V').hom
          ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).X₂.ρ σ w)
        = (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).X₃.ρ σ
            ((layerInfResSESaX3Proj A U V').hom w) := fun σ w =>
    Rep.hom_comm_apply (CFT.Foundations.invSESa (Rep.quotientToInvariants A
        (V'.obj.unop : Subgroup G))
      (layerImgQuot U (V'.obj.unop : Subgroup G))).g σ w
  -- module-level factorisation square, evaluated
  have hfac : ∀ (w),
      (layerInfResSESaX3Map A U h).hom ((layerInfResSESaX3Proj A U V).hom w)
        = (layerInfResSESaX3Proj A U V').hom ((layerInfResSESaX2Map A U h).hom w) := by
    intro w
    have := congrArg (fun m => (ModuleCat.Hom.hom m) w) (layerInfResSESaX3_fac A U h)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
  obtain ⟨z, rfl⟩ := layerInfResSESaX3Proj_surjective A U V b
  rw [← hprojV, hfac, layerInfResSESaX2_intertwining A U h γ z, hprojV', ← hfac]

/-- The **Rep-level compatible-pair coefficient morphism on the SES-(a) image
term** `res f (X₃_V) ⟶ X₃_{V'}` over the layer group hom `f`.  This is the honest
coefficient consumed by `groupCohomology.map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₃ compatible-pair coefficient morphism
@[implicit_reducible]
noncomputable def layerInfResSESaX3RepMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    Rep.res (layerInfResSESaLayerHom U h)
        (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).X₃ ⟶
      (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
        (layerImgQuot U (V'.obj.unop : Subgroup G))).X₃ :=
  Rep.ofHom ((layerInfResSESaX3Map A U h).hom.intertwiningMap_of_isIntertwiningMap _ _
    (fun γ b => layerInfResSESaX3_intertwining A U h γ b))

@[simp]
theorem layerInfResSESaX3RepMap_hom_toLinearMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (layerInfResSESaX3RepMap A U h).hom.toLinearMap = (layerInfResSESaX3Map A U h).hom :=
  rfl

/-! ## SES (a) image-term cohomology functor `V ↦ Hⁿ((G/V)/(U/V), B_V)`

This section assembles the **layer-indexed cohomology functor** of the SES-(a)
image term, the SOURCE side of the colimit-level connecting map `δ^{(a)}`.  At
each layer `V ∈ LayerInfResIndexCat U` the value is the object value
`layerInfResSESaX3CohObj A n U V = Hⁿ((G/V)/(U/V), B_V)` built above; the
transition map for `V' ≤ V ≤ U` is the honest `groupCohomology` functoriality
map `groupCohomology.map f φ n` along the compatible pair
`(f, φ) = (layerInfResSESaLayerHom U h, layerInfResSESaX3RepMap A U h)`, with no
`G/U` proxy shortcut.  Functoriality follows from `groupCohomology.map_id` /
`groupCohomology.map_comp` together with the layer-hom laws
`layerInfResSESaLayerHom_refl` / `layerInfResSESaLayerHom_comp` and the
X₃-transition laws `layerInfResSESaX3Map_refl` / `layerInfResSESaX3Map_comp`,
bridged through the bookkeeping helper `groupCohomology.map_congr`; this
mirrors `layerInfResSESaX1Coh` and `layerInfResRight`. -/

-- Re-pin the variable order (A, n, U) for the cohomology-functor declarations
-- below; the intervening `variable` re-declaration above dropped `n`.
variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **The transition map of the SES-(a) image-term cohomology functor**
`Hⁿ((G/V)/(U/V), B_V) ⟶ Hⁿ((G/V')/(U/V'), B_{V'})` for `V' ≤ V ≤ U` (all open
normal): the `groupCohomology` functoriality map along the compatible pair
`(f, φ)` with `f = layerInfResSESaLayerHom U h : (G/V')/(U/V') →* (G/V)/(U/V)`
and `φ = layerInfResSESaX3RepMap A U h : res f (X₃_V) ⟶ X₃_{V'}` the honest
image-term coefficient morphism.  No `G/U` proxy shortcut: the domain/codomain
are literally `layerInfResSESaX3CohObj` (definitionally `groupCohomology
(invSESa ..).X₃ n`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image-term cohomology transition
@[implicit_reducible]
noncomputable def layerInfResSESaX3CohMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX3CohObj A n U V ⟶ layerInfResSESaX3CohObj A n U V' :=
  groupCohomology.map (layerInfResSESaLayerHom U h) (layerInfResSESaX3RepMap A U h) n

/-- Identity law for the SES-(a) image-term cohomology transition map: along the
identity layer, `f = MonoidHom.id` (`layerInfResSESaLayerHom_refl`) and the
coefficient reduces to `𝟙` (`layerInfResSESaX3Map_refl`), so `map_id` applies via
`groupCohomology.map_congr`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3CohMap_refl {V : LayerInfResIndexCat U} :
    layerInfResSESaX3CohMap A n U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  change groupCohomology.map (layerInfResSESaLayerHom U (le_refl (V.obj.unop : Subgroup G)))
      (layerInfResSESaX3RepMap A U (le_refl (V.obj.unop : Subgroup G))) n = 𝟙 _
  rw [groupCohomology.map_congr (φ := layerInfResSESaX3RepMap A U (le_refl
      (V.obj.unop : Subgroup G)))
      (ψ := 𝟙 ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₃))
      (layerInfResSESaLayerHom_refl U)
      (by rw [layerInfResSESaX3RepMap_hom_toLinearMap, layerInfResSESaX3Map_refl]; rfl) n,
    groupCohomology.map_id]

/-- Composition law for the SES-(a) image-term cohomology transition map
(transitivity for `W ≤ V' ≤ V`): `groupCohomology.map_comp` collapses the
composite along the composed compatible pair, whose group hom is
`layerInfResSESaLayerHom_comp` and whose coefficient underlying map is
`layerInfResSESaX3Map_comp`, matched via `groupCohomology.map_congr`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaX3CohMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResSESaX3CohMap A n U h₁ ≫ layerInfResSESaX3CohMap A n U h₂
      = layerInfResSESaX3CohMap A n U (h₂.trans h₁) := by
  change groupCohomology.map (layerInfResSESaLayerHom U h₁) (layerInfResSESaX3RepMap A U h₁) n ≫
      groupCohomology.map (layerInfResSESaLayerHom U h₂) (layerInfResSESaX3RepMap A U h₂) n
      = groupCohomology.map (layerInfResSESaLayerHom U (h₂.trans h₁))
          (layerInfResSESaX3RepMap A U (h₂.trans h₁)) n
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr (layerInfResSESaLayerHom_comp U h₁ h₂) ?_ n
  ext x
  change (layerInfResSESaX3Map A U h₂).hom ((layerInfResSESaX3Map A U h₁).hom x)
      = (layerInfResSESaX3Map A U (h₂.trans h₁)).hom x
  rw [← layerInfResSESaX3Map_comp A U h₁ h₂]
  rfl

/-- The **SES-(a) image-term cohomology functor** `V ↦ Hⁿ((G/V)/(U/V), B_V)` of
the finite-layer abstract inflation–restriction diagram, the SOURCE side of the
colimit-level connecting map `δ^{(a)}`.  Its object value is
`layerInfResSESaX3CohObj` (the honest finite `groupCohomology (invSESa ..).X₃ n`,
the exact source of `invSESa_δ`); its transition maps are
`layerInfResSESaX3CohMap` (the honest `groupCohomology.map` along the compatible
pair, no `G/U` proxy), with functoriality laws `layerInfResSESaX3CohMap_refl` /
`layerInfResSESaX3CohMap_comp`.  This mirrors `layerInfResSESaX1Coh` /
`layerInfResSESbX3` / `layerInfResRight`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) image-term cohomology functor
@[implicit_reducible]
noncomputable def layerInfResSESaX3Coh : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResSESaX3CohObj A n U V
  map {P Q} f := layerInfResSESaX3CohMap A n U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResSESaX3CohMap_refl A n U
  map_comp _ _ := (layerInfResSESaX3CohMap_comp A n U _ _).symm

@[simp]
theorem layerInfResSESaX3Coh_obj (V : LayerInfResIndexCat U) :
    (layerInfResSESaX3Coh A n U).obj V = layerInfResSESaX3CohObj A n U V :=
  rfl

/-- Pointwise intertwining of the SES-(a) first-term transition map with the two
quotient-group actions along `f = layerInfResSESaLayerHom`.  Mirrors
`layerInfResSESaX2_intertwining`, reduced through
`layerInfResCoeffIncl_equivariant`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₁ term intertwining along f
theorem layerInfResSESaX1_intertwining {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (γ : (G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G))
    (v : (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₁.V) :
    (layerInfResSESaX1Map A U h).hom
        ((CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).X₁.ρ
          (layerInfResSESaLayerHom U h γ) v)
      = (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).X₁.ρ γ
          ((layerInfResSESaX1Map A U h).hom v) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  induction γ using QuotientGroup.induction_on with
  | _ q =>
    induction q using QuotientGroup.induction_on with
    | _ g =>
      rw [layerInfResSESaLayerHom_mk_mk]
      apply Subtype.ext
      exact layerInfResCoeffIncl_equivariant A h (g : G ⧸ (V'.obj.unop : Subgroup G)) v.1

/-- The **Rep-level compatible-pair coefficient morphism on the SES-(a) first
term** `res f (X₁_V) ⟶ X₁_{V'}` over the layer group hom `f`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₁ compatible-pair coefficient morphism
@[implicit_reducible]
noncomputable def layerInfResSESaX1RepMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    Rep.res (layerInfResSESaLayerHom U h)
        (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))).X₁ ⟶
      (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
        (layerImgQuot U (V'.obj.unop : Subgroup G))).X₁ :=
  Rep.ofHom ((layerInfResSESaX1Map A U h).hom.intertwiningMap_of_isIntertwiningMap _ _
    (fun γ v => layerInfResSESaX1_intertwining A U h γ v))

@[simp]
theorem layerInfResSESaX1RepMap_hom_toLinearMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (layerInfResSESaX1RepMap A U h).hom.toLinearMap = (layerInfResSESaX1Map A U h).hom :=
  rfl

/-- **`f`-square of the SES-(a) inclusion `X₁ → X₂`.**  The Rep-level `map_comm_δ`
compatibility square `(res f) X.f ≫ φ₂ = φ₁ ≫ Y.f`, reducing on underlying
modules to `layerInfResSESaFMap_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — compatible-pair square X₁ → X₂
theorem layerInfResSESa_comm₁₂ {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (Rep.resFunctor (layerInfResSESaLayerHom U h)).map
          (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).f
        ≫ layerInfResSESaX2RepMap A U h
      = layerInfResSESaX1RepMap A U h
        ≫ (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).f := by
  apply Rep.hom_ext
  ext w
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) w)
    (layerInfResSESaFMap_naturality A U h)
  simp only [ModuleCat.hom_comp] at key
  exact key.symm

/-- **`f`-square of the SES-(a) image factorisation `X₂ ↠ X₃`.**  The Rep-level
`map_comm_δ` compatibility square `(res f) X.g ≫ φ₃ = φ₂ ≫ Y.g`, reducing on
underlying modules to `layerInfResSESaX3_fac`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — compatible-pair square X₂ ↠ X₃
theorem layerInfResSESa_comm₂₃ {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (Rep.resFunctor (layerInfResSESaLayerHom U h)).map
          (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))).g
        ≫ layerInfResSESaX3RepMap A U h
      = layerInfResSESaX2RepMap A U h
        ≫ (CFT.Foundations.invSESa (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G))).g := by
  apply Rep.hom_ext
  ext w
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) w)
    (layerInfResSESaX3_fac A U h)
  simp only [ModuleCat.hom_comp] at key
  exact key

/-- **The SES-(a) first-term cohomology transition is the change-of-group map.**
For `V' ≤ V ≤ U`, `layerInfResSESaX1CohMap` (defined via the left-iso
identifications with `Hⁿ⁺¹(G/U, A^U)`) equals the honest functoriality map
`groupCohomology.map f φ₁ (n+1)` along the layer group hom
`f = layerInfResSESaLayerHom` and the X₁ compatible-pair coefficient morphism
`φ₁ = layerInfResSESaX1RepMap`.  Proof: cancel the target left iso
(`Iso.comp_inv_eq`), rewrite both left-iso `.hom`s as `groupCohomology.map`s
(`groupCohomologyIsoOfCompatiblePair_hom`), compose (`groupCohomology.map_comp`),
and match group hom / coefficient via `groupCohomology.map_congr`.  Mirrors
`inf_comp_layerInfResLeftIso_inv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — X₁ transition = change-of-group map
theorem layerInfResSESaX1CohMap_eq_map {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResSESaX1CohMap A n U h
      = groupCohomology.map (layerInfResSESaLayerHom U h)
          (layerInfResSESaX1RepMap A U h) (n + 1) := by
  -- Split the index objects so their membership proofs become genuine `≤ U`
  -- terms (`hVle`, `hV'le`); the underlying `V.property : layerInfResIndex U V.obj`
  -- is only *defeq* to `≤ U`.
  obtain ⟨Vobj, hVle⟩ := V
  obtain ⟨V'obj, hV'le⟩ := V'
  replace hVle : (Vobj.unop : Subgroup G) ≤ (U : Subgroup G) := hVle
  replace hV'le : (V'obj.unop : Subgroup G) ≤ (U : Subgroup G) := hV'le
  have : (Vobj.unop : Subgroup G).Normal := Vobj.unop.isNormal'
  have : (V'obj.unop : Subgroup G).Normal := V'obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Cancel the target left iso (`Iso.comp_inv_eq`, applied to the named iso so its objects are
  -- the iso's own), turning the goal into
  --   `leftIso_V.hom = map f φ₁ (n+1) ≫ leftIso_{V'}.hom`,
  -- rewrite each `leftIso.hom` as a `groupCohomology.map`
  -- (`groupCohomologyIsoOfCompatiblePair_hom`), combine the RHS composite via
  -- `groupCohomology.map_comp` (as a term: `rw` would need the goal to typecheck with the
  -- `layerInfResSESaX1CohObj` objects), and finish with `groupCohomology.map_congr`.
  refine (Iso.comp_inv_eq (layerInfResLeftIso (A := A) hV'le (n + 1))).2 ?_
  rw [layerInfResLeftIso, layerInfResLeftIso,
    CFT.Foundations.groupCohomologyIsoOfCompatiblePair_hom,
    CFT.Foundations.groupCohomologyIsoOfCompatiblePair_hom]
  refine Eq.trans ?_ (groupCohomology.map_comp (layerInfResSESaLayerHom U h)
    (layerQuotQuotEquiv hV'le).symm.toMonoidHom (layerInfResSESaX1RepMap A U h)
    (CFT.Foundations.compatResSymmHom (layerQuotQuotEquiv hV'le)
      (layerCoeffIso hV'le).symm) (n + 1))
  refine groupCohomology.map_congr ?_ ?_ (n + 1)
  · -- Group-hom side: `eV.symm = f.comp eV'.symm` since `eV'.comp eV'.symm = id`.
    ext x
    simp [layerInfResSESaLayerHom]
  · -- Coefficient side: both underlying maps extract the underlying `A`-vector.
    ext x
    rfl

/-! ## SES (a) layer connecting map `δ^{(a)} : R₃ ⟶ R₁` and its colimit iso

This section assembles the **layer-indexed connecting natural transformation**
`δ^{(a)} : R₃ ⟶ R₁` between the two SES-(a) cohomology functors built above
(`layerInfResSESaX3Coh`, the image-term source `Hⁿ`, and `layerInfResSESaX1Coh`,
the first-term target `Hⁿ⁺¹`), and bundles the induced colimit-level
isomorphism (the degree shift `n ↦ n+1` on the abstract inflation–restriction
diagram).  Both deliverables are STATEMENTS: their component / iso data are
honest but their `naturality` / iso proofs are deferred to the follow-up proof
children.

The component of `δ^{(a)}` at a layer `V` is *literally* the finite connecting
map of SES `(a)` at the `(G/V)/(U/V)`-level,
`CFT.Foundations.invSESa_δ (Rep.quotientToInvariants A V) (U/V) n`, whose source object is
`groupCohomology (invSESa ..).X₃ n = layerInfResSESaX3CohObj` and whose target is
`groupCohomology (invSESa ..).X₁ (n+1) = layerInfResSESaX1CohObj`, so it typechecks
as a component of `R₃ ⟶ R₁` definitionally.  The colimit iso needs `0 < n`, which
is exactly the finite hypothesis of `isIso_invSESa_δ`. -/

/-- **The layer connecting natural transformation `δ^{(a)} : R₃ ⟶ R₁`.**
At each layer `V ∈ LayerInfResIndexCat U` its component is the finite SES-(a)
connecting map `CFT.Foundations.invSESa_δ (Rep.quotientToInvariants A V) (U/V) n`
(`groupCohomology (invSESa ..).X₃ n ⟶ groupCohomology (invSESa ..).X₁ (n+1)`),
which is *definitionally* `layerInfResSESaX3CohObj A n U V ⟶
layerInfResSESaX1CohObj A n U V`.  This is the SOURCE-to-TARGET dimension-shift
map of the finite-layer abstract inflation–restriction diagram. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer connecting map δ^{(a)}
@[implicit_reducible]
noncomputable def layerInfResSESaδ :
    layerInfResSESaX3Coh A n U ⟶ layerInfResSESaX1Coh A n U where
  app V :=
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    CFT.Foundations.invSESa_δ (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) n
  naturality {V V'} φ := by
    have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hx
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    have : (U : Subgroup G).Normal := U.isNormal'
    change layerInfResSESaX3CohMap A n U h ≫ _ = _ ≫ layerInfResSESaX1CohMap A n U h
    rw [layerInfResSESaX1CohMap_eq_map A n U h]
    exact CFT.Foundations.map_comm_δ (layerInfResSESaLayerHom U h)
      (CFT.Foundations.invSESa_shortExact _ _) (CFT.Foundations.invSESa_shortExact _ _)
      (layerInfResSESaX1RepMap A U h) (layerInfResSESaX2RepMap A U h)
      (layerInfResSESaX3RepMap A U h)
      (layerInfResSESa_comm₁₂ A U h) (layerInfResSESa_comm₂₃ A U h) n (n + 1) rfl

/-- The component of the layer connecting map `δ^{(a)}` at a layer `V` is the
finite SES-(a) connecting map `invSESa_δ (Rep.quotientToInvariants A V) (U/V) n`.  Holds by
`rfl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[simp]
theorem layerInfResSESaδ_app (V : LayerInfResIndexCat U) :
    (layerInfResSESaδ A n U).app V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        haveI : (U : Subgroup G).Normal := U.isNormal'
        CFT.Foundations.invSESa_δ (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) n :=
  rfl

/-- **The colimit-level connecting isomorphism of SES `(a)`.**
Taking the colimit over `LayerInfResIndexCat U` of the layer connecting map
`δ^{(a)} : R₃ ⟶ R₁` yields an isomorphism
`colim R₃ ≅ colim R₁` (the degree shift `n ↦ n+1` on the abstract
inflation–restriction colimit), since each component `invSESa_δ` is an
isomorphism for `0 < n` (`isIso_invSESa_δ`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit-level dimension-shift iso of SES (a)
noncomputable def layerInfResSESaδColimIso (hn : 0 < n) :
    CategoryTheory.Limits.colim.obj (layerInfResSESaX3Coh A n U)
      ≅ CategoryTheory.Limits.colim.obj (layerInfResSESaX1Coh A n U) := by
  -- Each component of `δ^{(a)}` is an iso for `0 < n` (`isIso_invSESa_δ`).
  haveI : ∀ V, CategoryTheory.IsIso ((layerInfResSESaδ A n U).app V) := by
    intro V
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    have : (U : Subgroup G).Normal := U.isNormal'
    rw [layerInfResSESaδ_app]
    exact CFT.Foundations.isIso_invSESa_δ
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) n hn
  -- Hence `δ^{(a)}` is a `NatIso` (mirror `invSESaδNatIso`).
  haveI : CategoryTheory.IsIso (layerInfResSESaδ A n U) :=
    CategoryTheory.NatIso.isIso_of_isIso_app _
  -- `colim` preserves isos: transport the assembled iso through `colim.mapIso`.
  exact CategoryTheory.Limits.colim.mapIso
    (CategoryTheory.asIso (layerInfResSESaδ A n U))

/-! ## SES (a) colimit-level inflation-compatibility square (`inf_invSESa_δ` analog)

This section is the colimit/layer form of the finite inflation-compatibility
square `CFT.Foundations.inf_invSESa_δ`
(`CFT/Foundations/InflationRestriction.lean`).  At each layer `V ∈
LayerInfResIndexCat U`, `inf_invSESa_δ` states that the SES-(a) connecting map
`invSESa_δ (A^V) (U/V) n` followed by the abstract inflation
`inf (A^V) (U/V) (n+1)` equals the inflation of the `B_V`-term coefficient map
followed by the `(G/V)`-level connecting map `δ_{G/V}` of
`shiftUpShortComplex (A^V)` (an iso for `0 < n` by `shiftUp_δ_G_iso`).

We assemble these per-layer squares into a commuting square of natural
transformations over `LayerInfResIndexCat U`:

* `layerInfResSESaX1CohLeftIso` — the natural iso `R₁ ≅ layerInfResLeft (n+1)`
  identifying the SES-(a) first-term cohomology functor at degree `n` with the
  constant left functor at degree `n+1` (both are the source of the abstract
  inflation at degree `n+1`);
* `layerInfResSESaInfLeg` — the inflation leg `R₁ ⟶ layerInfResMid (n+1)`,
  componentwise the abstract inflation `inf (A^V) (U/V) (n+1)`;
* `layerInfResSESaδInfRHS` — the RHS leg `R₃ ⟶ layerInfResMid (n+1)`,
  componentwise the explicit `inf_invSESa_δ` right-hand side
  (`B`-inflation ≫ `δ_{G/V}`), a genuine natural transformation;
* `layerInfResSESaδColim_infLeg_square` / `layerInfResSESaInfLegColim_factor` —
  the colimit-level square, exhibiting that the colimit of the inflation leg
  factors through the SES-(a) connecting iso `layerInfResSESaδColimIso`.

Faithfulness: the content of the square is exactly `inf_invSESa_δ` per layer; no
new hypotheses on `A`.  The finite error term relating this to the honest
`layerInfResDiagram (shiftUp A) m U` inflation leg is handled by sibling `-1-3`
(the `δ_{G/V}` leg here stays over `A^V` and introduces no such error). -/

/-- **Natural iso `R₁ ≅ layerInfResLeft (n+1)`.** The SES-(a) first-term
cohomology functor `layerInfResSESaX1Coh A n U`
(`V ↦ Hⁿ⁺¹((G/V)/(U/V), (A^V)^{U/V})`) is identified with the constant left
functor `layerInfResLeft A (n+1) U` (`V ↦ Hⁿ⁺¹(G⧸U, A^U)`) via the per-layer left
iso `layerInfResLeftIso` at degree `n+1`.  Naturality is iso cancellation: the
transition map `layerInfResSESaX1CohMap = leftIso_V.hom ≫ leftIso_{V'}.inv`
composed with `leftIso_{V'}.hom` collapses to `leftIso_V.hom` (the constant
functor's transition is the identity). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — R₁ ≅ constant left functor at degree n+1
@[implicit_reducible]
noncomputable def layerInfResSESaX1CohLeftIso :
    layerInfResSESaX1Coh A n U ≅ layerInfResLeft A (n + 1) U :=
  CategoryTheory.NatIso.ofComponents
    (fun V =>
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      haveI : (U : Subgroup G).Normal := U.isNormal'
      layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
        (U := (U : Subgroup G)) V.property (n + 1))
    (by
      intro V V' φ
      have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
      have : (U : Subgroup G).Normal := U.isNormal'
      have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
        fun _ hx => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hx
      change layerInfResSESaX1CohMap A n U h ≫ _ = _ ≫ 𝟙 _
      -- Iso cancellation as a term (`rw [Category.assoc]` would have to match the
      -- `layerInfResSESaX1CohObj` and `groupCohomology` spellings of the objects).
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        ((Category.comp_id _).trans (Category.comp_id _).symm)))

/-- **The inflation leg `R₁ ⟶ layerInfResMid (n+1)`** of the colimit-level
inflation-compatibility square: the natural iso `layerInfResSESaX1CohLeftIso`
followed by the finite-layer abstract inflation natural transformation
`layerInfResInf A (n+1) U`.  Its component at a layer `V` is exactly the abstract
inflation `inf (A^V) (U/V) (n+1)` (`layerInfResSESaInfLeg_app`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation leg R₁ ⟶ mid at degree n+1
@[implicit_reducible]
noncomputable def layerInfResSESaInfLeg :
    layerInfResSESaX1Coh A n U ⟶ layerInfResMid A (n + 1) U :=
  (layerInfResSESaX1CohLeftIso A n U).hom ≫ layerInfResInf A (n + 1) U

/-- The component of the inflation leg at a layer `V` is the abstract inflation
`inf (A^V) (U/V) (n+1)`: the left iso `.hom` cancels the `.inv` inside
`layerInfResInfApp` (`Iso.hom_inv_id_assoc`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[simp]
theorem layerInfResSESaInfLeg_app (V : LayerInfResIndexCat U) :
    (layerInfResSESaInfLeg A n U).app V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        haveI : (U : Subgroup G).Normal := U.isNormal'
        CFT.Foundations.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) (n + 1) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  simp only [layerInfResSESaInfLeg, NatTrans.comp_app,
    layerInfResSESaX1CohLeftIso,
    layerInfResInf_app, layerInfResInfApp]
  exact Iso.hom_inv_id_assoc _ _

/-- **The RHS leg `R₃ ⟶ layerInfResMid (n+1)`** of the colimit-level
inflation-compatibility square: componentwise the explicit right-hand side of
`CFT.Foundations.inf_invSESa_δ` at the `(G/V)/(U/V)`-level, i.e. the inflation
of the SES-(a) image-term coefficient map `B_V ↪ (A₁^V)^{U/V}` followed by the
`(G/V)`-level connecting map `δ_{G/V}` of `shiftUpShortComplex (A^V)`.  Naturality
is reduced, via `inf_invSESa_δ` per layer, to the naturality of the composite
`layerInfResSESaδ ≫ layerInfResSESaInfLeg`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RHS leg component (B-inflation ≫ δ_{G/V})
@[implicit_reducible]
noncomputable def layerInfResSESaδInfRHSApp (V : LayerInfResIndexCat U) :
    (layerInfResSESaX3Coh A n U).obj V ⟶ (layerInfResMid A (n + 1) U).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  groupCohomology.map (QuotientGroup.mk' (layerImgQuot U (V.obj.unop : Subgroup G)))
      ((Rep.resFunctor (QuotientGroup.mk' (layerImgQuot U (V.obj.unop : Subgroup G)))).map
          (CategoryTheory.Limits.image.ι
            (CFT.Foundations.shiftUpInvariantsShortComplex.{u}
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))).g)
        ≫ Rep.ofHom ((CFT.Foundations.shiftUpShortComplex
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))).X₃.ρ.quotientToInvariants_lift
            (layerImgQuot U (V.obj.unop : Subgroup G)))) n
    ≫ groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n (n + 1) rfl

/-- **The RHS component equals `δ^{(a)} ≫ inflation` per layer.** This is exactly
`CFT.Foundations.inf_invSESa_δ` at the `(G/V)/(U/V)`-level: the explicit
`B`-inflation ≫ `δ_{G/V}` composite equals `invSESa_δ ≫ inf`, i.e. the component
of `layerInfResSESaδ ≫ layerInfResSESaInfLeg` at `V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResSESaδInfRHSApp_eq (V : LayerInfResIndexCat U) :
    layerInfResSESaδInfRHSApp A n U V
      = (layerInfResSESaδ A n U).app V ≫ (layerInfResSESaInfLeg A n U).app V := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [layerInfResSESaδ_app, layerInfResSESaInfLeg_app]
  exact (CFT.Foundations.inf_invSESa_δ (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G)) n).symm

/-- **The RHS leg `R₃ ⟶ layerInfResMid (n+1)`** of the colimit-level
inflation-compatibility square: componentwise `layerInfResSESaδInfRHSApp` (the
explicit `inf_invSESa_δ` right-hand side, `B`-inflation ≫ `δ_{G/V}`).  Naturality
is reduced, via `layerInfResSESaδInfRHSApp_eq` per layer, to the naturality of
the composite `layerInfResSESaδ ≫ layerInfResSESaInfLeg`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RHS leg (B-inflation ≫ δ_{G/V})
@[implicit_reducible]
noncomputable def layerInfResSESaδInfRHS :
    layerInfResSESaX3Coh A n U ⟶ layerInfResMid A (n + 1) U where
  app V := layerInfResSESaδInfRHSApp A n U V
  naturality {V V'} φ := by
    rw [layerInfResSESaδInfRHSApp_eq, layerInfResSESaδInfRHSApp_eq]
    exact (layerInfResSESaδ A n U ≫ layerInfResSESaInfLeg A n U).naturality φ

/-- The component of the RHS leg at a layer `V` is the explicit `inf_invSESa_δ`
right-hand side `layerInfResSESaδInfRHSApp` (holds by `rfl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[simp]
theorem layerInfResSESaδInfRHS_app (V : LayerInfResIndexCat U) :
    (layerInfResSESaδInfRHS A n U).app V = layerInfResSESaδInfRHSApp A n U V :=
  rfl

/-- **The layer-level inflation-compatibility square of SES (a).**
The SES-(a) connecting natural transformation `δ^{(a)} = layerInfResSESaδ`
followed by the inflation leg equals the RHS leg (`B`-inflation ≫ `δ_{G/V}`).
Componentwise this is exactly `CFT.Foundations.inf_invSESa_δ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer inflation-compatibility square
theorem layerInfResSESaδ_comp_infLeg :
    layerInfResSESaδ A n U ≫ layerInfResSESaInfLeg A n U
      = layerInfResSESaδInfRHS A n U := by
  apply NatTrans.ext
  funext V
  rw [NatTrans.comp_app, layerInfResSESaδInfRHS_app]
  exact (layerInfResSESaδInfRHSApp_eq A n U V).symm

/-- **The colimit-level inflation-compatibility square of SES (a).**
Pushing `layerInfResSESaδ_comp_infLeg` through `colim`: the SES-(a) colimit
connecting iso `layerInfResSESaδColimIso` followed by the colimit of the
inflation leg equals the colimit of the RHS leg (`B`-inflation ≫ `δ_{G/V}`).
This is the colimit/layer form of `CFT.Foundations.inf_invSESa_δ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit inflation-compatibility square
theorem layerInfResSESaδColim_infLeg_square (hn : 0 < n) :
    (layerInfResSESaδColimIso A n U hn).hom
        ≫ CategoryTheory.Limits.colim.map (layerInfResSESaInfLeg A n U)
      = CategoryTheory.Limits.colim.map (layerInfResSESaδInfRHS A n U) := by
  rw [layerInfResSESaδColimIso]
  simp only [CategoryTheory.Functor.mapIso_hom, CategoryTheory.asIso_hom]
  rw [← CategoryTheory.Functor.map_comp, layerInfResSESaδ_comp_infLeg]

/-- **The colimit inflation leg factors through the SES-(a) connecting iso.**
Equivalent form of `layerInfResSESaδColim_infLeg_square`: the colimit of the
inflation leg `R₁ ⟶ layerInfResMid (n+1)` factors as
`(layerInfResSESaδColimIso)⁻¹ ≫ colim(RHS leg)`, i.e. through the SES-(a)
colimit connecting iso and the `δ_{G/V}`-composite.  This exhibits the
inflation leg of the layer inf–res diagram at degree `n+1` as factoring, at the
colimit level, through the dimension-shift connecting isomorphism. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation leg factors through δ^{(a)} iso
theorem layerInfResSESaInfLegColim_factor (hn : 0 < n) :
    CategoryTheory.Limits.colim.map (layerInfResSESaInfLeg A n U)
      = (layerInfResSESaδColimIso A n U hn).inv
          ≫ CategoryTheory.Limits.colim.map (layerInfResSESaδInfRHS A n U) := by
  rw [Iso.eq_inv_comp]
  exact layerInfResSESaδColim_infLeg_square A n U hn

end CFT.ProfiniteCohomology
