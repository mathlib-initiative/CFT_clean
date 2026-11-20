/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProjectionNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitCoeffMap


/-!
# Part 9: coefficient-naturality of the flexibility isomorphism

Task `class-formations-6-1-3-2`.  Building on `class-formations-6-1-3-1` (which
supplies the coefficient maps `unFlexibilityLimitCoeffMap` /
`unFlexibilityLimitCoeffMapResidual` on the faithful `\UN` flexibility limits and
their projection compatibilities), this module records **coefficient-naturality
of the flexibility ISOMORPHISM** `flexibility` (`TateLES.lean`, blueprint
`\label{cf:flexibility}`): the flexibility iso intertwines the profinite-Tate
coefficient map `tateProfiniteMap` (on profinite Tate limits) with the
flexibility-limit coefficient map on the flexibility limits, on both the source
`j`-side (`A → A''`) and the residual `i`-side (`A' → A`).

## Proof route

The flexibility iso `(flexibility hlc F hcl hi).hom` is the *inverse* of the
comparison morphism `FlexibleFamily.flexibilityComparison` (the map on Tate
limits induced by the layerwise inclusions `A(U) ⊆ A^U`).  The naturality square
is first established at the level of the *comparison* morphisms — a square landing
in the profinite Tate limit `tateProfinite A''` (resp. `tateProfinite A`), where
joint monomorphy of the projections `tateProfiniteπ` and the cone-leg identity
`flexibilityLimitπ_comp_inclusion` (which builds the layerwise inclusion into the
projection) make the coefficient-map naturality available — and then transported
to the isos by `hom_inv_id`/`inv_hom_id` cancellation.

The flexibility isos live over the whole-group `FlexibleFamily` incarnations
`univNormFamily` / `flexibleFamilyResidual`, whereas the delivered coefficient
maps of `class-formations-6-1-3-1` live over the faithful `\UN`
`UNFlexibleFamily` incarnations `unUnivNormFamily` / `unResidualFamily`.  These
incarnations produce *definitionally equal* flexibility limits, transitions and
projections.  To keep the `rw`-driven comparison-square proofs type-correct under
`instances` transparency, we work throughout with the `FlexibleFamily`-typed
coefficient maps `univNormCoeffMap` / `flexibleFamilyResidualCoeffMap`
(definitionally the delivered `un*` maps, with the layer maps `univNormLayerMap` /
`residualLayerMap` retyped into the `residualRep` coordinates) and transfer the
final iso squares to the `un*` names by definitional equality.

The genuine layerwise content is:

* source side — the commuting square of `G/U`-representations
  `unNormImageRepHom ≫ inclusion(A'') = inclusion(A) ≫ fixedRepMap j`
  (`univNormLayerMap_comp_inclusion`);
* residual side — the analogous square
  `repIso.hom ≫ (unSurjColumn …).f ≫ inclusion(A) = inclusion(A'(U)) ≫ fixedRepMap i`
  (`residualLayerMap_comp_inclusion`), threaded through the residual layer iso
  `unSurjColumnResidualLayerRepIso`.

## Main results

* `flexibility_hom_comp_unFlexibilityLimitCoeffMap` — source-side (`A → A''`,
  `n ≤ -1`) coefficient-naturality of the flexibility iso.
* `flexibility_hom_comp_unFlexibilityLimitCoeffMapResidual` — residual-side
  (`A' → A`, target degree `n + 1 ≤ -1`) coefficient-naturality of the
  flexibility iso.

## Reuse

`flexibility` / `FlexibleFamily.flexibilityComparison` /
`FlexibleFamily.flexibilityLimitπ_comp_inclusion` (`TateLES.lean`,
`RestrictedDeflationTransition.lean`); `tateProfiniteMap` /
`tateProfiniteMap_comp_π` / `tateProfiniteπ` (`TateFunctor.lean`, `Tate.lean`);
`unNormImageRepHom_comm_transition` / `unSurjColumnResidualCoeff` /
`unSurjColumnResidualCoeff_comm_transition` / `unFlexibilityLimitCoeffMap`
(`UNFlexibilityLimitCoeffMap.lean`); `unNormImageRepHom` / `unSurjColumn`
(`UNSurjectivityColumn.lean`); `unSurjColumnResidualLayerRepIso` /
`unSurjColumnResidualLayerRepIso_hom_coe` (`UNSurjectivityColumnLayerIso.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

/-- The underlying linear map of the subrepresentation inclusion `Rep.subtype A W h` is
`W.subtype` (the unfolding point of `Rep.subtype`, which Mathlib gives no `simps` lemma). -/
private theorem rep_subtype_hom_toLinearMap {k G : Type*} [CommRing k] [Group G] {A : Rep k G}
    (W : Submodule k A) (h : ∀ g, W ≤ W.comap (A.ρ g)) :
    (Rep.subtype A W h).hom.toLinearMap = W.subtype :=
  rfl

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Joint monomorphy of the profinite Tate projections -/

omit [TotallyDisconnectedSpace G] in
/-- **Joint monomorphy of the profinite Tate limit projections** (`i ≤ 0`).  Two
morphisms into `tateProfinite A i` agreeing after every projection
`tateProfiniteπ A i hi U` are equal.  (Adapted from the zero-target special case
`tateProfinite_hom_ext_zero`, `ProfiniteCohomology/TateLES.lean`.) -/
private theorem tateProfinite_hom_ext {A : Rep k G} {Y : ModuleCat.{u} k} {i : ℤ}
    (hi : i ≤ 0) {f g : Y ⟶ tateProfinite A i}
    (h : ∀ U : OpenNormalSubgroup G,
      f ≫ tateProfiniteπ A i hi U = g ≫ tateProfiniteπ A i hi U) :
    f = g := by
  rw [← cancel_mono (eqToHom (tateProfinite_of_nonpos A i hi))]
  apply limit.hom_ext
  intro U
  rw [Category.assoc, Category.assoc,
    show eqToHom (tateProfinite_of_nonpos A i hi) ≫ limit.π (tateProfiniteDiagram A i hi) U
      = tateProfiniteπ A i hi U from rfl]
  exact h U

/-! ## Transporting a comparison-level square to the flexibility isos -/

/-- **From a comparison-level square to a flexibility-iso square.**  Given a
"comparison-level" naturality square `c ≫ flexibilityComparison(FB) =
flexibilityComparison(FA) ≫ t` for a coefficient map `c` on the flexibility limits
and a coefficient map `t` on the profinite Tate limits, transporting through the
flexibility isos (whose `.inv` is definitionally the comparison morphism) yields
the flexibility-iso square `(flexibility …).hom ≫ c = t ≫ (flexibility …).hom`. -/
private theorem flexibility_hom_square_of_comparison_square
    {A B : Rep k G} (hA : IsLevelCompact A) (FA : FlexibleFamily A)
    (hclA : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA.topology V.toOpenSubgroup) (SetLike.coe (FA.sub V)))
    (hB : IsLevelCompact B) (FB : FlexibleFamily B)
    (hclB : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hB.topology V.toOpenSubgroup) (SetLike.coe (FB.sub V)))
    {i : ℤ} (hi : i ≤ -1)
    (c : FA.flexibilityLimit i hi ⟶ FB.flexibilityLimit i hi)
    (t : tateProfinite A i ⟶ tateProfinite B i)
    (hsq : c ≫ FB.flexibilityComparison i hi
      = FA.flexibilityComparison i hi ≫ t) :
    (flexibility hA FA hclA hi).hom ≫ c = t ≫ (flexibility hB FB hclB hi).hom := by
  -- `(flexibility …).inv` is `flexibilityComparison` (`flexibility_inv`).
  have hAinv := flexibility_inv hA FA hclA hi
  have hBinv := flexibility_inv hB FB hclB hi
  calc (flexibility hA FA hclA hi).hom ≫ c
      = (flexibility hA FA hclA hi).hom ≫ c
          ≫ (flexibility hB FB hclB hi).inv ≫ (flexibility hB FB hclB hi).hom := by
        rw [Iso.inv_hom_id, Category.comp_id]
    _ = (flexibility hA FA hclA hi).hom
          ≫ (c ≫ FB.flexibilityComparison i hi) ≫ (flexibility hB FB hclB hi).hom := by
        rw [hBinv]; simp only [Category.assoc]
    _ = (flexibility hA FA hclA hi).hom
          ≫ (FA.flexibilityComparison i hi ≫ t) ≫ (flexibility hB FB hclB hi).hom := by
        rw [hsq]
    _ = (flexibility hA FA hclA hi).hom ≫ (flexibility hA FA hclA hi).inv
          ≫ t ≫ (flexibility hB FB hclB hi).hom := by
        rw [hAinv]; simp only [Category.assoc]
    _ = t ≫ (flexibility hB FB hclB hi).hom := by
        rw [Iso.hom_inv_id_assoc]

/-! ## Source side (`A → A''`), degree `n ≤ -1` -/

/-- **Source-side layer coefficient map**, `N_U(j) = unNormImageRepHom`, retyped
into the `univNormFamily` `residualRep` coordinates so that composites with the
`univNormFamily` projections/inclusions are type-correct under `rw`.
Definitionally `unNormImageRepHom A A'' j U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)` in `univNormFamily` coordinates)
@[implicit_reducible]
noncomputable def univNormLayerMap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    (univNormFamily A).residualRep U ⟶ (univNormFamily A'').residualRep U :=
  unNormImageRepHom A A'' j U

omit [TotallyDisconnectedSpace G] in
/-- **Underlying value of `univNormLayerMap`**: on `A^U`-values it is the layer coefficient
map `fixedRepMap A A'' j U` (the unfolding point of `univNormLayerMap`, i.e.
`unNormImageMap_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)` on underlying values)
theorem univNormLayerMap_hom_coe (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (v : (univNormFamily A).residualRep U) :
    ((univNormLayerMap A A'' j U).hom.toLinearMap v).val
      = (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap v.val :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Source-side layer commuting square of `G/U`-representations.**  `N_U(j)`
followed by the inclusion `\UN_U(A'') ⊆ (A'')^U` equals the inclusion
`\UN_U(A) ⊆ A^U` followed by the layer coefficient map `fixedRepMap A A'' j U`.
On underlying values both send `v ↦ j.hom v`. -/
-- blueprint.tex cf:tate-les-lc(i) (layer square: `N_U(j) ≫ incl(A'') = incl(A) ≫ fixedRepMap j`)
theorem univNormLayerMap_comp_inclusion (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    univNormLayerMap A A'' j U ≫ (univNormFamily A'').inclusion U
      = (univNormFamily A).inclusion U ≫ fixedRepMap A A'' j U.toSubgroup := by
  apply Rep.hom_ext
  ext v
  simp only [FlexibleFamily.inclusion, Rep.hom_comp, IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply]
  rw [rep_subtype_hom_toLinearMap, rep_subtype_hom_toLinearMap, Submodule.subtype_apply,
    Submodule.subtype_apply, univNormLayerMap_hom_coe]

/-- **Source-side coefficient map on the flexibility limits, in `FlexibleFamily`
(`univNormFamily`) coordinates.**  Definitionally equal to the delivered
`unFlexibilityLimitCoeffMap` (`class-formations-6-1-3-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (source-side coefficient map, univNormFamily coordinates)
noncomputable def univNormCoeffMap (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    (univNormFamily A).flexibilityLimit n hn ⟶ (univNormFamily A'').flexibilityLimit n hn :=
  limMap
    { app := fun U => (tateCohomologyFunctor n).map (univNormLayerMap A A'' j U)
      naturality := fun {_V _U} f => unNormImageRepHom_comm_transition A A'' j (leOfHom f) n hn }

omit [TotallyDisconnectedSpace G] in
/-- `univNormCoeffMap` is definitionally the delivered source-side coefficient map
`unFlexibilityLimitCoeffMap` (`class-formations-6-1-3-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (identification with the delivered coefficient map)
theorem univNormCoeffMap_eq (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    univNormCoeffMap A A'' j n hn = unFlexibilityLimitCoeffMap A A'' j n hn :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Projection compatibility of `univNormCoeffMap`** (`limMap_π`). -/
-- blueprint.tex cf:tate-les-lc(i) (projection compatibility, univNormFamily coordinates)
theorem univNormCoeffMap_π (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1)
    (U : OpenNormalSubgroup G) :
    univNormCoeffMap A A'' j n hn ≫ (univNormFamily A'').flexibilityLimitπ n hn U
      = (univNormFamily A).flexibilityLimitπ n hn U
        ≫ (tateCohomologyFunctor n).map (univNormLayerMap A A'' j U) :=
  limMap_π _ U

omit [TotallyDisconnectedSpace G] in
/-- **Source-side comparison-level naturality square.**  `univNormCoeffMap`
followed by the flexibility comparison `flexibilityComparison(A'')` equals
`flexibilityComparison(A)` followed by the profinite-Tate coefficient map
`tateProfiniteMap A A'' j n`.  Proved by joint monomorphy of the projections
`tateProfiniteπ A'' n U`. -/
-- blueprint.tex cf:tate-les-lc(i) (comparison-level coefficient-naturality, source side)
theorem univNormCoeffMap_comp_flexibilityComparison (A A'' : Rep k G)
    (j : A ⟶ A'') (n : ℤ) (hn : n ≤ -1) :
    univNormCoeffMap A A'' j n hn ≫ (univNormFamily A'').flexibilityComparison n hn
      = (univNormFamily A).flexibilityComparison n hn ≫ tateProfiniteMap A A'' j n := by
  have hle : n ≤ 0 := by omega
  apply tateProfinite_hom_ext hle
  intro U
  -- the combined layer identity, at the level of single functorial images
  have hcomb : (tateCohomologyFunctor n).map (univNormLayerMap A A'' j U)
        ≫ (tateCohomologyFunctor n).map ((univNormFamily A'').inclusion U)
      = (tateCohomologyFunctor n).map ((univNormFamily A).inclusion U)
        ≫ (_root_.tateCohomologyFunctor n).map (fixedRepMap A A'' j U.toSubgroup) := by
    rw [← Functor.map_comp, univNormLayerMap_comp_inclusion, Functor.map_comp]
  rw [Category.assoc, Category.assoc, tateProfiniteMap_comp_π A A'' j n hle U]
  rw [show (univNormFamily A'').flexibilityComparison n hn ≫ tateProfiniteπ A'' n hle U
        = (univNormFamily A'').flexibilityLimitπ n hn U
          ≫ (tateCohomologyFunctor n).map ((univNormFamily A'').inclusion U)
      from ((univNormFamily A'').flexibilityLimitπ_comp_inclusion n hn U).symm]
  rw [← Category.assoc ((univNormFamily A).flexibilityComparison n hn),
    show (univNormFamily A).flexibilityComparison n hn ≫ tateProfiniteπ A n hle U
        = (univNormFamily A).flexibilityLimitπ n hn U
          ≫ (tateCohomologyFunctor n).map ((univNormFamily A).inclusion U)
      from ((univNormFamily A).flexibilityLimitπ_comp_inclusion n hn U).symm]
  rw [← Category.assoc, univNormCoeffMap_π A A'' j n hn U,
    Category.assoc, Category.assoc, hcomb]

/-- **Source-side coefficient-naturality of the flexibility isomorphism**
(blueprint `\label{cf:flexibility}` / `cf:tate-les-lc`(i)).  For `j : A ⟶ A''` and
`n ≤ -1`, the flexibility iso intertwines the profinite-Tate coefficient map
`tateProfiniteMap A A'' j n` with the flexibility-limit coefficient map
`unFlexibilityLimitCoeffMap A A'' j n hn`:

  `(flexibility hA (univNormFamily A) … n).hom ≫ unFlexibilityLimitCoeffMap A A'' j n hn`
    `= tateProfiniteMap A A'' j n ≫ (flexibility hA'' (univNormFamily A'') … n).hom`. -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient-naturality of the flexibility iso, source side)
theorem flexibility_hom_comp_unFlexibilityLimitCoeffMap (A A'' : Rep k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'') (n : ℤ) (hn : n ≤ -1) :
    (flexibility hA (univNormFamily A)
          (fun V => layerUniversalNorms_isClosed hA V) hn).hom
        ≫ unFlexibilityLimitCoeffMap A A'' j n hn
      = tateProfiniteMap A A'' j n
        ≫ (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom :=
  flexibility_hom_square_of_comparison_square hA (univNormFamily A)
    (fun V => layerUniversalNorms_isClosed hA V) hA'' (univNormFamily A'')
    (fun V => layerUniversalNorms_isClosed hA'' V) hn
    (univNormCoeffMap A A'' j n hn) (tateProfiniteMap A A'' j n)
    (univNormCoeffMap_comp_flexibilityComparison A A'' j n hn)

/-! ## Residual side (`A' → A`), target degree `n + 1 ≤ -1` -/

/-- **Residual-side layer coefficient map**, `repIso.hom ≫ (unSurjColumn …).f`,
retyped into the `residualRep` coordinates so that composites with the
`univNormFamily A` inclusion are type-correct under `rw`.  Definitionally the
residual layer iso `repIso.hom` followed by the inclusion `A'(U) ↪ \UN_U(A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer map in FlexibleFamily coordinates)
@[implicit_reducible]
noncomputable def residualLayerMap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    (flexibleFamilyResidual A' A A'' i j hij hexact hmono).residualRep U ⟶
      (univNormFamily A).residualRep U :=
  (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
    ≫ (unSurjColumn A A'' j U).f

omit [TotallyDisconnectedSpace G] in
/-- **Underlying value of `residualLayerMap`**: it sends `v ∈ A'(U) ⊆ (A')^U` to the element
`i(v) ∈ \UN_U(A) ⊆ A^U`, whose `A^U`-value is `(fixedRepMap i).hom v` (the unfolding point of
`residualLayerMap`, via `unSurjColumnResidualLayerRepIso_hom_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer map on underlying values)
theorem residualLayerMap_hom_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G)
    (v : (flexibleFamilyResidual A' A A'' i j hij hexact hmono).residualRep U) :
    ((residualLayerMap A' A A'' i j hij hexact hmono U).hom.toLinearMap v).val
      = (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap v.val :=
  unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono U v

omit [TotallyDisconnectedSpace G] in
/-- **Residual-side layer commuting square of `G/U`-representations.**  The
residual layer iso followed by `A'(U) ↪ \UN_U(A)` and the inclusion
`\UN_U(A) ⊆ A^U` equals the inclusion `A'(U) ⊆ (A')^U` followed by the layer
coefficient map `fixedRepMap A' A i U`.  On underlying values both send
`v ↦ i.hom v` (`unSurjColumnResidualLayerRepIso_hom_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer square)
theorem residualLayerMap_comp_inclusion (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    residualLayerMap A' A A'' i j hij hexact hmono U ≫ (univNormFamily A).inclusion U
      = (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U
        ≫ fixedRepMap A' A i U.toSubgroup := by
  apply Rep.hom_ext
  ext v
  simp only [FlexibleFamily.inclusion, Rep.hom_comp, IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply]
  rw [rep_subtype_hom_toLinearMap, rep_subtype_hom_toLinearMap, Submodule.subtype_apply,
    Submodule.subtype_apply]
  rw [residualLayerMap_hom_coe]

omit [TotallyDisconnectedSpace G] in
/-- **`unSurjColumnResidualCoeff` as the functorial image of `residualLayerMap`.**
The `.inv` of the Tate-level `unSurjColumnResidualLayerIso` (which is
`mapIso repIso.symm`) is `map repIso.hom`; combining with `map (unSurjColumn …).f`
gives `map (repIso.hom ≫ (unSurjColumn …).f) = map (residualLayerMap …)`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer coefficient map as one functorial image)
theorem unSurjColumnResidualCoeff_eq_map (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : ℤ) :
    unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m
      = (tateCohomologyFunctor m).map
          (residualLayerMap A' A A'' i j hij hexact hmono U) := by
  rw [unSurjColumnResidualCoeff, unSurjColumnResidualLayerIso, Functor.mapIso_inv, Iso.symm_inv]
  exact (Functor.map_comp _ _ _).symm

/-- **Residual-side layer coefficient map at Tate level**, `unSurjColumnResidualCoeff`
retyped into the `univNormFamily A` `residualRep` coordinates so that composites
with the `univNormFamily A` inclusion are type-correct under `rw`.  Definitionally
`unSurjColumnResidualCoeff …`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual Tate layer map in FlexibleFamily coordinates)
@[implicit_reducible]
noncomputable def residualLayerTateMap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : ℤ) :
    (tateCohomologyFunctor m).obj
        ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).residualRep U) ⟶
      (tateCohomologyFunctor m).obj ((univNormFamily A).residualRep U) :=
  unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m

/-- **Residual-side coefficient map on the flexibility limits, in `FlexibleFamily`
coordinates.**  Definitionally equal to the delivered
`unFlexibilityLimitCoeffMapResidual` (`class-formations-6-1-3-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual-side coefficient map, FlexibleFamily coordinates)
noncomputable def flexibleFamilyResidualCoeffMap (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) :
    (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimit m hm ⟶
      (univNormFamily A).flexibilityLimit m hm :=
  limMap
    { app := fun U => residualLayerTateMap A' A A'' i j hij hexact hmono U m
      naturality := fun {_V _U} f =>
        unSurjColumnResidualCoeff_comm_transition A' A A'' i j hij hexact hmono
          (leOfHom f) m hm }

omit [TotallyDisconnectedSpace G] in
/-- `flexibleFamilyResidualCoeffMap` is definitionally the delivered residual-side
coefficient map `unFlexibilityLimitCoeffMapResidual` (`class-formations-6-1-3-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (identification with the delivered residual coefficient map)
theorem flexibleFamilyResidualCoeffMap_eq (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) :
    flexibleFamilyResidualCoeffMap A' A A'' i j hij hexact hmono m hm
      = unFlexibilityLimitCoeffMapResidual A' A A'' i j hij hexact hmono m hm :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Projection compatibility of `flexibleFamilyResidualCoeffMap`** (`limMap_π`). -/
-- blueprint.tex cf:tate-les-lc(i) (projection compatibility, residual FlexibleFamily coordinates)
theorem flexibleFamilyResidualCoeffMap_π (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) (U : OpenNormalSubgroup G) :
    flexibleFamilyResidualCoeffMap A' A A'' i j hij hexact hmono m hm
        ≫ (univNormFamily A).flexibilityLimitπ m hm U
      = (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimitπ m hm U
        ≫ residualLayerTateMap A' A A'' i j hij hexact hmono U m :=
  limMap_π _ U

omit [TotallyDisconnectedSpace G] in
/-- **Residual-side comparison-level naturality square.**
`flexibleFamilyResidualCoeffMap` followed by `flexibilityComparison(A)` equals the
flexibility comparison of `flexibleFamilyResidual` followed by
`tateProfiniteMap A' A i (n+1)`. -/
-- blueprint.tex cf:tate-les-lc(i) (comparison-level coefficient-naturality, residual side)
theorem flexibleFamilyResidualCoeffMap_comp_flexibilityComparison (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m : ℤ) (hm : m ≤ -1) :
    flexibleFamilyResidualCoeffMap A' A A'' i j hij hexact hmono m hm
        ≫ (univNormFamily A).flexibilityComparison m hm
      = (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityComparison m hm
        ≫ tateProfiniteMap A' A i m := by
  have hle : m ≤ 0 := by omega
  apply tateProfinite_hom_ext hle
  intro U
  have hcomb : residualLayerTateMap A' A A'' i j hij hexact hmono U m
        ≫ (tateCohomologyFunctor m).map ((univNormFamily A).inclusion U)
      = (tateCohomologyFunctor m).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U)
        ≫ (_root_.tateCohomologyFunctor m).map (fixedRepMap A' A i U.toSubgroup) := by
    rw [show residualLayerTateMap A' A A'' i j hij hexact hmono U m
          = (tateCohomologyFunctor m).map
              (residualLayerMap A' A A'' i j hij hexact hmono U)
        from unSurjColumnResidualCoeff_eq_map A' A A'' i j hij hexact hmono U m,
      ← Functor.map_comp, residualLayerMap_comp_inclusion, Functor.map_comp]
  rw [Category.assoc, Category.assoc, tateProfiniteMap_comp_π A' A i m hle U]
  rw [show (univNormFamily A).flexibilityComparison m hm ≫ tateProfiniteπ A m hle U
        = (univNormFamily A).flexibilityLimitπ m hm U
          ≫ (tateCohomologyFunctor m).map ((univNormFamily A).inclusion U)
      from ((univNormFamily A).flexibilityLimitπ_comp_inclusion m hm U).symm]
  rw [← Category.assoc
        ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityComparison m hm),
    show (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityComparison m hm
          ≫ tateProfiniteπ A' m hle U
        = (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimitπ m hm U
          ≫ (tateCohomologyFunctor m).map
              ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion U)
      from ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimitπ_comp_inclusion
        m hm U).symm]
  rw [← Category.assoc, flexibleFamilyResidualCoeffMap_π A' A A'' i j hij hexact hmono m hm U,
    Category.assoc, Category.assoc, hcomb]

/-- **Residual-side coefficient-naturality of the flexibility isomorphism**
(blueprint `\label{cf:flexibility}` / `cf:tate-les-lc`(i)).  For `i : A' ⟶ A` and
target degree `n + 1 ≤ -1`, the flexibility iso intertwines the profinite-Tate
coefficient map `tateProfiniteMap A' A i (n+1)` with the residual flexibility-limit
coefficient map `unFlexibilityLimitCoeffMapResidual`.  The closedness certificate
`hcl'` for the residual family is taken as a hypothesis (matching the
flexibility-iso signature); the statement holds for any such certificate. -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient-naturality of the flexibility iso, residual side)
theorem flexibility_hom_comp_unFlexibilityLimitCoeffMapResidual (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hcl' : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA'.topology V.toOpenSubgroup)
        (SetLike.coe ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).sub V)))
    (m : ℤ) (hm : m ≤ -1) :
    (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hcl' hm).hom
        ≫ unFlexibilityLimitCoeffMapResidual A' A A'' i j hij hexact hmono m hm
      = tateProfiniteMap A' A i m
        ≫ (flexibility hA (univNormFamily A)
            (fun V => layerUniversalNorms_isClosed hA V) hm).hom :=
  flexibility_hom_square_of_comparison_square hA'
    (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hcl' hA (univNormFamily A)
    (fun V => layerUniversalNorms_isClosed hA V) hm
    (flexibleFamilyResidualCoeffMap A' A A'' i j hij hexact hmono m hm)
    (tateProfiniteMap A' A i m)
    (flexibleFamilyResidualCoeffMap_comp_flexibilityComparison A' A A'' i j hij
      hexact hmono m hm)

end ClassFieldTheory
