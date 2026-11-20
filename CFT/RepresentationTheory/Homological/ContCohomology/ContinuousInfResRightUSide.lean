/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram


/-!
# Part 7: the RHS invariants functor of the term-wise layer inf–res iso (↥U-side)

This helper module builds the **right-hand-side functor** targeted by the
term-wise natural isomorphism of the parent task
`triviality-2-3-1-1-1-3-1-1-1-2-3-1`, namely
`Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` assembled from the **ordinary ↥U-side layer
cohomology** `groupCohomology (Rep.res ((layerHom ↑U V).range).subtype (A^V)) n`
(the forgotten value of the plain ↥U-side system `uSideLayerSystem A ↑U n`
through `finiteGroupCohomologyIso`), with transition maps the
conjugation-invariants restrictions of the ordinary layer inflation
`layerRangeInflMap A ↑U h n`.

This is the ↥U-side twin of the abstract right-term functor `layerInfResRight`
(`ContinuousInfResDiagram.lean`): the only difference is the encoding of the
layer subgroup `U/V ⊴ G ⧸ V`, which here is `(layerHom ↑U V).range` (the image of
`↥U` in `G ⧸ V`) rather than `layerImgQuot U V = Subgroup.map (mk' V) ↑U`.  These
two subgroups are equal (child `-3-1-2`); this module only needs that
`(layerHom ↑U V).range` is normal in `G ⧸ V`, proved as
`layerHom_range_normal` here.

## Main definitions

* `ContinuousCohomology.layerRangeInflMap_maps_invariants` — the
  conjugation-invariance of the ordinary layer inflation `layerRangeInflMap`
  (analogue of `layerInfResRawInfl_maps_invariants`), the genuine mathematical
  content of this node; it is discharged here (no `sorry`).
* `ContinuousCohomology.uSideLayerInvariantsRightMap` — the invariants-restricted
  transition maps, with identity/composition laws.
* `ContinuousCohomology.uSideLayerInvariantsSystem A U n` — the RHS functor
  `V ↦ Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` on `LayerInfResIndexCat U`.
-/

@[expose] public section

open CategoryTheory Rep

namespace ContinuousCohomology

universe u

section RightUSide

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Normality of the ↥U-side layer subgroup** `(layerHom ↑U V).range ⊴ G ⧸ V`.
The range of `layerHom ↑U V` is the image `Subgroup.map (mk' V) ↑U` of the normal
subgroup `↥U ⊴ G` under the surjection `mk' V : G ↠ G ⧸ V`, hence normal.  This is
what makes the `(G/V)/(U/V)`-conjugation invariants
(`conjQuotientRepresentation … ((layerHom ↑U V).range) n`) well-formed. -/
-- blueprint.tex triviality:sylow (2) — the layer subgroup U/V is normal in G/V
theorem layerHom_range_normal (U V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    ((layerHom (↑U : Subgroup G) V).range).Normal := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have hrange : (layerHom (↑U : Subgroup G) V).range
      = Subgroup.map (QuotientGroup.mk' (V : Subgroup G)) (U : Subgroup G) := by
    ext q
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : G), x.property, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  rw [hrange]
  exact U.isNormal'.map (QuotientGroup.mk' (V : Subgroup G))
    (QuotientGroup.mk'_surjective (V : Subgroup G))

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Change-of-group naturality of the ordinary layer inflation under conjugation**
(↥U-side analogue of `layerInfResRawInfl_conjEndo_naturality`): the layer
inflation `layerRangeInflMap A ↑U h n` intertwines the `(G/V)/(U/V)`- and
`(G/V')/(U/V')`-conjugation endomorphisms along the tower projection
`quotQuotMap h : G ⧸ V' → G ⧸ V`. -/
-- blueprint.tex triviality:sylow (2) — conj-naturality of the layer inflation
theorem layerRangeInflMap_conjEndo_naturality {V' V : OpenNormalSubgroup G}
    (h : (V' : Subgroup G) ≤ (V : Subgroup G)) (σ' : G ⧸ (V' : Subgroup G)) (n : ℕ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (V' : Subgroup G).Normal := V'.isNormal'
    haveI := layerHom_range_normal U V
    haveI := layerHom_range_normal U V'
    layerRangeInflMap A (↑U : Subgroup G) h n ≫
        TateCohomology.conjEndo (Rep.quotientToInvariants A (V' : Subgroup G))
          ((layerHom (↑U : Subgroup G) V').range) σ' n
      = TateCohomology.conjEndo (Rep.quotientToInvariants A (V : Subgroup G))
            ((layerHom (↑U : Subgroup G) V).range)
            (QuotientGroup.map _ _ (MonoidHom.id G) h σ') n
          ≫ layerRangeInflMap A (↑U : Subgroup G) h n := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (V' : Subgroup G).Normal := V'.isNormal'
  have := layerHom_range_normal U V
  have := layerHom_range_normal U V'
  induction σ' using QuotientGroup.induction_on with
  | _ g =>
  rw [TateCohomology.conjEndo, TateCohomology.conjEndo, layerRangeInflMap,
    ← TateCohomology.map_inclusion_eqToHom
        (TateCohomology.conjSubgroup_eq_self ((layerHom (↑U : Subgroup G) V').range)
          (g : G ⧸ (V' : Subgroup G))).symm (Rep.quotientToInvariants A (V' : Subgroup G)) n,
    ← TateCohomology.map_inclusion_eqToHom
        (TateCohomology.conjSubgroup_eq_self ((layerHom (↑U : Subgroup G) V).range)
          (QuotientGroup.map _ _ (MonoidHom.id G) h (g : G ⧸ (V' : Subgroup G)))).symm
        (Rep.quotientToInvariants A (V : Subgroup G)) n]
  change groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n
      = (groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n) ≫ groupCohomology.map _ _ n
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext τ
    simp only [MonoidHom.comp_apply, layerRangeMap_coe,
      TateCohomology.coe_conjHom_apply, Subgroup.coe_inclusion]
    simp only [map_mul, map_inv]
  · ext x
    rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Invariance content of the ordinary layer inflation** (↥U-side analogue of
`layerInfResRawInfl_maps_invariants`): `layerRangeInflMap A ↑U h n` carries the
`(G/V)/(U/V)`-conjugation invariants into the `(G/V')/(U/V')`-conjugation
invariants.  Reduced to `layerRangeInflMap_conjEndo_naturality` exactly as the
abstract version. -/
-- blueprint.tex triviality:sylow (2) — layer inflation preserves the invariants term
theorem layerRangeInflMap_maps_invariants {V' V : OpenNormalSubgroup G}
    (h : (V' : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (V' : Subgroup G).Normal := V'.isNormal'
    haveI := layerHom_range_normal U V
    haveI := layerHom_range_normal U V'
    ∀ x ∈ (TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V : Subgroup G))
        ((layerHom (↑U : Subgroup G) V).range) n).invariants,
      (layerRangeInflMap A (↑U : Subgroup G) h n).hom x ∈
        (TateCohomology.conjQuotientRepresentation (Rep.quotientToInvariants A (V' : Subgroup G))
          ((layerHom (↑U : Subgroup G) V').range) n).invariants := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (V' : Subgroup G).Normal := V'.isNormal'
  have := layerHom_range_normal U V
  have := layerHom_range_normal U V'
  intro x hx
  rw [Representation.mem_invariants]
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ' =>
    rw [TateCohomology.conjQuotientRepresentation_mk]
    have hnat := congrArg (fun m => m.hom x)
      (layerRangeInflMap_conjEndo_naturality A U h σ' n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    have hx' := (Representation.mem_invariants _ _).1 hx
      ((QuotientGroup.map _ _ (MonoidHom.id G) h (σ' : G ⧸ (V' : Subgroup G))) :
        G ⧸ (V : Subgroup G))
    rw [TateCohomology.conjQuotientRepresentation_mk] at hx'
    rw [hx']

variable (n : ℕ)

/-- The **object value** of the RHS functor at a layer `V ≤ U`:
`Hⁿ(U/V, A^V)^{(G/V)/(U/V)}`, the `(G/V)/(U/V)`-conjugation invariants of the
ordinary ↥U-side layer cohomology `Hⁿ((layerHom ↑U V).range, A^V)`. -/
-- blueprint.tex triviality:sylow (2) — RHS object value Hⁿ(U/V,A^V)^{(G/V)/(U/V)}
@[implicit_reducible]
noncomputable def uSideLayerInvariantsObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  ModuleCat.of k
    (TateCohomology.conjQuotientRepresentation
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants

/-- **The transition morphism of the RHS functor**
`Hⁿ(U/V, A^V)^{(G/V)/(U/V)} ⟶ Hⁿ(U/V', A^{V'})^{(G/V')/(U/V')}` for
`V' ≤ V ≤ U`: the restriction of the ordinary layer inflation
`layerRangeInflMap A ↑U h n` to the conjugation-invariants submodules
(invariance witnessed by `layerRangeInflMap_maps_invariants`), following the
same template as `layerInfResRightMap`. -/
-- blueprint.tex triviality:sylow (2) — RHS transition map
@[implicit_reducible]
noncomputable def uSideLayerInvariantsRightMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    uSideLayerInvariantsObj A U n V ⟶ uSideLayerInvariantsObj A U n V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  haveI := layerHom_range_normal U V'.obj.unop
  ModuleCat.ofHom
    ((layerRangeInflMap A (↑U : Subgroup G) h n).hom.restrict
      (layerRangeInflMap_maps_invariants A U (V' := V'.obj.unop) (V := V.obj.unop) h n))

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The RHS transition map on an invariant class is `layerRangeInflMap` on its underlying
class. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsRightMap_apply_coe {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (x : uSideLayerInvariantsObj A U n V) :
    ((uSideLayerInvariantsRightMap A U n h) x).val
      = (layerRangeInflMap A (↑U : Subgroup G) h n).hom x.val := by
  simp only [uSideLayerInvariantsRightMap, ModuleCat.hom_ofHom]
  exact LinearMap.coe_restrict_apply _ x

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- Identity law for the RHS transition map. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsRightMap_refl {V : LayerInfResIndexCat U} :
    uSideLayerInvariantsRightMap A U n (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (layerRangeInflMap A (↑U : Subgroup G) (le_refl (V.obj.unop : Subgroup G)) n).hom x.val
      = x.val
  rw [layerRangeInflMap_refl]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- Composition law for the RHS transition map (transitivity for `W ≤ V' ≤ V`). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsRightMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    uSideLayerInvariantsRightMap A U n h₁ ≫ uSideLayerInvariantsRightMap A U n h₂
      = uSideLayerInvariantsRightMap A U n (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (layerRangeInflMap A (↑U : Subgroup G) h₂ n).hom
      ((layerRangeInflMap A (↑U : Subgroup G) h₁ n).hom x.val)
      = (layerRangeInflMap A (↑U : Subgroup G) (h₂.trans h₁) n).hom x.val
  have hraw := congrArg (fun m => (ModuleCat.Hom.hom m) x.val)
    (layerRangeInflMap_comp A (↑U : Subgroup G) h₁ h₂ n)
  exact hraw

/-- **The RHS functor** `V ↦ Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` on `LayerInfResIndexCat U`,
built from the ordinary ↥U-side layer cohomology `Hⁿ((layerHom ↑U V).range, A^V)`
with the conjugation-invariants restrictions of `layerRangeInflMap` as transition
maps.  This is the target of the parent task's term-wise natural iso; it mirrors
the abstract `layerInfResRight` with the `(layerHom ↑U V).range` encoding of the
layer subgroup `U/V`. -/
-- blueprint.tex triviality:sylow (2) — the ↥U-side invariants RHS functor
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal with `obj` the known
-- `uSideLayerInvariantsObj` and `map` the known `uSideLayerInvariantsRightMap` (laws are proofs).
@[implicit_reducible]
noncomputable def uSideLayerInvariantsSystem : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := uSideLayerInvariantsObj A U n V
  map {P Q} f := uSideLayerInvariantsRightMap A U n
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := uSideLayerInvariantsRightMap_refl A U n
  map_comp _ _ := (uSideLayerInvariantsRightMap_comp A U n _ _).symm

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
@[simp]
theorem uSideLayerInvariantsSystem_obj (V : LayerInfResIndexCat U) :
    (uSideLayerInvariantsSystem A U n).obj V = uSideLayerInvariantsObj A U n V :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- The transition map of `uSideLayerInvariantsSystem` is `uSideLayerInvariantsRightMap`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsSystem_map {P Q : LayerInfResIndexCat U} (f : P ⟶ Q) :
    (uSideLayerInvariantsSystem A U n).map f = uSideLayerInvariantsRightMap A U n
      (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
        fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx) :=
  rfl

/-! ### Per-layer object isomorphism `layerInfResRightObj ≅ uSideLayerInvariantsObj`

The abstract right term `layerInfResRightObj A n U V` and the ↥U-side value
`uSideLayerInvariantsObj A U n V` are both the conjugation-invariants of
`conjQuotientRepresentation (Rep.quotientToInvariants A V) · n`; they differ *only* in the
encoding of the layer subgroup `U/V ⊴ G ⧸ V`, which is `layerImgQuot U V`
(abstract side) versus `(layerHom ↑U V).range` (↥U side).  These two subgroups
are equal (`layerHom_range_eq_layerImgQuot`), so the two objects are equal and the
iso is `eqToIso`.
-/

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The two encodings of the layer subgroup `U/V ⊴ G ⧸ V` agree.**  The range of
`layerHom ↑U V` (image of `↥U` in `G ⧸ V`) equals
`layerImgQuot U V = Subgroup.map (mk' V) ↑U`.  Both are the image of `U` under the
quotient surjection `mk' V : G ↠ G ⧸ V`. -/
-- blueprint.tex triviality:sylow (2) — the ↥U-side and abstract encodings of U/V coincide
theorem layerHom_range_eq_layerImgQuot (V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    (layerHom (↑U : Subgroup G) V).range = layerImgQuot U (V : Subgroup G) := by
  have : (V : Subgroup G).Normal := V.isNormal'
  ext q
  simp only [MonoidHom.mem_range, layerImgQuot, Subgroup.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : G), x.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Congruence of the conjugation-invariants object along a subgroup equality.**
If two normal subgroups `S = S'` of an ambient group `W` coincide, the
invariants-of-cohomology objects `Hⁿ(S, B)^{W/S}` and `Hⁿ(S', B)^{W/S'}` are
definitionally equal after substitution (the normality instances are
proof-irrelevant).  This is the object-level transport used to reconcile the two
encodings of the layer subgroup. -/
-- blueprint.tex triviality:sylow (2) — object transport along subgroup equality
theorem conjQuotInvariantsObj_of_eq {W : Type u} [Group W] (B : Rep.{u, u, u} k W)
    {S S' : Subgroup W} [S.Normal] [S'.Normal] (h : S = S') (m : ℕ) :
    ModuleCat.of k (TateCohomology.conjQuotientRepresentation B S m).invariants
      = ModuleCat.of k (TateCohomology.conjQuotientRepresentation B S' m).invariants := by
  subst h; rfl

/-- **The per-layer object isomorphism** reconciling the abstract right term
`layerInfResRightObj A n U V = Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` (with `U/V` encoded as
`layerImgQuot U V`) and the ↥U-side value `uSideLayerInvariantsObj A U n V`
(with `U/V` encoded as `(layerHom ↑U V).range`).  Since the two encodings of the
layer subgroup agree (`layerHom_range_eq_layerImgQuot`) and the coefficient
(`Rep.quotientToInvariants A V`), the conjugation action, and `.invariants` all match, the two
objects are equal; the iso is `eqToIso`.  This is the object-level component of
the parent task's term-wise natural iso (naturality is deferred to child `-3`). -/
-- blueprint.tex triviality:sylow (2) — per-layer object iso layerInfResRightObj ≅ uSide value
@[implicit_reducible]
noncomputable def layerInfResRightObjIso (V : LayerInfResIndexCat U) :
    layerInfResRightObj A n U V ≅ uSideLayerInvariantsObj A U n V :=
  eqToIso (by
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    have := layerHom_range_normal U V.obj.unop
    unfold layerInfResRightObj uSideLayerInvariantsObj
    exact conjQuotInvariantsObj_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)

/-! ### Naturality and assembly into the term-wise natural iso

The per-layer object isos `layerInfResRightObjIso` are natural in `V`: the two
transition maps `layerInfResRightMap` (invariants restriction of the abstract
raw layer inflation `layerInfResRawInfl`) and `uSideLayerInvariantsRightMap`
(invariants restriction of the ordinary ↥U-side layer inflation
`layerRangeInflMap`) are intertwined by the object isos.  On the underlying
cohomology this reduces to the **raw** commuting square
`layerInfResRawInfl ≫ (transport) = (transport) ≫ layerRangeInflMap`, i.e. that
the two raw inflation maps agree once the subgroup equality
`(layerHom ↑U V).range = layerImgQuot U V` is used — both are the same ordinary
`groupCohomology.map` (`layerRangeMap`/`layerInfResRangeMap` share the underlying
`quotQuotMap ∘ subtype`, and `domCoeffIncl`/`layerInfResCoeffIncl` share the
underlying fixed-submodule inclusion).  That raw agreement is the sole remaining
mathematical content, isolated as `layerRangeInflMap_eq_infResRaw_sq` and owned by
child `-3-1-3-1`; everything else (the invariants/`eqToHom` bookkeeping and the
`NatIso.ofComponents` assembly) is discharged here. -/

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Transport of ordinary group cohomology along an equality of (restricted)
coefficient subgroups. -/
-- blueprint.tex triviality:sylow (2) — cohomology transport along subgroup equality
theorem grpCohRes_of_eq {W : Type u} [Group W] (B : Rep.{u, u, u} k W)
    {S S' : Subgroup W} (h : S = S') (m : ℕ) :
    groupCohomology (Rep.res S.subtype B) m = groupCohomology (Rep.res S'.subtype B) m := by
  subst h; rfl

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The underlying value of the object-iso transport `eqToHom
(conjQuotInvariantsObj_of_eq …)` on an invariants element is the cohomology
transport `eqToHom (grpCohRes_of_eq …)` on its representative. -/
-- blueprint.tex triviality:sylow (2) — eqToHom on invariants acts by cohomology transport
theorem eqToHom_conjQuotInvariants_val {W : Type u} [Group W] (B : Rep.{u, u, u} k W)
    {S S' : Subgroup W} [S.Normal] [S'.Normal] (h : S = S') (m : ℕ)
    (x : (TateCohomology.conjQuotientRepresentation B S m).invariants) :
    (((eqToHom (conjQuotInvariantsObj_of_eq B h m)).hom) x).val
      = ((eqToHom (grpCohRes_of_eq B h m)).hom) x.val := by
  subst h
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [TopologicalSpace k]
    [DiscreteTopology k] in
/-- The `hom` of the per-layer object iso is the cohomology-transport `eqToHom`
of the subgroup equality (proof-irrelevant repackaging of the `eqToIso`). -/
theorem layerInfResRightObjIso_hom (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (layerInfResRightObjIso A U n V).hom
      = eqToHom (conjQuotInvariantsObj_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [TopologicalSpace k] [DiscreteTopology k] in
/-- **Generic transport square for `groupCohomology.map` under subgroup equality.**
Two ordinary group-cohomology maps built from layer subgroups that are equal
(`e : T = S` in `G ⧸ V`, `e' : T' = S'` in `G ⧸ V'`) agree up to the cohomology
transports `eqToHom (grpCohRes_of_eq …)`, provided their underlying quotient-level
maps agree (`hf`, stated on the ambient quotient so it typechecks across the
subgroup equality) and their coefficient morphisms share an underlying linear map
(`hφ`).  Free subgroup variables make `subst` applicable, after which the square
collapses to `groupCohomology.map_congr`. -/
-- blueprint.tex triviality:sylow (2) — groupCohomology.map transports along subgroup equality
theorem grpCohMap_subgroup_square {V' V : Subgroup G} [V.Normal] [V'.Normal]
    {S T : Subgroup (G ⧸ V)} (e : T = S)
    {S' T' : Subgroup (G ⧸ V')} (e' : T' = S')
    (fT : T' →* T) (fS : S' →* S)
    (φT : Rep.res fT (Rep.res T.subtype (Rep.quotientToInvariants A V)) ⟶
      Rep.res T'.subtype (Rep.quotientToInvariants A V'))
    (φS : Rep.res fS (Rep.res S.subtype (Rep.quotientToInvariants A V)) ⟶
      Rep.res S'.subtype (Rep.quotientToInvariants A V'))
    (hf : ∀ (x : T') (x' : S'), ((x : G ⧸ V') = (x' : G ⧸ V')) →
      ((fT x : T) : G ⧸ V) = ((fS x' : S) : G ⧸ V))
    (hφ : φT.hom.toLinearMap = φS.hom.toLinearMap) :
    groupCohomology.map fT φT n ≫
        eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A V') e' n)
      = eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A V) e n) ≫
        groupCohomology.map fS φS n := by
  subst e
  subst e'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hfeq : fT = fS := by
    ext x
    exact hf x x rfl
  exact groupCohomology.map_congr hfeq hφ n

variable {V V' : LayerInfResIndexCat U}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [TopologicalSpace k]
    [DiscreteTopology k] in
/-- **Raw commuting square** (child `-3-1-3-1`): the abstract raw layer inflation
`layerInfResRawInfl A U h n` (over `layerImgQuot U V`) and the ordinary ↥U-side
layer inflation `layerRangeInflMap A ↑U h n` (over `(layerHom ↑U V).range`) agree
once the two encodings of `U/V ⊴ G ⧸ V` are identified.  Both are the same
ordinary `groupCohomology.map`: `layerRangeMap`/`layerInfResRangeMap` have the
same underlying `quotQuotMap ∘ subtype`, and `domCoeffIncl`/`layerInfResCoeffIncl`
the same underlying fixed-submodule inclusion `A^V ↪ A^{V'}`. -/
-- blueprint.tex triviality:sylow (2) — raw inflation maps agree under the subgroup identification
theorem layerRangeInflMap_eq_infResRaw_sq
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    (layerInfResRawInfl A U h n) ≫
        eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U V'.obj.unop).symm n)
      = eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) ≫
        (layerRangeInflMap A (↑U : Subgroup G) h n) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  have := layerHom_range_normal U V'.obj.unop
  exact grpCohMap_subgroup_square (A := A) (n := n)
    (V := V.obj.unop) (V' := V'.obj.unop)
    (T := layerImgQuot U V.obj.unop) (S := (layerHom (↑U : Subgroup G) V.obj.unop).range)
    (T' := layerImgQuot U V'.obj.unop) (S' := (layerHom (↑U : Subgroup G) V'.obj.unop).range)
    (e := (layerHom_range_eq_layerImgQuot U V.obj.unop).symm)
    (e' := (layerHom_range_eq_layerImgQuot U V'.obj.unop).symm)
    (fT := layerInfResRangeMap U h) (fS := layerRangeMap (↑U : Subgroup G) h)
    (φT := layerInfResCoeffIncl A U h) (φS := domCoeffIncl A (↑U : Subgroup G) h)
    (hf := fun x x' hx => by
      rw [layerInfResRangeMap_coe, layerRangeMap_coe, ← hx])
    (hφ := rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **The term-wise natural isomorphism**
`layerInfResRight A n U ≅ uSideLayerInvariantsSystem A U n` (the parent
deliverable): the per-layer object isos `layerInfResRightObjIso` assembled via
`NatIso.ofComponents`.  Naturality reduces, on the underlying cohomology, to the
raw commuting square `layerRangeInflMap_eq_infResRaw_sq`. -/
-- blueprint.tex triviality:sylow (2) — layerInfResRight ≅ uSideLayerInvariantsSystem
@[implicit_reducible]
noncomputable def layerInfResRightUSideIso :
    layerInfResRight A n U ≅ uSideLayerInvariantsSystem A U n :=
  NatIso.ofComponents (fun V => layerInfResRightObjIso A U n V) (by
    intro P Q f
    have h : (Q.obj.unop : Subgroup G) ≤ P.obj.unop :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    have := layerHom_range_normal U P.obj.unop
    have := layerHom_range_normal U Q.obj.unop
    change layerInfResRightMap A n U h ≫ (layerInfResRightObjIso A U n Q).hom
        = (layerInfResRightObjIso A U n P).hom ≫ uSideLayerInvariantsRightMap A U n h
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => Subtype.ext ?_
    have hL : (((layerInfResRightMap A n U h ≫ (layerInfResRightObjIso A U n Q).hom).hom) x).val
        = ((eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))
              (layerHom_range_eq_layerImgQuot U Q.obj.unop).symm n)).hom)
            ((layerInfResRawInfl A U h n).hom x.val) := by
      rw [layerInfResRightObjIso_hom]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact eqToHom_conjQuotInvariants_val (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))
        (layerHom_range_eq_layerImgQuot U Q.obj.unop).symm n
        ((layerInfResRightMap A n U h).hom x)
    have hR : ((((layerInfResRightObjIso A U n P).hom ≫
          uSideLayerInvariantsRightMap A U n h).hom) x).val
        = (layerRangeInflMap A (↑U : Subgroup G) h n).hom
            (((eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))
              (layerHom_range_eq_layerImgQuot U P.obj.unop).symm n)).hom) x.val) := by
      rw [layerInfResRightObjIso_hom]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact congrArg (fun z => (layerRangeInflMap A (↑U : Subgroup G) h n).hom z)
        (eqToHom_conjQuotInvariants_val (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U P.obj.unop).symm n x)
    rw [hL, hR]
    exact congrArg (fun m => (ModuleCat.Hom.hom m) x.val)
      (layerRangeInflMap_eq_infResRaw_sq A U n h))

end RightUSide

end ContinuousCohomology
