/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousInfResRightUSide
import CFT.ProfiniteCohomology.ContinuousInfResUSideColimit

/-!
# `G/U`-conjugation representation on the colimit apex of the `↥U`-side system

For an open normal `U ⊴ G` of a profinite group `G` and a discrete `G`-module
`A`, the finite group `G ⧸ U` acts by conjugation on the plain `↥U`-side
finite-layer system

    F := (layerInfResIndex U).ι ⋙ uSideLayerSystem A ↑U n

term-wise (each layer value `Hⁿ_cont(UV/V, A^V)` carries the per-layer
conjugation endomorphism `conjEndo`, transported through
`finiteGroupCohomologyIso`), and these per-layer endomorphisms are compatible
with the layer inflation transition maps `uSideInflationMap`.  Hence they
assemble (via `colimMap`) into a well-defined `G`-action on the colimit apex
`colimit F`, which — since `↥U` acts trivially per layer — descends through
`G ↠ G ⧸ U` to a genuine `Representation k (G ⧸ U)`.

## Main declarations

* `uSideLayerConjEndo A U n σ V` — the per-layer continuous conjugation
  endomorphism at a layer `V ≤ U`.
* `uSideInflationMap_layerConjEndo` — the compatibility of the per-layer
  conjugation action with the layer inflation transition maps (the main proof
  obligation of this node).
* `uSideColimConjRepresentation A U n` — the `Representation k (G ⧸ U)` on the
  colimit apex `colimit F`.
* `uSideColimConjInvariants A U n` — the ModuleCat object `(colimit F)^{G/U}`
  (the RHS of the finite-group-invariants / filtered-colimit exchange iso).
-/

open CategoryTheory CategoryTheory.Limits Rep

namespace CFT.ProfiniteCohomology

universe u

section USideColimConj

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G) (n : ℕ)

/-- The **plain `↥U`-side finite-layer diagram** `F := (layerInfResIndex U).ι ⋙
uSideLayerSystem A ↑U n` over the layer index category `LayerInfResIndexCat U`,
whose colimit apex carries the `G ⧸ U`-conjugation action built below. -/
-- blueprint.tex triviality:sylow (2) — the ↥U-side finite-layer system F
noncomputable abbrev uSideColimDiagram : LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (layerInfResIndex U).ι ⋙ uSideLayerSystem A (↑U : Subgroup G) n

/-- The **per-layer continuous conjugation endomorphism** `σ_*` on the plain
`↥U`-side layer value `Hⁿ_cont(UV/V, A^V)` for `σ : G`: the ordinary conjugation
endomorphism `conjEndo` for the `(G/V)/(U/V)`-conjugation action (at the coset
`(σ : G ⧸ V)`), transported through the finite-group comparison iso
`finiteGroupCohomologyIso`.  This is the `↥U`-side, continuous analogue of
`conjEndo`. -/
-- blueprint.tex triviality:sylow (2) — per-layer conjugation on the continuous value
-- `@[implicit_reducible]`: a transparent wrapper — the conjugate `iso.hom ≫ conjEndo … ≫ iso.inv`
-- of `conjEndo` by `finiteGroupCohomologyIso` (the `haveI`s only supply `Normal` proofs).
@[implicit_reducible]
noncomputable def uSideLayerConjEndo (σ : G) (V : OpenNormalSubgroup G) :
    (uSideLayerSystem A (↑U : Subgroup G) n).obj (Opposite.op V) ⟶
      (uSideLayerSystem A (↑U : Subgroup G) n).obj (Opposite.op V) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI := layerHom_range_normal U V
  (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) V).range).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) n).hom ≫
    CFT.Foundations.conjEndo (Rep.quotientToInvariants A (V : Subgroup G))
        ((layerHom (↑U : Subgroup G) V).range) (σ : G ⧸ (V : Subgroup G)) n ≫
    (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) V).range).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) n).inv

omit [TotallyDisconnectedSpace G] in
/-- Identity law for the per-layer conjugation endomorphism: `1_* = id`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerConjEndo_one (V : OpenNormalSubgroup G) :
    uSideLayerConjEndo A U n (1 : G) V = 𝟙 _ := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have := layerHom_range_normal U V
  rw [uSideLayerConjEndo, QuotientGroup.mk_one,
    CFT.Foundations.conjEndo_one, Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
/-- Composition law for the per-layer conjugation endomorphism:
`(στ)_* = τ_* ≫ σ_*` (categorical order). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerConjEndo_mul (σ τ : G) (V : OpenNormalSubgroup G) :
    uSideLayerConjEndo A U n (σ * τ) V
      = uSideLayerConjEndo A U n τ V ≫ uSideLayerConjEndo A U n σ V := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have := layerHom_range_normal U V
  rw [uSideLayerConjEndo, uSideLayerConjEndo, uSideLayerConjEndo,
    QuotientGroup.mk_mul, CFT.Foundations.conjEndo_mul]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [TotallyDisconnectedSpace G] in
/-- The per-layer conjugation endomorphism is the identity for `u ∈ U`
(triviality of the `↥U`-action, `conjEndo_eq_id_of_mem`).  This is what lets the
assembled `G`-action factor through `G ⧸ U`. -/
-- blueprint.tex triviality:sylow (2) — u_* = id for u ∈ U
theorem uSideLayerConjEndo_eq_id_of_mem (u : G) (hu : u ∈ (↑U : Subgroup G))
    (V : OpenNormalSubgroup G) :
    uSideLayerConjEndo A U n u V = 𝟙 _ := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have := layerHom_range_normal U V
  have hmem : (u : G ⧸ (V : Subgroup G)) ∈ (layerHom (↑U : Subgroup G) V).range :=
    ⟨⟨u, hu⟩, rfl⟩
  rw [uSideLayerConjEndo, CFT.Foundations.conjEndo_eq_id_of_mem _ _ _ hmem,
    Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
/-- **Compatibility of the per-layer conjugation with the layer inflation**
transition maps (the main content of this node): for `V' ≤ V ≤ U`, the
continuous layer inflation `uSideInflationMap A ↑U h n` intertwines the per-layer
conjugation endomorphisms `σ_*`.  Reduced to the ordinary naturality lemma
`layerRangeInflMap_conjEndo_naturality`, transported through
`finiteGroupCohomologyIso`. -/
-- blueprint.tex triviality:sylow (2) — conj action commutes with layer inflation
theorem uSideInflationMap_layerConjEndo (σ : G) {V' V : OpenNormalSubgroup G}
    (h : (V' : Subgroup G) ≤ (V : Subgroup G)) :
    uSideInflationMap A (↑U : Subgroup G) h n ≫ uSideLayerConjEndo A U n σ V'
      = uSideLayerConjEndo A U n σ V ≫ uSideInflationMap A (↑U : Subgroup G) h n := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (V' : Subgroup G).Normal := V'.isNormal'
  have := layerHom_range_normal U V
  have := layerHom_range_normal U V'
  have hcore :
      layerRangeInflMap A (↑U : Subgroup G) h n ≫
          CFT.Foundations.conjEndo (Rep.quotientToInvariants A (V' : Subgroup G))
            ((layerHom (↑U : Subgroup G) V').range) (σ : G ⧸ (V' : Subgroup G)) n
        = CFT.Foundations.conjEndo (Rep.quotientToInvariants A (V : Subgroup G))
              ((layerHom (↑U : Subgroup G) V).range) (σ : G ⧸ (V : Subgroup G)) n ≫
            layerRangeInflMap A (↑U : Subgroup G) h n :=
    layerRangeInflMap_conjEndo_naturality A U h (σ : G ⧸ (V' : Subgroup G)) n
  rw [uSideInflationMap, uSideLayerConjEndo, uSideLayerConjEndo]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hcore]

/-- The **conjugation natural endomorphism** of the `↥U`-side diagram `F` for a
fixed `σ : G`: the per-layer endomorphisms `uSideLayerConjEndo`, natural in the
layer via `uSideInflationMap_layerConjEndo`. -/
-- blueprint.tex triviality:sylow (2) — the diagram endomorphism σ_*
-- `@[implicit_reducible]`: a transparent wrapper — a `NatTrans` literal with components
-- `uSideLayerConjEndo … W.obj.unop` (the naturality field is a proof).
@[implicit_reducible]
noncomputable def uSideColimConjNatTrans (σ : G) :
    uSideColimDiagram A U n ⟶ uSideColimDiagram A U n where
  app W := uSideLayerConjEndo A U n σ W.obj.unop
  naturality W W' f := by
    exact uSideInflationMap_layerConjEndo A U n σ
      (show (W'.obj.unop : Subgroup G) ≤ W.obj.unop from
        fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem uSideColimConjNatTrans_app (σ : G) (W : LayerInfResIndexCat U) :
    (uSideColimConjNatTrans A U n σ).app W = uSideLayerConjEndo A U n σ W.obj.unop :=
  rfl

omit [TotallyDisconnectedSpace G] in
theorem uSideColimConjNatTrans_one :
    uSideColimConjNatTrans A U n (1 : G) = 𝟙 _ :=
  NatTrans.ext (funext fun W => uSideLayerConjEndo_one A U n W.obj.unop)

omit [TotallyDisconnectedSpace G] in
theorem uSideColimConjNatTrans_mul (σ τ : G) :
    uSideColimConjNatTrans A U n (σ * τ)
      = uSideColimConjNatTrans A U n τ ≫ uSideColimConjNatTrans A U n σ :=
  NatTrans.ext (funext fun W => uSideLayerConjEndo_mul A U n σ τ W.obj.unop)

omit [TotallyDisconnectedSpace G] in
theorem colimMap_apex_id :
    colimMap (𝟙 (uSideColimDiagram A U n)) = 𝟙 _ := by
  refine colimit.hom_ext (fun W => ?_); simp

omit [TotallyDisconnectedSpace G] in
theorem colimMap_apex_comp (α β : uSideColimDiagram A U n ⟶ uSideColimDiagram A U n) :
    colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
  refine colimit.hom_ext (fun W => ?_); simp

/-- The assembled **`G`-action on the colimit apex** `colimit F`, `σ ↦ σ_*`, as a
`Representation k G`: `σ` acts by `colimMap (uSideColimConjNatTrans A U n σ)`.
Multiplicativity is `uSideColimConjNatTrans_mul` + functoriality of `colimMap`.
This factors through `G ⧸ U` (see `uSideColimConjRepresentation`). -/
-- blueprint.tex triviality:sylow (2) — the G-action on colimit F
noncomputable def uSideColimConjRepresentationG :
    Representation k G ↥(colimit (uSideColimDiagram A U n)) where
  toFun σ := (colimMap (uSideColimConjNatTrans A U n σ)).hom
  map_one' := by
    rw [uSideColimConjNatTrans_one, colimMap_apex_id]
    rfl
  map_mul' σ τ := by
    change (colimMap (uSideColimConjNatTrans A U n (σ * τ))).hom
      = (colimMap (uSideColimConjNatTrans A U n σ)).hom
        * (colimMap (uSideColimConjNatTrans A U n τ)).hom
    rw [uSideColimConjNatTrans_mul, colimMap_apex_comp]
    rfl

/-- **The `G ⧸ U`-module structure on the colimit apex** `colimit F`
(deliverable of this node): since `↥U` acts trivially per layer
(`uSideLayerConjEndo_eq_id_of_mem`), the `G`-action `uSideColimConjRepresentationG`
descends through `G ↠ G ⧸ U` to a `Representation k (G ⧸ U)`, exactly as
`conjQuotientRepresentation` descends `conjRepresentation` per layer. -/
-- blueprint.tex triviality:sylow (2) — colimit F is a G/U-module
noncomputable def uSideColimConjRepresentation :
    Representation k (G ⧸ (↑U : Subgroup G)) ↥(colimit (uSideColimDiagram A U n)) :=
  haveI : (↑U : Subgroup G).Normal := U.isNormal'
  QuotientGroup.lift (↑U : Subgroup G) (uSideColimConjRepresentationG A U n)
    (fun u hu => by
      change (colimMap (uSideColimConjNatTrans A U n u)).hom = 1
      have hnt : uSideColimConjNatTrans A U n u = 𝟙 _ :=
        NatTrans.ext
          (funext fun W => uSideLayerConjEndo_eq_id_of_mem A U n u hu W.obj.unop)
      rw [hnt, colimMap_apex_id]
      rfl)

omit [TotallyDisconnectedSpace G] in
/-- The `G ⧸ U`-action of a class `⟦σ⟧` on `colimit F` is `colimMap (σ_*)`; the
defining compatibility of `uSideColimConjRepresentation` with the underlying
`G`-action. -/
-- blueprint.tex triviality:sylow (2)
@[simp]
theorem uSideColimConjRepresentation_mk (σ : G) :
    haveI : (↑U : Subgroup G).Normal := U.isNormal'
    uSideColimConjRepresentation A U n (σ : G ⧸ (↑U : Subgroup G))
      = (colimMap (uSideColimConjNatTrans A U n σ)).hom :=
  rfl

/-- **The finite-group invariants object `(colimit F)^{G/U}`** — the RHS of the
finite-group-invariants / filtered-colimit exchange iso: the `G ⧸ U`-conjugation
invariants of the colimit apex of the plain `↥U`-side finite-layer system. -/
-- blueprint.tex triviality:sylow (2) — RHS (colimit F)^{G/U}
-- `@[implicit_reducible]`: a transparent wrapper — `ModuleCat.of` of the invariants submodule of
-- `uSideColimConjRepresentation`.
@[implicit_reducible]
noncomputable def uSideColimConjInvariants : ModuleCat.{u} k :=
  ModuleCat.of k (uSideColimConjRepresentation A U n).invariants

/-! ### Forward comparison map `colim (invariants system) ⟶ (colim F)^{G/U}`

The per-layer invariants inclusions assemble, via `colimit.desc`, into the
forward comparison morphism of the exchange iso: each `(G/V)/(U/V)`-invariant
layer class is coprojected into the colimit apex and lands in the finite
`G/U`-invariants of the apex. -/

/-- **The per-layer inclusion into the colimit apex** for a layer `V ≤ U`: an
element of the `(G/V)/(U/V)`-conjugation invariants `uSideLayerInvariantsObj
A U n V` is included into the plain layer value via the invariants
`Submodule.subtype`, identified with the continuous layer value through
`finiteGroupCohomologyIso⁻¹`, then coprojected into the colimit apex
`colimit F` by `colimit.ι`. -/
-- blueprint.tex triviality:sylow (2) — per-layer inclusion into the colimit apex
noncomputable def uSideLayerInvariantsToApex (V : LayerInfResIndexCat U) :
    uSideLayerInvariantsObj A U n V ⟶ colimit (uSideColimDiagram A U n) :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  ModuleCat.ofHom
      (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A
          (V.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants.subtype ≫
    (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv ≫
    colimit.ι (uSideColimDiagram A U n) V

omit [TotallyDisconnectedSpace G] in
/-- Value of the per-layer inclusion: `ι_V ∘ finiteGroupCohomologyIso⁻¹` applied
to the underlying layer class. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsToApex_apply (V : LayerInfResIndexCat U)
    (x : uSideLayerInvariantsObj A U n V) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (uSideLayerInvariantsToApex A U n V) x
      = colimit.ι (uSideColimDiagram A U n) V
          ((finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.1) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  rw [uSideLayerInvariantsToApex, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.ofHom_apply, Submodule.subtype_apply]

omit [TotallyDisconnectedSpace G] in
/-- The per-layer conjugation endomorphism fixes the image under
`finiteGroupCohomologyIso⁻¹` of a `(G/V)/(U/V)`-invariant layer class: this is
the key intertwining that makes the coprojection land in the `G/U`-invariants of
the apex. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerConjEndo_fixes_invariants (σ : G) (V : LayerInfResIndexCat U)
    (x : uSideLayerInvariantsObj A U n V) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (uSideLayerConjEndo A U n σ V.obj.unop)
        ((finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.1)
      = (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.1 := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  have hx := (Representation.mem_invariants _ x.1).1 x.2
    ((σ : G ⧸ (V.obj.unop : Subgroup G)) :
      (G ⧸ (V.obj.unop : Subgroup G)) ⧸ (layerHom (↑U : Subgroup G) V.obj.unop).range)
  rw [CFT.Foundations.conjQuotientRepresentation_mk] at hx
  simp only [uSideLayerConjEndo, ModuleCat.comp_apply]
  have hcancel : (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).hom
      ((finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.1) = x.1 := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [hcancel]
  exact congrArg _ hx

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Finite per-layer transport of `res_mem_invariants`** (`foundations:conj`
Prop. 1.29, ↥U-side layer form).  At a layer `V`, the restriction to the
residual subgroup `(layerHom ↑U V).range` of any class `w` coming from the whole
quotient `G ⧸ V` (i.e. `Hⁿ(G/V, A^V)`) lands in the `(G/V)/(U/V)`-conjugation
invariants
`(conjQuotientRepresentation (Rep.quotientToInvariants A V) (layerHom ↑U V).range n).invariants`.
This is the finite-level ingredient behind
`forgetContinuousResToApex_mem_invariants`: the layer class produced by the
`↥U`-side per-layer restriction of a global class is such an invariant, because a
class restricted from the *whole group* `G/V ⊇ (layerHom ↑U V).range` is fixed by
the residual `(G/V)/(U/V)`-conjugation (`CFT.Foundations.res_mem_invariantsHigher`,
the degree-`n` elementwise form of `res_comp_conjEndo`). -/
-- blueprint.tex foundations:conj (Prop. 1.29); triviality:sylow (2)
theorem res_layerHom_range_mem_invariants (V : LayerInfResIndexCat U)
    (w : groupCohomology (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) n) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (CFT.Foundations.res (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).hom w
      ∈ (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A
          (V.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  exact CFT.Foundations.res_mem_invariantsHigher (Rep.quotientToInvariants A
      (V.obj.unop : Subgroup G))
    ((layerHom (↑U : Subgroup G) V.obj.unop).range) n w

omit [TotallyDisconnectedSpace G] in
/-- **The per-layer inclusion lands in the finite `G/U`-invariants of the apex.**
The `G/U`-action of `⟦σ⟧` is `colimMap (σ_*)`; by `ι_colimMap` it acts
on a coprojection through the per-layer conjugation `uSideLayerConjEndo`, which
fixes the class of a `(G/V)/(U/V)`-invariant (`uSideLayerConjEndo_fixes_invariants`).
-/
-- blueprint.tex triviality:sylow (2) — coprojection of an invariant is G/U-invariant
theorem uSideLayerInvariantsToApex_mem_invariants (V : LayerInfResIndexCat U)
    (x : uSideLayerInvariantsObj A U n V) :
    (uSideLayerInvariantsToApex A U n V) x
      ∈ (uSideColimConjRepresentation A U n).invariants := by
  rw [Representation.mem_invariants]
  intro g
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [uSideColimConjRepresentation_mk, uSideLayerInvariantsToApex_apply,
    ← ModuleCat.comp_apply, ι_colimMap, ModuleCat.comp_apply,
    uSideColimConjNatTrans_app]
  exact congrArg _ (uSideLayerConjEndo_fixes_invariants A U n σ V x)

set_option backward.isDefEq.respectTransparency.types false in
/-- **The forward comparison morphism**
`colim (uSideLayerInvariantsSystem A U n) ⟶ (colim F)^{G/U}` of the exchange
iso: assembled from the per-layer invariants inclusions `uSideLayerInvariantsToApex`
(each landing in the finite `G/U`-invariants of the apex) via `colimit.desc`,
with cocone compatibility supplied by `colimit.w` for `uSideColimDiagram` and the
definition of the invariants transition maps `uSideLayerInvariantsRightMap`. -/
-- blueprint.tex triviality:sylow (2) — forward comparison map of the exchange iso
-- `@[implicit_reducible]`: a transparent wrapper — `colimit.desc` of a cocone literal whose legs
-- are `ofHom (codRestrict …)` of the known per-layer maps (the naturality field is a proof).
@[implicit_reducible]
noncomputable def uSideLayerInvariantsColimForward :
    colimit (uSideLayerInvariantsSystem A U n) ⟶ uSideColimConjInvariants A U n :=
  colimit.desc (uSideLayerInvariantsSystem A U n)
    { pt := uSideColimConjInvariants A U n
      ι :=
        { app := fun V => ModuleCat.ofHom
            (LinearMap.codRestrict _ (uSideLayerInvariantsToApex A U n V).hom
              (uSideLayerInvariantsToApex_mem_invariants A U n V))
          naturality := fun P Q φ => by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x => Subtype.ext ?_
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
            -- reduce to the apex-level compatibility
            change (uSideLayerInvariantsToApex A U n Q)
                ((uSideLayerInvariantsSystem A U n).map φ x)
              = (uSideLayerInvariantsToApex A U n P) x
            have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
            have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
            have := layerHom_range_normal U P.obj.unop
            have := layerHom_range_normal U Q.obj.unop
            rw [uSideLayerInvariantsToApex_apply, uSideLayerInvariantsToApex_apply]
            -- transition map is the invariants-restriction of `layerRangeInflMap`
            have hrm : ((uSideLayerInvariantsSystem A U n).map φ x).1
                = (layerRangeInflMap A (↑U : Subgroup G)
                    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
                      fun _ hy => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hy) n).hom x.1 :=
              rfl
            rw [hrm]
            -- colimit.w for the plain diagram
            have hw := congrFun (congrArg (fun m => m.hom)
              (colimit.w (uSideColimDiagram A U n) φ))
              ((finiteGroupCohomologyIso
                (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
                  (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.1)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
            rw [← hw]
            congr 1
            -- diagram.map φ = uSideInflationMap; simplify iso.hom (iso.inv x.1)
            change (finiteGroupCohomologyIso
                (Rep.res ((layerHom (↑U : Subgroup G) Q.obj.unop).range).subtype
                  (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))) n).inv
                ((layerRangeInflMap A (↑U : Subgroup G) _ n).hom x.1)
              = (uSideInflationMap A (↑U : Subgroup G) _ n)
                  ((finiteGroupCohomologyIso
                    (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
                      (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.1)
            rw [uSideInflationMap]
            simp only [ModuleCat.comp_apply, ModuleCat.hom_inv_apply] } }

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem uSideLayerInvariantsColimForward_ι (V : LayerInfResIndexCat U)
    (x : uSideLayerInvariantsObj A U n V) :
    (uSideLayerInvariantsColimForward A U n)
        (colimit.ι (uSideLayerInvariantsSystem A U n) V x)
      = ⟨(uSideLayerInvariantsToApex A U n V) x,
          uSideLayerInvariantsToApex_mem_invariants A U n V x⟩ := by
  simp only [uSideLayerInvariantsColimForward]
  rw [← ModuleCat.comp_apply, colimit.ι_desc]
  rfl

/-! ### Injectivity (mono) of the forward comparison map

The forward comparison map `uSideLayerInvariantsColimForward` is a monomorphism
(equivalently injective).  Route: the per-layer invariants inclusions assemble
into a *levelwise-mono* natural transformation `uSideLayerInvariantsToDiagram :
uSideLayerInvariantsSystem ⟶ uSideColimDiagram`; the filtered-colimit functor
`colim` preserves monomorphisms (AB5 exactness, `FilteredColimitExact.lean`), so
`colimMap` of that natural transformation is mono; and `forward` composed with
the (mono) invariants inclusion `(colim F)^{G/U} ↪ colim F` equals that
`colimMap`, so `forward` is mono by cancellation. -/

/-- **Filteredness of the layer index category** `LayerInfResIndexCat U`.  The
`V ≤ U` full subcategory of `(OpenNormalSubgroup G)ᵒᵖ` is filtered: it is a thin
(preorder) category, nonempty (`op U`), and closed under the binary cocone
`op (V ⊓ W) ≤ op V, op W` (with `V ⊓ W ≤ U`).  This is what makes `colim` over it
AB5-exact, hence mono-preserving. -/
-- blueprint.tex triviality:sylow (2) — the layer index is filtered
instance layerInfResIndexCat_isFiltered : IsFiltered (LayerInfResIndexCat U) where
  cocone_objs X Y := by
    refine ⟨⟨Opposite.op (X.obj.unop ⊓ Y.obj.unop), ?_⟩,
      ObjectProperty.homMk
        (Quiver.Hom.op (homOfLE (inf_le_left : X.obj.unop ⊓ Y.obj.unop ≤ X.obj.unop))),
      ObjectProperty.homMk
        (Quiver.Hom.op (homOfLE (inf_le_right : X.obj.unop ⊓ Y.obj.unop ≤ Y.obj.unop))), trivial⟩
    change ((X.obj.unop ⊓ Y.obj.unop : OpenNormalSubgroup G) : Subgroup G) ≤ (U : Subgroup G)
    exact le_trans (by exact_mod_cast
        (inf_le_left : X.obj.unop ⊓ Y.obj.unop ≤ X.obj.unop)) X.property
  cocone_maps X Y f g :=
    ⟨Y, 𝟙 Y, by
      have hfg : f = g := by
        apply ObjectProperty.hom_ext
        exact Quiver.Hom.unop_inj
          ((homOfLE_leOfHom f.hom.unop).symm.trans (homOfLE_leOfHom g.hom.unop))
      rw [hfg]⟩
  nonempty := ⟨⟨Opposite.op U, le_refl _⟩⟩

/-- **The levelwise-mono natural transformation** `uSideLayerInvariantsSystem ⟶
uSideColimDiagram` underlying the forward comparison map: at each layer `V` it is
the invariants `Submodule.subtype` followed by `finiteGroupCohomologyIso⁻¹`
(so `uSideLayerInvariantsToApex = (this).app V ≫ colimit.ι`).  Naturality is the
compatibility of the invariants transition maps with the layer inflation
(the same `uSideInflationMap`/`layerRangeInflMap` reasoning as the forward map). -/
-- blueprint.tex triviality:sylow (2) — invariants system ⟶ plain diagram (levelwise mono)
-- `@[implicit_reducible]`: a transparent wrapper — a `NatTrans` literal with components `ofHom
-- (invariants.subtype) ≫ iso.inv` (the naturality field is a proof).
@[implicit_reducible]
noncomputable def uSideLayerInvariantsToDiagram :
    uSideLayerInvariantsSystem A U n ⟶ uSideColimDiagram A U n where
  app V :=
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    ModuleCat.ofHom
        (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A
            (V.obj.unop : Subgroup G))
            ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants.subtype ≫
      (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv
  naturality P Q φ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    have := layerHom_range_normal U P.obj.unop
    have := layerHom_range_normal U Q.obj.unop
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hrm : ((uSideLayerInvariantsSystem A U n).map φ x).1
        = (layerRangeInflMap A (↑U : Subgroup G)
            (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
              fun _ hy => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hy) n).hom x.1 :=
      rfl
    change (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) Q.obj.unop).range).subtype
            (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))) n).inv
          ((uSideLayerInvariantsSystem A U n).map φ x).1
      = (uSideColimDiagram A U n).map φ
          ((finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
              (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.1)
    rw [hrm]
    change (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) Q.obj.unop).range).subtype
            (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))) n).inv
          ((layerRangeInflMap A (↑U : Subgroup G) _ n).hom x.1)
      = (uSideInflationMap A (↑U : Subgroup G) _ n)
          ((finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
              (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.1)
    rw [uSideInflationMap]
    simp only [ModuleCat.comp_apply, ModuleCat.hom_inv_apply]

/-- Each level of `uSideLayerInvariantsToDiagram` is a monomorphism: the
invariants `Submodule.subtype` is injective and `finiteGroupCohomologyIso⁻¹` is
an isomorphism. -/
-- blueprint.tex triviality:sylow (2) — the transformation is levelwise mono
instance uSideLayerInvariantsToDiagram_app_mono (V : LayerInfResIndexCat U) :
    Mono ((uSideLayerInvariantsToDiagram A U n).app V) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  rw [ModuleCat.mono_iff_injective]
  have hinv : Function.Injective (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  exact hinv.comp Subtype.val_injective

omit [TotallyDisconnectedSpace G] in
/-- `uSideLayerInvariantsToDiagram` is a monomorphism in the functor category
(levelwise mono, `NatTrans.mono_of_mono_app`). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsToDiagram_mono :
    Mono (uSideLayerInvariantsToDiagram A U n) := NatTrans.mono_of_mono_app _

omit [TotallyDisconnectedSpace G] in
/-- The filtered colimit `colimMap (uSideLayerInvariantsToDiagram)` is a
monomorphism: `colim` preserves monos (AB5 exactness ⇒ `PreservesFiniteLimits`
⇒ `PreservesMonomorphisms`). -/
-- blueprint.tex triviality:sylow (2) — filtered colimit preserves the mono
theorem colimMap_uSideLayerInvariantsToDiagram_mono :
    Mono (colimMap (uSideLayerInvariantsToDiagram A U n)) := by
  have := uSideLayerInvariantsToDiagram_mono A U n
  exact Functor.map_mono colim _

/-- The **invariants inclusion** `(colim F)^{G/U} ↪ colim F` of the apex, a
monomorphism (`Submodule.subtype`). -/
-- blueprint.tex triviality:sylow (2) — (colim F)^{G/U} ↪ colim F
-- `@[implicit_reducible]`: a transparent wrapper — `ModuleCat.ofHom` of the invariants
-- `Submodule.subtype`.
@[implicit_reducible]
noncomputable def uSideColimConjInvariantsιApex :
    uSideColimConjInvariants A U n ⟶ colimit (uSideColimDiagram A U n) :=
  ModuleCat.ofHom (uSideColimConjRepresentation A U n).invariants.subtype

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- The forward comparison map composed with the invariants inclusion equals the
filtered colimit `colimMap (uSideLayerInvariantsToDiagram)`.  Both send a
coprojection `colimit.ι V x` to `colimit.ι V (finiteGroupCohomologyIso⁻¹ x.1)`. -/
-- blueprint.tex triviality:sylow (2) — forward ≫ incl = colimMap of the transformation
theorem uSideLayerInvariantsColimForward_comp_incl :
    uSideLayerInvariantsColimForward A U n ≫ uSideColimConjInvariantsιApex A U n
      = colimMap (uSideLayerInvariantsToDiagram A U n) := by
  refine colimit.hom_ext (fun V => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  simp only [ModuleCat.comp_apply]
  rw [uSideLayerInvariantsColimForward_ι]
  rw [← ModuleCat.comp_apply, ι_colimMap, ModuleCat.comp_apply]
  change (uSideLayerInvariantsToApex A U n V) x
    = (colimit.ι (uSideColimDiagram A U n) V)
        ((uSideLayerInvariantsToDiagram A U n).app V x)
  rw [uSideLayerInvariantsToApex_apply]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The forward comparison map is a monomorphism** (deliverable of this node):
by cancellation, since `forward ≫ (mono invariants inclusion) = colimMap (…)`
is mono. -/
-- blueprint.tex triviality:sylow (2) — forward map is mono
theorem uSideLayerInvariantsColimForward_mono :
    Mono (uSideLayerInvariantsColimForward A U n) := by
  have hmono : Mono (uSideLayerInvariantsColimForward A U n
      ≫ uSideColimConjInvariantsιApex A U n) := by
    rw [uSideLayerInvariantsColimForward_comp_incl]
    exact colimMap_uSideLayerInvariantsToDiagram_mono A U n
  exact mono_of_mono _ (uSideColimConjInvariantsιApex A U n)

omit [TotallyDisconnectedSpace G] in
/-- **The forward comparison map is injective** (the `ModuleCat`-element form of
`uSideLayerInvariantsColimForward_mono`). -/
-- blueprint.tex triviality:sylow (2) — forward map is injective
theorem uSideLayerInvariantsColimForward_injective :
    Function.Injective (uSideLayerInvariantsColimForward A U n).hom := by
  have := uSideLayerInvariantsColimForward_mono A U n
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

omit [TotallyDisconnectedSpace G] in
/-- **Joint surjectivity of the coprojections** for the filtered colimit
`colimit (uSideColimDiagram A U n)`: every element `y` of the apex is
`colimit.ι F V x` for some layer `V` and element `x` of that layer.  This is
`Limits.Concrete.colimit_exists_rep` specialised to the `ModuleCat.{u} k`
filtered colimit (the forgetful functor preserves filtered colimits,
`ModuleCat.forget_preservesFilteredColimits`, and `LayerInfResIndexCat U` is
filtered). -/
-- blueprint.tex triviality:sylow (2) — coprojections are jointly surjective
theorem uSideColimDiagram_ι_jointly_surjective
    (y : ToType (colimit (uSideColimDiagram A U n))) :
    ∃ (V : LayerInfResIndexCat U) (x : ToType ((uSideColimDiagram A U n).obj V)),
      colimit.ι (uSideColimDiagram A U n) V x = y :=
  Concrete.colimit_exists_rep (uSideColimDiagram A U n) y

omit [TotallyDisconnectedSpace G] in
/-- **Equality of coprojections detects agreement after a transition map** for
the filtered colimit `colimit (uSideColimDiagram A U n)`: for `a b` at a common
layer `V`, `colimit.ι F V a = colimit.ι F V b` holds iff there is a further
layer `W` and a morphism `φ : V ⟶ W` with `F.map φ a = F.map φ b`.  This is
`Limits.Concrete.colimit_rep_eq_iff_exists` specialised to the `ModuleCat.{u} k`
filtered colimit, restricted to a single source layer `V` (the two morphisms in
the general statement can be taken equal because `LayerInfResIndexCat U` is a
thin category). -/
-- blueprint.tex triviality:sylow (2) — ι-equality ⇔ agree after a transition
theorem uSideColimDiagram_ι_eq_iff (V : LayerInfResIndexCat U)
    (a b : ToType ((uSideColimDiagram A U n).obj V)) :
    colimit.ι (uSideColimDiagram A U n) V a = colimit.ι (uSideColimDiagram A U n) V b ↔
      ∃ (W : LayerInfResIndexCat U) (φ : V ⟶ W),
        (uSideColimDiagram A U n).map φ a = (uSideColimDiagram A U n).map φ b := by
  constructor
  · intro h
    obtain ⟨W, f, g, hfg⟩ :=
      (Concrete.colimit_rep_eq_iff_exists (uSideColimDiagram A U n) a b).mp h
    -- `LayerInfResIndexCat U` is thin (a full subcategory of a preorder), so the
    -- two morphisms `f g : V ⟶ W` are equal.
    have hfg' : f = g := by
      apply ObjectProperty.hom_ext
      exact Quiver.Hom.unop_inj
        ((homOfLE_leOfHom f.hom.unop).symm.trans (homOfLE_leOfHom g.hom.unop))
    exact ⟨W, f, by rw [hfg']; exact hfg⟩
  · rintro ⟨W, φ, hφ⟩
    exact (Concrete.colimit_rep_eq_iff_exists (uSideColimDiagram A U n) a b).mpr
      ⟨W, φ, φ, hφ⟩

/-! ### Surjectivity (epi) of the forward comparison map -- the descent crux -/

omit [TotallyDisconnectedSpace G] in
/-- A layer class fixed by every per-layer conjugation endomorphism `uSideLayerConjEndo σ`
lands, under `finiteGroupCohomologyIso`, in the `(G/V)/(U/V)`-conjugation invariants of
the finite layer.  The invariance half of `uSideLayerInvariantsColimForward_surjective`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerConjEndo_fixed_hom_mem_invariants (W : LayerInfResIndexCat U)
    (x : (uSideColimDiagram A U n).obj W)
    (hfix : ∀ σ : G, (uSideLayerConjEndo A U n σ W.obj.unop) x = x) :
    haveI : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
    haveI := layerHom_range_normal U W.obj.unop
    (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).hom x
      ∈ (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A
          (W.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) W.obj.unop).range) n).invariants := by
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have := layerHom_range_normal U W.obj.unop
  rw [Representation.mem_invariants]
  intro c
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective t
  rw [CFT.Foundations.conjQuotientRepresentation_mk]
  have hcanc : ∀ z, (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
        (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).hom
      ((finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).inv z) = z := fun z => by
    have hz := ModuleCat.comp_apply
      (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).inv
      (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).hom z
    rw [Iso.inv_hom_id, ModuleCat.id_apply] at hz
    exact hz.symm
  have h := hfix σ
  simp only [uSideLayerConjEndo, ModuleCat.comp_apply] at h
  -- `h : E.inv (conjEndo (E.hom x)) = x`; apply `E.hom` and cancel
  exact ((hcanc _).symm).trans (congrArg _ h)

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the forward comparison map** (deliverable of this node):
`uSideLayerInvariantsColimForward A U n` is surjective.  Combined with
injectivity (`uSideLayerInvariantsColimForward_injective`), this makes the
forward map of the finite-group-invariants / filtered-colimit exchange an
isomorphism. -/
-- blueprint.tex triviality:sylow (2) -- forward map is surjective (descent crux)
-- Length (~110 lines after extracting `uSideLayerConjEndo_fixed_hom_mem_invariants`): necessary —
-- it is the finite-descent argument (one witness layer per coset of the finite `G ⧸ U`, their
-- common refinement, transport of the fixed-point equalities to it, then the invariant lift).
-- The invariance step is extracted; the remaining steps share the local refinement `W`, `ψ`,
-- `χ` and do not stand alone.  Strategy is direct (not circular): it uses only the cocone/`ι`
-- API lemmas proved above.
theorem uSideLayerInvariantsColimForward_surjective :
    Function.Surjective (uSideLayerInvariantsColimForward A U n).hom := by
  classical
  have : (↑U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (↑U : Subgroup G)) := inferInstance
  have : Fintype (G ⧸ (↑U : Subgroup G)) := Fintype.ofFinite _
  have : Nonempty (G ⧸ (↑U : Subgroup G)) := ⟨1⟩
  have hthin : ∀ {P Q : LayerInfResIndexCat U} (f h : P ⟶ Q), f = h := by
    intro P Q f h
    apply ObjectProperty.hom_ext
    exact Quiver.Hom.unop_inj
      ((homOfLE_leOfHom f.hom.unop).symm.trans (homOfLE_leOfHom h.hom.unop))
  intro y
  obtain ⟨V, x₀, hx₀⟩ := uSideColimDiagram_ι_jointly_surjective A U n y.1
  choose σrep hσrep using
    (fun g : G ⧸ (↑U : Subgroup G) => QuotientGroup.mk_surjective g)
  have key : ∀ g : G ⧸ (↑U : Subgroup G),
      ∃ (W' : LayerInfResIndexCat U) (φ : V ⟶ W'),
        (uSideColimDiagram A U n).map φ
            ((uSideLayerConjEndo A U n (σrep g) V.obj.unop) x₀)
          = (uSideColimDiagram A U n).map φ x₀ := by
    intro g
    apply (uSideColimDiagram_ι_eq_iff A U n V _ _).mp
    have hinv := (Representation.mem_invariants _ y.1).1 y.2
      (σrep g : G ⧸ (↑U : Subgroup G))
    rw [uSideColimConjRepresentation_mk, ← hx₀, ← ModuleCat.comp_apply, ι_colimMap,
      ModuleCat.comp_apply, uSideColimConjNatTrans_app] at hinv
    exact hinv
  choose Wf φf hWf using key
  let Wobj : OpenNormalSubgroup G :=
    (Finset.univ.inf' Finset.univ_nonempty (fun g => (Wf g).obj.unop)) ⊓ V.obj.unop
  have hWV : Wobj ≤ V.obj.unop := inf_le_right
  have hWWg : ∀ g, Wobj ≤ (Wf g).obj.unop := fun g =>
    le_trans inf_le_left
      (Finset.inf'_le (f := fun g => (Wf g).obj.unop) (Finset.mem_univ g))
  have hWVsub : (Wobj : Subgroup G) ≤ (V.obj.unop : Subgroup G) := by exact_mod_cast hWV
  have hWU : (layerInfResIndex U) (Opposite.op Wobj) := by
    change (Wobj : Subgroup G) ≤ (↑U : Subgroup G)
    exact le_trans hWVsub V.property
  let W : LayerInfResIndexCat U := ⟨Opposite.op Wobj, hWU⟩
  let ψ : V ⟶ W := ObjectProperty.homMk (Quiver.Hom.op (homOfLE hWV))
  let χ : ∀ g, Wf g ⟶ W := fun g =>
    ObjectProperty.homMk (Quiver.Hom.op (homOfLE (hWWg g)))
  set x_W := (uSideColimDiagram A U n).map ψ x₀ with hxW
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have := layerHom_range_normal U W.obj.unop
  have hmapψ : (uSideColimDiagram A U n).map ψ
      = uSideInflationMap A (↑U : Subgroup G) hWVsub n := rfl
  have hrep : ∀ g : G ⧸ (↑U : Subgroup G),
      (uSideLayerConjEndo A U n (σrep g) W.obj.unop) x_W = x_W := by
    intro g
    have hψeq : ψ = φf g ≫ χ g := hthin ψ (φf g ≫ χ g)
    -- conjugation/inflation compatibility, phrased for the diagram transition `map ψ`
    have hcompat : (uSideColimDiagram A U n).map ψ
          ≫ uSideLayerConjEndo A U n (σrep g) W.obj.unop
        = uSideLayerConjEndo A U n (σrep g) V.obj.unop
          ≫ (uSideColimDiagram A U n).map ψ := by
      rw [hmapψ]; exact uSideInflationMap_layerConjEndo A U n (σrep g) hWVsub
    -- the finitely-witnessed descent equality, transported to the common layer `W`
    have hdesc : (uSideColimDiagram A U n).map ψ
          ((uSideLayerConjEndo A U n (σrep g) V.obj.unop) x₀)
        = (uSideColimDiagram A U n).map ψ x₀ := by
      rw [hψeq, Functor.map_comp]
      simp only [ModuleCat.comp_apply]
      rw [hWf g]
    rw [hxW]
    have hstep : (uSideLayerConjEndo A U n (σrep g) W.obj.unop)
          ((uSideColimDiagram A U n).map ψ x₀)
        = ((uSideColimDiagram A U n).map ψ
            ≫ uSideLayerConjEndo A U n (σrep g) W.obj.unop) x₀ :=
      (ModuleCat.comp_apply _ _ _).symm
    rw [hstep, hcompat]
    exact (ModuleCat.comp_apply _ _ _).trans hdesc
  have hfix : ∀ σ : G, (uSideLayerConjEndo A U n σ W.obj.unop) x_W = x_W := by
    intro σ
    set g := (σ : G ⧸ (↑U : Subgroup G)) with hg
    have hu : (σrep g)⁻¹ * σ ∈ (↑U : Subgroup G) := by
      rw [← QuotientGroup.eq, hσrep g, hg]
    have hσeq : σ = σrep g * ((σrep g)⁻¹ * σ) := by group
    calc (uSideLayerConjEndo A U n σ W.obj.unop) x_W
        = (uSideLayerConjEndo A U n (σrep g * ((σrep g)⁻¹ * σ)) W.obj.unop) x_W := by
            rw [← hσeq]
      _ = (uSideLayerConjEndo A U n (σrep g) W.obj.unop)
            ((uSideLayerConjEndo A U n ((σrep g)⁻¹ * σ) W.obj.unop) x_W) := by
            rw [uSideLayerConjEndo_mul, ModuleCat.comp_apply]
      _ = (uSideLayerConjEndo A U n (σrep g) W.obj.unop) x_W := by
            rw [uSideLayerConjEndo_eq_id_of_mem A U n _ hu W.obj.unop, ModuleCat.id_apply]
      _ = x_W := hrep g
  have hinvariance := uSideLayerConjEndo_fixed_hom_mem_invariants A U n W x_W hfix
  let xbarW : uSideLayerInvariantsObj A U n W :=
    ⟨(finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).hom x_W, hinvariance⟩
  refine ⟨colimit.ι (uSideLayerInvariantsSystem A U n) W xbarW, ?_⟩
  rw [show (uSideLayerInvariantsColimForward A U n).hom
        (colimit.ι (uSideLayerInvariantsSystem A U n) W xbarW)
      = (⟨(uSideLayerInvariantsToApex A U n W) xbarW,
          uSideLayerInvariantsToApex_mem_invariants A U n W xbarW⟩ :
          (uSideColimConjRepresentation A U n).invariants)
        from uSideLayerInvariantsColimForward_ι A U n W xbarW]
  apply Subtype.ext
  change (uSideLayerInvariantsToApex A U n W) xbarW = y.1
  rw [uSideLayerInvariantsToApex_apply]
  have hcancel : (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).inv xbarW.1 = x_W := by
    change (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
          (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).inv
        ((finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
            (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n).hom x_W) = x_W
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  rw [hcancel, hxW]
  have hw := congrFun (congrArg (fun m => m.hom)
    (colimit.w (uSideColimDiagram A U n) ψ)) x₀
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
  rw [hw, hx₀]

omit [TotallyDisconnectedSpace G] in
/-- **The forward comparison map is an epimorphism**. -/
-- blueprint.tex triviality:sylow (2) -- forward map is epi
theorem uSideLayerInvariantsColimForward_epi :
    Epi (uSideLayerInvariantsColimForward A U n) :=
  (ModuleCat.epi_iff_surjective _).mpr (uSideLayerInvariantsColimForward_surjective A U n)

/-! ### The exchange isomorphism -/

/-- **The exchange isomorphism** of the `↥U`-side continuous inflation–restriction
argument: the forward comparison map `uSideLayerInvariantsColimForward` is an
isomorphism in `ModuleCat.{u} k`, exhibiting
`colimit (uSideLayerInvariantsSystem A U n) ≅ uSideColimConjInvariants A U n`,
i.e. taking `G ⧸ U`-invariants commutes with the filtered colimit over layers.
Obtained from bijectivity of the underlying linear map
(`uSideLayerInvariantsColimForward_injective` +
`uSideLayerInvariantsColimForward_surjective`), which makes the forward map an
`IsIso`, via `asIso`. -/
-- blueprint.tex triviality:sylow (2) — the exchange iso (invariants ↔ colimit)
noncomputable def uSideLayerInvariantsColimExchangeIso :
    colimit (uSideLayerInvariantsSystem A U n) ≅ uSideColimConjInvariants A U n :=
  haveI : IsIso (uSideLayerInvariantsColimForward A U n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨uSideLayerInvariantsColimForward_injective A U n,
        uSideLayerInvariantsColimForward_surjective A U n⟩
  asIso (uSideLayerInvariantsColimForward A U n)

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem uSideLayerInvariantsColimExchangeIso_hom :
    (uSideLayerInvariantsColimExchangeIso A U n).hom
      = uSideLayerInvariantsColimForward A U n :=
  rfl

/-! ### Assembly: the right-term colimit isomorphism -/

/-- **The right-term colimit isomorphism** of the continuous inflation–restriction
argument (parent deliverable `triviality-2-3-1-1-1-3-1-1-1-2-3-3`):
`colimit (layerInfResRight A n U) ≅ (colimit F)^{G ⧸ U}`, where the RHS
`uSideColimConjInvariants A U n` is the `G ⧸ U`-invariants of the layer colimit
apex, itself `≅ Hⁿ_cont(↥U, res A)`.  This is the `G ⧸ U`-*invariants*
`Hⁿ_cont(↥U, res A)^{G ⧸ U}`, matching the blueprint's third inf–res term
`Hⁿ(H,A)^{G/H}` (blueprint.tex `foundations:inf-res`).

Built by composing:
* (a) `HasColimit.isoOfNatIso` of the term-wise natural iso `layerInfResRightUSideIso`
  (`layerInfResRight ≅ uSideLayerInvariantsSystem`), and
* (b) the finite-group invariants / filtered-colimit exchange iso
  `uSideLayerInvariantsColimExchangeIso`
  (`colimit (uSideLayerInvariantsSystem) ≅ uSideColimConjInvariants`).
The apex iso ingredient (c) (`colimit F ≅ Hⁿ_cont(↥U, res A)`) is already baked
into the definition of `uSideColimConjInvariants`, so no further composition is
needed here. -/
-- blueprint.tex triviality:sylow (2) / foundations:inf-res — right-term colimit iso
noncomputable def layerInfResRightColimIso :
    colimit (layerInfResRight A n U) ≅ uSideColimConjInvariants A U n :=
  HasColimit.isoOfNatIso (layerInfResRightUSideIso A U n)
    ≪≫ uSideLayerInvariantsColimExchangeIso A U n

end USideColimConj

end CFT.ProfiniteCohomology
