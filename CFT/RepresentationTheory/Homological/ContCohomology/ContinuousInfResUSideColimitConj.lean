/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRightUSide

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimit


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

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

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
    TateCohomology.conjEndo (Rep.quotientToInvariants A (V : Subgroup G))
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
    TateCohomology.conjEndo_one, Category.id_comp, Iso.hom_inv_id]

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
    QuotientGroup.mk_mul, TateCohomology.conjEndo_mul]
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
  rw [uSideLayerConjEndo, TateCohomology.conjEndo_eq_id_of_mem _ _ _ hmem,
    Category.id_comp, Iso.hom_inv_id]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The layer quotient map `G ⧸ V' ↠ G ⧸ V` sends the class of `σ` to the class of `σ`
(`QuotientGroup.map_mk` at `MonoidHom.id`, with the `V' ≤ V` hypothesis in the spelling of the
layer lemmas, which `rw [QuotientGroup.map_mk]` does not match).  Used in
`uSideInflationMap_layerConjEndo`. -/
-- blueprint.tex triviality:sylow (2) — layer quotient map on classes
theorem quotientMap_id_mk {V' V : Subgroup G} [V'.Normal] [V.Normal] (h : V' ≤ V) (σ : G) :
    QuotientGroup.map V' V (MonoidHom.id G) h (σ : G ⧸ V') = (σ : G ⧸ V) :=
  rfl

/-- Conjugates of a commuting square commute: if `L ≫ c' = c ≫ L`, then the conjugates
`e₁.hom ≫ L ≫ e₂.inv`, `e₂.hom ≫ c' ≫ e₂.inv`, `e₁.hom ≫ c ≫ e₁.inv` satisfy the same relation.
The shape of `uSideInflationMap_layerConjEndo` (both maps are conjugated by
`finiteGroupCohomologyIso`). -/
theorem iso_conj_comm_of_comm {C : Type*} [Category C] {X X' Y Y' : C} (e₁ : X' ≅ X)
    (e₂ : Y' ≅ Y) (L : X ⟶ Y) (c : X ⟶ X) (c' : Y ⟶ Y) (w : L ≫ c' = c ≫ L) :
    (e₁.hom ≫ L ≫ e₂.inv) ≫ (e₂.hom ≫ c' ≫ e₂.inv)
      = (e₁.hom ≫ c ≫ e₁.inv) ≫ (e₁.hom ≫ L ≫ e₂.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% w]

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- `layerRangeInflMap_conjEndo_naturality` at the class of an element `σ : G`, with the
image `QuotientGroup.map V' V id h ↑σ` rewritten to `↑σ` (`quotientMap_id_mk`).  Its statement
names no `QuotientGroup.map`, so `uSideInflationMap_layerConjEndo` reads it without the
`V' ≤ V` vs `V' ≤ V.comap id` identification (a Mathlib-convention step, kept here). -/
-- blueprint.tex triviality:sylow (2) — conj-naturality of the layer inflation, at a class
theorem layerRangeInflMap_conjEndo_naturality_mk (σ : G) {V' V : OpenNormalSubgroup G}
    (h : (V' : Subgroup G) ≤ (V : Subgroup G)) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (V' : Subgroup G).Normal := V'.isNormal'
    haveI := layerHom_range_normal U V
    haveI := layerHom_range_normal U V'
    layerRangeInflMap A (↑U : Subgroup G) h n ≫
        TateCohomology.conjEndo (Rep.quotientToInvariants A (V' : Subgroup G))
          ((layerHom (↑U : Subgroup G) V').range) (σ : G ⧸ (V' : Subgroup G)) n
      = TateCohomology.conjEndo (Rep.quotientToInvariants A (V : Subgroup G))
            ((layerHom (↑U : Subgroup G) V).range) (σ : G ⧸ (V : Subgroup G)) n ≫
          layerRangeInflMap A (↑U : Subgroup G) h n := by
  have hcore := layerRangeInflMap_conjEndo_naturality A U h (σ : G ⧸ (V' : Subgroup G)) n
  rw [quotientMap_id_mk] at hcore
  exact hcore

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
  -- One application of the conjugation lemma: rewriting with the definitions' equation
  -- lemmas instead left a stored term whose `.implicit` check ran out of 4M heartbeats
  -- (the two spellings `(uSideLayerSystem …).obj (op V)` / `(forgetTopModuleCat k).obj …`
  -- of the layer value are reconciled inside every rewrite motive).
  exact iso_conj_comm_of_comm _ _ _ _ _ (layerRangeInflMap_conjEndo_naturality_mk A U n σ h)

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
      (TateCohomology.conjQuotientRepresentation (Rep.quotientToInvariants A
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
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.val) := by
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
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.val)
      = (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv x.val := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  have hx := (Representation.mem_invariants _ x.val).1 x.property
    ((σ : G ⧸ (V.obj.unop : Subgroup G)) :
      (G ⧸ (V.obj.unop : Subgroup G)) ⧸ (layerHom (↑U : Subgroup G) V.obj.unop).range)
  rw [TateCohomology.conjQuotientRepresentation_mk] at hx
  simp only [uSideLayerConjEndo, ModuleCat.comp_apply]
  rw [Iso.inv_hom_id_apply]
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
the residual `(G/V)/(U/V)`-conjugation (`TateCohomology.res_mem_invariantsHigher`,
the degree-`n` elementwise form of `res_comp_conjEndo`). -/
-- blueprint.tex foundations:conj (Prop. 1.29); triviality:sylow (2)
theorem res_layerHom_range_mem_invariants (V : LayerInfResIndexCat U)
    (w : groupCohomology (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) n) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (TateCohomology.res (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).hom w
      ∈ (TateCohomology.conjQuotientRepresentation (Rep.quotientToInvariants A
          (V.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  exact TateCohomology.res_mem_invariantsHigher (Rep.quotientToInvariants A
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
            rw [uSideLayerInvariantsSystem_map, uSideLayerInvariantsRightMap_apply_coe]
            -- colimit.w for the plain diagram
            have hw := congrFun (congrArg (fun m => m.hom)
              (colimit.w (uSideColimDiagram A U n) φ))
              ((finiteGroupCohomologyIso
                (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
                  (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.val)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
            rw [← hw]
            congr 1
            -- diagram.map φ = uSideInflationMap; simplify iso.hom (iso.inv x.1)
            rw [Functor.comp_map, uSideLayerSystem_map, uSideInflationMap]
            simp only [ObjectProperty.ι_obj, ModuleCat.comp_apply, Iso.inv_hom_id_apply] } }

omit [TotallyDisconnectedSpace G] in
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

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `LayerInfResIndexCat U` is thin: a full subcategory of the preorder
`(OpenNormalSubgroup G)ᵒᵖ`, so any two parallel morphisms agree. -/
-- blueprint.tex triviality:sylow (2) — the layer index is a preorder
theorem LayerInfResIndexCat.hom_ext {P Q : LayerInfResIndexCat U} (f g : P ⟶ Q) : f = g := by
  apply ObjectProperty.hom_ext
  exact Quiver.Hom.unop_inj.eq_iff.1
    ((homOfLE_leOfHom f.hom.unop).symm.trans (homOfLE_leOfHom g.hom.unop))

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
    ⟨Y, 𝟙 Y, by rw [LayerInfResIndexCat.hom_ext U f g]⟩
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
        (TateCohomology.conjQuotientRepresentation (Rep.quotientToInvariants A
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
    -- the components are `ofHom (invariants.subtype) ≫ iso.inv`
    change (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) Q.obj.unop).range).subtype
            (Rep.quotientToInvariants A (Q.obj.unop : Subgroup G))) n).inv
          ((uSideLayerInvariantsSystem A U n).map φ x).val
      = (uSideColimDiagram A U n).map φ
          ((finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) P.obj.unop).range).subtype
              (Rep.quotientToInvariants A (P.obj.unop : Subgroup G))) n).inv x.val)
    rw [uSideLayerInvariantsSystem_map, uSideLayerInvariantsRightMap_apply_coe,
      Functor.comp_map, uSideLayerSystem_map, uSideInflationMap]
    simp only [ObjectProperty.ι_obj, ModuleCat.comp_apply, Iso.inv_hom_id_apply]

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
    exact ⟨W, f, by rw [LayerInfResIndexCat.hom_ext U f g]; exact hfg⟩
  · rintro ⟨W, φ, hφ⟩
    exact (Concrete.colimit_rep_eq_iff_exists (uSideColimDiagram A U n) a b).mpr
      ⟨W, φ, φ, hφ⟩

/-! ### Surjectivity (epi) of the forward comparison map -- the descent crux -/

/-- The finite-group comparison iso `finiteGroupCohomologyIso` at the layer `W`, with its source
written as the diagram value `(uSideColimDiagram A U n).obj W` (definitionally the continuous layer
value).  Stating the descent lemmas through this relabel keeps every composite and application
typed by the diagram's own objects. -/
-- blueprint.tex triviality:sylow (2)
-- `@[implicit_reducible]`: a transparent wrapper — `finiteGroupCohomologyIso` itself, relabelled
-- on its source (the `haveI` only supplies a `Normal` instance).
@[implicit_reducible]
noncomputable def uSideColimLayerIso (W : LayerInfResIndexCat U) :
    haveI : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
    (uSideColimDiagram A U n).obj W ≅ groupCohomology (Rep.res
      ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
      (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n :=
  haveI : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  finiteGroupCohomologyIso (Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype
    (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))) n

omit [TotallyDisconnectedSpace G] in
/-- The component of the conjugation transformation at `W` is `conjEndo` conjugated by the layer
iso `uSideColimLayerIso`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideColimConjNatTrans_app_eq (σ : G) (W : LayerInfResIndexCat U) :
    haveI : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
    haveI := layerHom_range_normal U W.obj.unop
    (uSideColimConjNatTrans A U n σ).app W = (uSideColimLayerIso A U n W).hom ≫
      TateCohomology.conjEndo (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))
        ((layerHom (↑U : Subgroup G) W.obj.unop).range) (σ : G ⧸ (W.obj.unop : Subgroup G)) n ≫
      (uSideColimLayerIso A U n W).inv :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- `uSideLayerInvariantsToApex_apply`, read through the layer iso `uSideColimLayerIso`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsToApex_apply_layerIso (W : LayerInfResIndexCat U)
    (x : uSideLayerInvariantsObj A U n W) :
    (uSideLayerInvariantsToApex A U n W) x
      = colimit.ι (uSideColimDiagram A U n) W ((uSideColimLayerIso A U n W).inv x.val) :=
  uSideLayerInvariantsToApex_apply A U n W x

omit [TotallyDisconnectedSpace G] in
/-- The conjugation component at `W` is the identity for `u ∈ U`
(`uSideLayerConjEndo_eq_id_of_mem`). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideColimConjNatTrans_app_eq_id_of_mem (u : G) (hu : u ∈ (↑U : Subgroup G))
    (W : LayerInfResIndexCat U) :
    (uSideColimConjNatTrans A U n u).app W = 𝟙 _ :=
  uSideLayerConjEndo_eq_id_of_mem A U n u hu W.obj.unop

omit [TotallyDisconnectedSpace G] in
/-- A layer class fixed by the conjugation component at one representative of each coset of
`G ⧸ U` is fixed by every component (the transformations are multiplicative in `σ` and trivial
on `U`). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideColimConjNatTrans_app_fixed_of_fixed_reps (W : LayerInfResIndexCat U)
    (x : (uSideColimDiagram A U n).obj W)
    (σrep : G ⧸ (↑U : Subgroup G) → G)
    (hσrep : ∀ g, ((σrep g : G) : G ⧸ (↑U : Subgroup G)) = g)
    (hrep : ∀ g, (uSideColimConjNatTrans A U n (σrep g)).app W x = x) (σ : G) :
    (uSideColimConjNatTrans A U n σ).app W x = x := by
  set g := (σ : G ⧸ (↑U : Subgroup G)) with hg
  have hu : (σrep g)⁻¹ * σ ∈ (↑U : Subgroup G) := by
    rw [← QuotientGroup.eq, hσrep g, hg]
  rw [← mul_inv_cancel_left (σrep g) σ, uSideColimConjNatTrans_mul, NatTrans.comp_app,
    ModuleCat.comp_apply, uSideColimConjNatTrans_app_eq_id_of_mem A U n _ hu W,
    ModuleCat.id_apply, hrep g]

omit [TotallyDisconnectedSpace G] in
/-- **Finite common refinement in the layer diagram**: finitely many pairs of layer classes, each
identified after some transition, are all identified after one transition (the index is filtered
and thin). -/
-- blueprint.tex triviality:sylow (2)
theorem uSideColimDiagram_exists_common_refinement {ι : Type*} [Finite ι]
    (V : LayerInfResIndexCat U) (a b : ι → (uSideColimDiagram A U n).obj V)
    (h : ∀ i, ∃ (W' : LayerInfResIndexCat U) (φ : V ⟶ W'),
      (uSideColimDiagram A U n).map φ (a i) = (uSideColimDiagram A U n).map φ (b i)) :
    ∃ (W : LayerInfResIndexCat U) (ψ : V ⟶ W),
      ∀ i, (uSideColimDiagram A U n).map ψ (a i) = (uSideColimDiagram A U n).map ψ (b i) := by
  classical
  have := Fintype.ofFinite ι
  -- `Classical.skolem`, not `choose`: the `choose` term costs ~110 s in the `.implicit` re-check
  obtain ⟨Wf, hWf'⟩ := Classical.skolem.mp h
  obtain ⟨φf, hWf⟩ := Classical.skolem.mp hWf'
  let O : Finset (LayerInfResIndexCat U) := insert V (Finset.univ.image Wf)
  refine ⟨IsFiltered.sup O ∅, IsFiltered.toSup O ∅ (Finset.mem_insert_self V _), fun i => ?_⟩
  rw [LayerInfResIndexCat.hom_ext U (IsFiltered.toSup O ∅ (Finset.mem_insert_self V _))
    (φf i ≫ IsFiltered.toSup O ∅ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Wf
      (Finset.mem_univ i)))), Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, hWf i]

omit [TotallyDisconnectedSpace G] in
/-- **The invariant lift**: a layer class fixed by every conjugation component is the image of the
forward comparison map, on the colimit leg of its `(G/V)/(U/V)`-invariant image
`uSideColimLayerIso.hom x`. -/
-- blueprint.tex triviality:sylow (2)
theorem uSideLayerInvariantsColimForward_exists_of_fixed (W : LayerInfResIndexCat U)
    (x : (uSideColimDiagram A U n).obj W)
    (hfix : ∀ σ : G, (uSideColimConjNatTrans A U n σ).app W x = x) :
    ∃ z, ((uSideLayerInvariantsColimForward A U n) z).val
      = colimit.ι (uSideColimDiagram A U n) W x := by
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have := layerHom_range_normal U W.obj.unop
  have hinv : (uSideColimLayerIso A U n W).hom x ∈ (TateCohomology.conjQuotientRepresentation
      (Rep.quotientToInvariants A (W.obj.unop : Subgroup G))
      ((layerHom (↑U : Subgroup G) W.obj.unop).range) n).invariants := by
    rw [Representation.mem_invariants]
    intro c
    induction c using QuotientGroup.induction_on with | H t => ?_
    induction t using QuotientGroup.induction_on with | H σ => ?_
    rw [TateCohomology.conjQuotientRepresentation_mk]
    -- apply the iso to `hfix σ : iso.inv (conjEndo (iso.hom x)) = x` and cancel
    have h := congrArg (uSideColimLayerIso A U n W).hom (hfix σ)
    rwa [uSideColimConjNatTrans_app_eq, ModuleCat.comp_apply, ModuleCat.comp_apply,
      Iso.inv_hom_id_apply] at h
  refine ⟨colimit.ι (uSideLayerInvariantsSystem A U n) W ⟨_, hinv⟩, ?_⟩
  rw [uSideLayerInvariantsColimForward_ι]
  dsimp only
  rw [uSideLayerInvariantsToApex_apply_layerIso, Iso.hom_inv_id_apply]

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the forward comparison map** (deliverable of this node):
`uSideLayerInvariantsColimForward A U n` is surjective.  Combined with
injectivity (`uSideLayerInvariantsColimForward_injective`), this makes the
forward map of the finite-group-invariants / filtered-colimit exchange an
isomorphism. -/
-- blueprint.tex triviality:sylow (2) -- forward map is surjective (descent crux)
theorem uSideLayerInvariantsColimForward_surjective :
    Function.Surjective (uSideLayerInvariantsColimForward A U n).hom := by
  have : (↑U : Subgroup G).Normal := U.isNormal'
  intro y
  obtain ⟨V, x₀, hx₀⟩ := uSideColimDiagram_ι_jointly_surjective A U n y.val
  choose σrep hσrep using
    (fun g : G ⧸ (↑U : Subgroup G) => QuotientGroup.mk_surjective g)
  -- one witness layer per coset representative, refined to a common layer `W`
  obtain ⟨W, ψ, hψ⟩ := uSideColimDiagram_exists_common_refinement A U n V
    (fun g => (uSideColimConjNatTrans A U n (σrep g)).app V x₀) (fun _ => x₀) fun g => by
      apply (uSideColimDiagram_ι_eq_iff A U n V _ _).mp
      have hinv := (Representation.mem_invariants _ y.val).1 y.property (σrep g : G ⧸ (↑U : Subgroup
          G))
      rwa [uSideColimConjRepresentation_mk, ← hx₀, ← ModuleCat.comp_apply, ι_colimMap,
        ModuleCat.comp_apply] at hinv
  obtain ⟨z, hz⟩ := uSideLayerInvariantsColimForward_exists_of_fixed A U n W _
    (uSideColimConjNatTrans_app_fixed_of_fixed_reps A U n W _ σrep hσrep fun g => by
      rw [← ModuleCat.comp_apply, NatTrans.naturality, ModuleCat.comp_apply]
      exact hψ g)
  refine ⟨z, Subtype.ext (hz.trans ?_)⟩
  rw [← ModuleCat.comp_apply, colimit.w]
  exact hx₀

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

end ContinuousCohomology
