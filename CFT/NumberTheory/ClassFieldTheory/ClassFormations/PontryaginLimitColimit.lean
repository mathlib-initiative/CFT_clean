/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Pontryagin dual of the non-positive-degree profinite Tate limit as a colimit

This is the **transpose** of `PontryaginColimitLimit.lean` /
`finiteLayerPontryaginDualEquiv`, specialised to the general-`A`,
non-positive-degree (`j ≤ 0`) regime.

For a profinite group `G` and `A : Rep ℤ G` with `[Module.Finite ℤ A]` and a
degree `j ≤ 0`, the Tate cohomology `tateProfinite A j` is the *cofiltered
deflation limit* of the finite discrete layers `Ĥʲ(G/U, A^U)`
(`tateProfinite_of_nonpos`), carrying the profinite/compact topology
`aSideTopology A j` (`class-formations-8-3-2`).  Pontryagin duality turns this
cofiltered limit of finite discrete groups into the *filtered colimit* of the
layer duals — a discrete torsion abelian group:
`(lim_U Ĥʲ(G/U, A^U))^∨ ≅ colim_U (Ĥʲ(G/U, A^U))^∨`.

This module builds the target colimit diagram
`layerPontryaginDualFunctor A j hj : (OpenNormalSubgroup G)ᵒᵖ ⥤ CommGrp` — the
Pontryagin dual of the deflation layers, running on the *opposite* poset because
dualization reverses the deflation transition arrows — and *states* the
comparison equivalence `tateProfiniteLayerPontryaginDualEquiv` as a
`ContinuousMulEquiv`, with its proof deferred to `class-formations-8-3-1-2-1`.

The proof (a continuous character of the profinite/compact limit factors through
some finite quotient `tateProfiniteπ A j hj U`, hence comes from a layer dual;
faithfulness / joint separation is the profinite Pontryagin-duality input of
`PontryaginSeparation.lean`) is the transpose of
`finiteLayerPontryaginDualComparison_injective` /
`finiteLayerPontryaginDualComparison_surjective`.

All decls carry the anchor `blueprint.tex cf:nakayama-tate-profinite (dual-of-limit
reconciliation, j ≤ 0)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite TateCohomology
open ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G) [Module.Finite ℤ A]

/-! ## Discrete/finite topology on the deflation layers -/

section Layers

variable (j : ℤ) (hj : j ≤ 0)

/-- Discrete topology on the multiplicative form of the deflation layer
`Ĥʲ(G/U, A^U)` (`j ≤ 0`). -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
instance instTopDeflationLayer (U : OpenNormalSubgroup G) :
    TopologicalSpace (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)) := ⊥

-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
instance instDiscreteDeflationLayer (U : OpenNormalSubgroup G) :
    DiscreteTopology (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)) := ⟨rfl⟩

-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
instance instFiniteDeflationLayer (U : OpenNormalSubgroup G) :
    Finite ↥((tateProfiniteDiagram A j hj).obj U) :=
  finite_tateProfiniteLayer A U j

end Layers

/-! ## The covariant dual diagram on the opposite poset -/

/-- **The dual deflation-layer diagram** `U ↦ (Ĥʲ(G/U, A^U))^∨` as a covariant
functor `(OpenNormalSubgroup G)ᵒᵖ ⥤ AddCommGrpCat`.  Each value is the (additive
form of the) Pontryagin dual of the finite discrete deflation layer
`Ĥʲ(G/U, A^U)`; a morphism in the opposite poset (`op V ⟶ op U`, i.e. `U ≤ V`) is
sent to `PontryaginDual.map` of the deflation transition `layer(U) ⟶ layer(V)`,
dualization reversing the arrow so the dual diagram is covariant on
`(OpenNormalSubgroup G)ᵒᵖ`.  The additive form (`Additive` + `MonoidHom.toAdditive`)
is used so that the target category `AddCommGrpCat` has all filtered colimits.

This is the transpose of `finiteLayerPontryaginDualFunctor`: there the primal was
the inflation colimit (indexed by `(OpenNormalSubgroup G)ᵒᵖ`) and the dual ran on
`OpenNormalSubgroup G`; here the primal is the deflation limit (indexed by
`OpenNormalSubgroup G`) and the dual runs on `(OpenNormalSubgroup G)ᵒᵖ`.  Its
filtered colimit is the Pontryagin dual of `tateProfinite A j`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `Functor.mk` of `AddCommGrpCat.of`/`PontryaginDual.map` of known maps.
@[implicit_reducible]
noncomputable def layerPontryaginDualFunctor (j : ℤ) (hj : j ≤ 0) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of
    (Additive (PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj X.unop))))
  map {X Y} f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive
      (PontryaginDual.map
        (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.unop))).toMonoidHom)
  -- `refine AddCommGrpCat.ext`, not `ext`: `ext` keeps re-applying an `Additive` ext lemma on
  -- the `Additive (PontryaginDual …)` carrier and overflows the default `maxRecDepth`.
  map_id X := by
    refine AddCommGrpCat.ext fun x => ?_
    rw [AddCommGrpCat.ofHom_apply, CategoryTheory.id_apply, MonoidHom.toAdditive_apply_apply]
    refine Additive.toMul.injective (PontryaginDual.ext fun y => ?_)
    rw [toMul_ofMul, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      PontryaginDual.map_apply]
    simp only [unop_id, CategoryTheory.Functor.map_id, layerHomToMulCont_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, ofAdd_toAdd]
  map_comp {X Y Z} f g := by
    refine AddCommGrpCat.ext fun x => ?_
    rw [AddCommGrpCat.ofHom_apply, AddCommGrpCat.comp_apply, AddCommGrpCat.ofHom_apply,
      AddCommGrpCat.ofHom_apply, MonoidHom.toAdditive_apply_apply,
      MonoidHom.toAdditive_apply_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul]
    refine Additive.toMul.injective (PontryaginDual.ext fun y => ?_)
    simp only [toMul_ofMul, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      PontryaginDual.map_apply, unop_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      layerHomToMulCont_apply, LinearMap.coe_comp, Function.comp_apply, toAdd_ofAdd]

/-! ## The comparison cocone and map `colim_U (Ĥʲ(G/U,Aᵁ))^∨ → (Ĥʲ(G,A))^∨` -/

omit [TotallyDisconnectedSpace G] in
/-- Continuity of the layer projection `tateProfiniteπ A j hj U` for the
degree-split module-side topology `aSideTopology A j` (`j ≤ 0`).  Reduces to
`tateProfiniteπ_continuous_aSide` (`class-formations-8-3-1-2-1-1`) via the
degree-split reduction `aSideTopology A j = aSideTopologyNonpos A j hj`
(`dif_pos hj`). -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem tateProfiniteπ_continuous_aSideTopology (j : ℤ) (hj : j ≤ 0)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (aSideTopology A j)
      (⊥ : TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U))
      (tateProfiniteπ A j hj U) := by
  rw [show aSideTopology A j = aSideTopologyNonpos A j hj from dite_eq_left hj]
  exact tateProfiniteπ_continuous_aSide A j hj U

/-- The limit projection `tateProfiniteπ A j hj U : Ĥʲ(G,A) → Ĥʲ(G/U, Aᵁ)` as a
**continuous multiplicative homomorphism** from the compact
`Multiplicative ↥(tateProfinite A j)` (with `aSideTopology A j`) into the discrete
layer `Multiplicative ↥(Ĥʲ(G/U, Aᵁ))`.  Continuity is
`tateProfiniteπ_continuous_aSideTopology`.  This is the transpose ingredient of
`layerHomToMulCont` (`PontryaginColimitLimit.lean`): there the source is discrete
and continuity is automatic; here the source is the *compact* limit, so genuine
continuity of the projection is needed. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- a `ContinuousMonoidHom` literal of a known map.
@[implicit_reducible]
noncomputable def tateProfiniteπMulCont (j : ℤ) (hj : j ≤ 0) (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    ContinuousMonoidHom (Multiplicative ↥(tateProfinite A j))
      (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  { toMonoidHom :=
      AddMonoidHom.toMultiplicative (tateProfiniteπ A j hj U).hom.toAddMonoidHom
    continuous_toFun := tateProfiniteπ_continuous_aSideTopology A j hj U }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem tateProfiniteπMulCont_apply (j : ℤ) (hj : j ≤ 0)
    (U : OpenNormalSubgroup G) (v : Multiplicative ↥(tateProfinite A j)) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    tateProfiniteπMulCont A j hj U v
      = Multiplicative.ofAdd ((tateProfiniteπ A j hj U).hom (Multiplicative.toAdd v)) := rfl

/-- **The `U`-leg** `(Ĥʲ(G/U, Aᵁ))^∨ → (Ĥʲ(G,A))^∨` of the comparison cocone:
`PontryaginDual.map` of the continuous multiplicative projection
`tateProfiniteπMulCont A j hj U`.  This is the transpose of
`finiteLayerPontryaginDualLeg` (`PontryaginColimitLimit.lean`), going
`layer^∨ → limit^∨` (deflation-limit regime) rather than `colimit^∨ → layer^∨`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `PontryaginDual.map` of a known map.
@[implicit_reducible]
noncomputable def tateProfiniteLayerPontryaginDualLeg (j : ℤ) (hj : j ≤ 0)
    (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    ContinuousMonoidHom
      (PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)))
      (PontryaginDual (Multiplicative ↥(tateProfinite A j))) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  PontryaginDual.map (tateProfiniteπMulCont A j hj U)

/-- **The comparison cocone** under `layerPontryaginDualFunctor A j hj` (in
`AddCommGrpCat`) with apex `(Ĥʲ(G,A))^∨` (additive form).  Its legs are the
`Additive`/`MonoidHom.toAdditive` form of `tateProfiniteLayerPontryaginDualLeg`.
Cocone naturality is the dual of the limit-cone identity
`tateProfiniteπ_comp_transition` (transpose of the `colimit.w` step in
`finiteLayerPontryaginDualComparison`). -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `Cocone.mk` of known legs.
@[implicit_reducible]
noncomputable def tateProfiniteLayerPontryaginDualCocone (j : ℤ) (hj : j ≤ 0) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    Cocone (layerPontryaginDualFunctor A j hj) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  { pt := AddCommGrpCat.of
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A j))))
    ι :=
      { app := fun X => AddCommGrpCat.ofHom
          (MonoidHom.toAdditive
            (tateProfiniteLayerPontryaginDualLeg A j hj X.unop).toMonoidHom)
        naturality := by
          intro X Y f
          simp only [Functor.const_obj_map]
          ext x
          change Additive.ofMul ((tateProfiniteLayerPontryaginDualLeg A j hj Y.unop)
              (Additive.toMul (Additive.ofMul (PontryaginDual.map
                (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.unop))
                  (Additive.toMul x)))))
            = Additive.ofMul ((tateProfiniteLayerPontryaginDualLeg A j hj X.unop)
                (Additive.toMul x))
          refine congrArg Additive.ofMul (PontryaginDual.ext (fun y => ?_))
          -- reduce both sides to characters evaluated at layer elements
          simp only [toMul_ofMul, tateProfiniteLayerPontryaginDualLeg,
            PontryaginDual.map_apply]
          congr 1
          -- goal: `layerHomToMulCont transition (πMul Y y) = πMul X y`,
          -- i.e. the cone identity `transition ∘ π_Y = π_X`.
          simp only [tateProfiniteπMulCont_apply, layerHomToMulCont_apply]
          refine congrArg Multiplicative.ofAdd ?_
          have hcone := tateProfiniteπ_comp_transition A j hj
            (V := Y.unop) (U := X.unop) (leOfHom f.unop)
          have hcone' := DFunLike.congr_fun
            (congrArg ModuleCat.Hom.hom hcone) (Multiplicative.toAdd y)
          simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hcone'
          exact hcone' } }

/-- **The comparison map** `colim_U (Ĥʲ(G/U,Aᵁ))^∨ → (Ĥʲ(G,A))^∨`
(`class-formations-8-3-1-2-1-2`): the additive group homomorphism obtained from
the colimit universal property applied to `tateProfiniteLayerPontryaginDualCocone`.
This is the transpose of `finiteLayerPontryaginDualComparison`: there the compact
group is the *target* and the map is a `ProfiniteGrp` limit cone; here the compact
group is the *source* of the characters and the map is a colimit descent. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `colimit.desc` of a known cocone.
@[implicit_reducible]
noncomputable def tateProfiniteLayerPontryaginDualComparison (j : ℤ) (hj : j ≤ 0) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    colimit (layerPontryaginDualFunctor A j hj) ⟶
      AddCommGrpCat.of (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A j)))) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  colimit.desc (layerPontryaginDualFunctor A j hj)
    (tateProfiniteLayerPontryaginDualCocone A j hj)

omit [TotallyDisconnectedSpace G] in
/-- **Value of the comparison on a colimit inclusion.**  On the image of
`colimit.ι (layerPontryaginDualFunctor A j hj) X` the comparison map is the
corresponding layer-dual leg `tateProfiniteLayerPontryaginDualLeg A j hj X.unop`
(the `PontryaginDual.map (tateProfiniteπ …)` character).  This is the analogue of
`finiteLayerPontryaginDualFunctor_map_apply` / `descHom_colimitLayerιHom`, and is
the computation the injectivity/surjectivity children
(`class-formations-8-3-1-2-1-{3,4}`) consume. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
@[simp] theorem tateProfiniteLayerPontryaginDualComparison_ι_apply (j : ℤ) (hj : j ≤ 0)
    (X : (OpenNormalSubgroup G)ᵒᵖ)
    (z : ↥((layerPontryaginDualFunctor A j hj).obj X)) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    (tateProfiniteLayerPontryaginDualComparison A j hj)
        ((colimit.ι (layerPontryaginDualFunctor A j hj) X) z)
      = Additive.ofMul ((tateProfiniteLayerPontryaginDualLeg A j hj X.unop)
          (Additive.toMul z)) := by
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have key : (colimit.ι (layerPontryaginDualFunctor A j hj) X ≫
      tateProfiniteLayerPontryaginDualComparison A j hj)
      = (tateProfiniteLayerPontryaginDualCocone A j hj).ι.app X :=
    colimit.ι_desc (tateProfiniteLayerPontryaginDualCocone A j hj) X
  have hz := ConcreteCategory.congr_hom key z
  rw [ConcreteCategory.comp_apply] at hz
  rw [hz]
  rfl

/-! ## Injectivity of the comparison map -/

/-- **The eventual range of a cofiltered system of finite nonempty types is hit by
the limit sections.** For `FT : J ⥤ Type` over a cofiltered index category with
every fibre finite and nonempty, every element of the eventual range at `U` is the
`U`-value of some section. Proof: `FT` is Mittag-Leffler (finite fibres,
`isMittagLeffler_of_exists_finite_range`), so `toEventualRanges` is a cofiltered
system of finite nonempty types with *surjective* transitions
(`surjective_toEventualRanges`, `toEventualRanges_nonempty`); its section
projection is therefore surjective (`eval_section_surjective_of_surjective`,
König), and `toEventualRangesSectionsEquiv` transports that section (with the same
value at `U`) back to a section of `FT`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem eventualRange_subset_range_sectionEval {J : Type} [SmallCategory J]
    [IsCofilteredOrEmpty J] (FT : J ⥤ Type) [∀ V : J, Finite (FT.obj V)]
    [∀ V : J, Nonempty (FT.obj V)] (U : J) :
    FT.eventualRange U ⊆ Set.range (fun s : FT.sections => s.val U) := by
  classical
  have hML : FT.IsMittagLeffler :=
    Functor.isMittagLeffler_of_exists_finite_range (F := FT)
      (fun V => ⟨V, 𝟙 V, Set.finite_range _⟩)
  have hnee : ∀ V : J, Nonempty (FT.toEventualRanges.obj V) :=
    fun V => FT.toEventualRanges_nonempty hML V
  have hsur : ∀ ⦃i k : J⦄ (g : i ⟶ k), Function.Surjective (FT.toEventualRanges.map g) :=
    fun _ _ g => FT.surjective_toEventualRanges hML g
  intro y hy
  obtain ⟨t, ht⟩ :=
    FT.toEventualRanges.eval_section_surjective_of_surjective hsur U ⟨y, hy⟩
  have hb : t.val U = ⟨y, hy⟩ := ht
  exact ⟨FT.toEventualRangesSectionsEquiv t, by
    change (t.val U).val = y
    rw [hb]⟩

omit [TotallyDisconnectedSpace G] in
/-- **Injectivity of the comparison map** (`class-formations-8-3-1-2-1-3`,
reproved for `class-formations-8-3-1-2-1-7` via the *unconditional*
Mittag-Leffler route — NOT via the refuted deflation-transition surjectivity).

The colimit `colim_U (Ĥʲ(G/U,Aᵁ))^∨` is filtered, so any class is represented on a
single layer dual `colimit.ι X ψ`; the comparison sends it to `ψ ∘ (tateProfiniteπ
X.unop)`.  Suppose this pulled-back character is the zero character, i.e. `ψ`
vanishes on the *image* of the limit projection `tateProfiniteπ A j hj X.unop`.

The projection image of a cofiltered limit of **finite** groups is its *stable
image* (Mittag-Leffler): the finite deflation inverse system `FT` is Mittag-Leffler
(`Functor.isMittagLeffler_of_exists_finite_range`, since each layer is finite), so
`image(tateProfiniteπ X.unop) = eventualRange FT X.unop = range (FT.map f)` for
some transition `f : W ⟶ X.unop` (`isMittagLeffler_iff_eventualRange`).  Hence `ψ`
vanishes on `range(transition_{W → X.unop})`, i.e. `PontryaginDual.map` of that
deflation transition sends `ψ` to `0`; that dual map is exactly the colimit
transition `(layerPontryaginDualFunctor A j hj).map f.op`, so
`colimit.ι X ψ = colimit.ι W 0 = 0` in the filtered colimit.

This route uses NO surjectivity of the deflation transitions
(`tateProfiniteTransition_surjective` was REFUTED in negative degrees — see
`class-formations-8-3-1-2-1-6-1` — and has been removed); it only uses finiteness
of the layers, which holds for `[Module.Finite ℤ A]`.  Deferred to
`class-formations-8-3-1-2-1-7-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem tateProfiniteLayerPontryaginDualComparison_injective (j : ℤ) (hj : j ≤ 0) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    Function.Injective (tateProfiniteLayerPontryaginDualComparison A j hj) := by
  -- Length (78 lines; PORT_STANDARD rule 7): necessary — the Mittag-Leffler argument has four
  -- genuine steps (forget preserves the limit; the character vanishes on the projection image;
  -- that image is a transition range; the colimit class dies at that stage). The reusable pieces
  -- are already extracted (`eventualRange_subset_range_sectionEval`,
  -- `tateProfiniteLayerPontryaginDualComparison_ι_apply`, `tateProfiniteTransportGrp`); what
  -- remains is glue specific to this diagram. Strategy direct, not circular.
  classical
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have : IsCofiltered (OpenNormalSubgroup G) :=
    { __ := (inferInstance : IsCofilteredOrEmpty (OpenNormalSubgroup G))
      nonempty := inferInstance }
  set F := tateProfiniteFiniteDiagram A j hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  have hpres : PreservesLimit F (forget ProfiniteGrp) := by
    have h1 : PreservesLimit F (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
      HasForget₂.forget_comp
    rwa [e] at h1
  have := hpres
  let tP := isLimitOfPreserves (forget ProfiniteGrp) (limit.isLimit F)
  let sP := Types.isLimitEquivSections tP
  set FT := F ⋙ forget ProfiniteGrp with hFT
  have hfinFT : ∀ V : OpenNormalSubgroup G, Finite (FT.obj V) := fun V =>
    (finite_tateProfiniteLayer A V j : Finite ↥((tateProfiniteDiagram A j hj).obj V))
  have hneFT : ∀ V : OpenNormalSubgroup G, Nonempty (FT.obj V) := fun V =>
    ⟨Multiplicative.ofAdd (0 : ↥((tateProfiniteDiagram A j hj).obj V))⟩
  refine (injective_iff_map_eq_zero (tateProfiniteLayerPontryaginDualComparison A j hj).hom).2 ?_
  intro x hx
  obtain ⟨X, u, hu⟩ := Concrete.colimit_exists_rep (layerPontryaginDualFunctor A j hj) x
  subst hu
  have hx' : tateProfiniteLayerPontryaginDualComparison A j hj
      ((colimit.ι (layerPontryaginDualFunctor A j hj) X) u) = 0 := hx
  rw [tateProfiniteLayerPontryaginDualComparison_ι_apply] at hx'
  set ψ : PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj X.unop)) :=
    Additive.toMul u with hψ
  have h1 := congrArg Additive.toMul hx'
  rw [toMul_ofMul, toMul_zero] at h1
  have hvanish_raw : ∀ w : ↥(tateProfinite A j),
      ψ (Multiplicative.ofAdd ((tateProfiniteπ A j hj X.unop).hom w)) = 1 := by
    intro w
    have hw := DFunLike.congr_fun h1 (Multiplicative.ofAdd w)
    simp only [tateProfiniteLayerPontryaginDualLeg, PontryaginDual.map_apply,
      tateProfiniteπMulCont_apply, toAdd_ofAdd, PontryaginDual.one_apply] at hw
    exact hw
  have hvanish : ∀ a : ↥(limit F), ψ (limit.π F X.unop a) = 1 := by
    intro a
    have hpi := (tateProfiniteTransportGrp A j hj).π_apply X.unop a
    rw [← hpi]
    exact hvanish_raw ((tateProfiniteTransportGrp A j hj).addEquiv (Additive.ofMul a))
  have hev0 : ∀ z, z ∈ FT.eventualRange X.unop → ψ z = 1 := by
    intro z hz
    obtain ⟨s, hs⟩ := eventualRange_subset_range_sectionEval FT X.unop hz
    have hz' : z = limit.π F X.unop (sP.symm s) := by
      have h := Types.isLimitEquivSections_apply tP X.unop (sP.symm s)
      rw [sP.apply_symm_apply] at h
      rw [← hs]; exact h
    rw [hz']
    exact hvanish (sP.symm s)
  have hML : FT.IsMittagLeffler :=
    Functor.isMittagLeffler_of_exists_finite_range (F := FT)
      (fun V => ⟨V, 𝟙 V, Set.finite_range _⟩)
  obtain ⟨W, f, hWf⟩ := (Functor.isMittagLeffler_iff_eventualRange FT).1 hML X.unop
  have hf0 : ∀ y : FT.obj W, ψ (FT.map f y) = 1 := by
    intro y
    exact hev0 (FT.map f y) (hWf.ge (Set.mem_range_self y))
  have hchar : PontryaginDual.map
      (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.op.unop)) ψ = 1 := by
    refine PontryaginDual.ext (fun y => ?_)
    rw [PontryaginDual.map_apply, PontryaginDual.one_apply]
    exact hf0 y
  have hmap0 : ((layerPontryaginDualFunctor A j hj).map f.op) u = 0 := by
    change Additive.ofMul (PontryaginDual.map
      (layerHomToMulCont ((tateProfiniteDiagram A j hj).map f.op.unop)) ψ) = 0
    rw [hchar, ofMul_one]
  have hcolim : colimit.ι (layerPontryaginDualFunctor A j hj) (Opposite.op W)
        (((layerPontryaginDualFunctor A j hj).map f.op) u)
      = colimit.ι (layerPontryaginDualFunctor A j hj) X u := by
    have hw := ConcreteCategory.congr_hom
      (colimit.w (layerPontryaginDualFunctor A j hj) f.op) u
    rwa [ConcreteCategory.comp_apply] at hw
  rw [← hcolim, hmap0, map_zero]

/-! ## Surjectivity of the comparison map -/

omit [TotallyDisconnectedSpace G] in
/-- **Analytic step: a continuous character of the compact limit is trivial on an
open subgroup.**  For the profinite (compact, totally disconnected) topology
`aSideTopology A j` (`j ≤ 0`) on `Ĥʲ(G,A)`, any continuous character
`χ : (Multiplicative Ĥʲ(G,A))^∨` is trivial on some open subgroup `H`.

Proof.  `Circle` has no small subgroups: the centered arc `centeredArc (π/2)` is
an open neighbourhood of `1` containing no nontrivial subgroup
(`Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two`).  Its `χ`-preimage `V`
is open and contains `1`, so by
`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` (compact totally
disconnected group) it contains an open normal subgroup `H`.  For `w ∈ H` every
power `wⁿ ∈ H ⊆ V`, so `χ(w)ⁿ ∈ centeredArc (π/2)` for all `n`, forcing
`χ(w) = 1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem tateProfiniteChar_trivial_openSubgroup (j : ℤ) (hj : j ≤ 0)
    (χ : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
         PontryaginDual (Multiplicative ↥(tateProfinite A j))) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    ∃ H : OpenSubgroup (Multiplicative ↥(tateProfinite A j)),
      ∀ w : Multiplicative ↥(tateProfinite A j), w ∈ H → χ w = 1 := by
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have htop : aSideTopology A j = aSideTopologyNonpos A j hj := dite_eq_left hj
  have hcs : @CompactSpace ↥(tateProfinite A j) (aSideTopology A j) := by
    rw [htop]; exact compactSpace_aSide A j hj
  have htg : IsTopologicalAddGroup ↥(tateProfinite A j) :=
    isTopologicalAddGroup_aSideTopology A j
  have htd : @TotallyDisconnectedSpace ↥(tateProfinite A j) (aSideTopology A j) := by
    rw [htop]; exact totallyDisconnectedSpace_tateProfiniteOfGrp (aSideAddEquiv A j hj)
  set V : Set (Multiplicative ↥(tateProfinite A j)) :=
    χ ⁻¹' (Circle.centeredArc (Real.pi / 2)) with hV
  have hVopen : IsOpen V := (Circle.isOpen_centeredArc _).preimage χ.continuous
  have hπ2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have h1arc : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc hπ2, Circle.arg_eq_zero.mpr rfl, abs_zero]
    linarith [Real.pi_pos]
  have h1V : (1 : Multiplicative ↥(tateProfinite A j)) ∈ V := by
    simp only [hV, Set.mem_preimage, map_one]; exact h1arc
  obtain ⟨H, hHV⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := Multiplicative ↥(tateProfinite A j)) hVopen h1V
  refine ⟨H.toOpenSubgroup, fun w hw => ?_⟩
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  have hwn : w ^ n ∈ H := pow_mem hw n
  have hVn : (w ^ n) ∈ V := hHV hwn
  have : χ (w ^ n) ∈ Circle.centeredArc (Real.pi / 2) := hVn
  rwa [map_pow] at this

/-- **Kernels of the limit projections are a neighbourhood basis of `1`** in a
cofiltered `ProfiniteGrp` limit of finite groups.  For `F : J ⥤ ProfiniteGrp`
with `J` cofiltered and every layer `F.obj U` finite (hence discrete), any open
set `N ∋ 1` of the cofiltered limit `limit F` contains the kernel
`{x | limit.π F U x = 1}` of some layer projection.

Proof: a basic open of the ambient product `∏_U F.obj U` fixes finitely many
coordinates `U₁,…,Uₙ`; by cofilteredness pick a morphism `U₀ ⟶ Uᵢ` for each `i`,
and the cone identity `limit.π F U₀ ≫ F.map (U₀ ⟶ Uᵢ) = limit.π F Uᵢ` forces every
element of `ker (limit.π F U₀)` to have trivial `Uᵢ`-coordinate, so
`ker (limit.π F U₀) ⊆ N`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem limitπ_ker_nhds_basis {J : Type} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ ProfiniteGrp.{0}) [∀ U : J, Finite ↥(F.obj U)]
    {N : Set ↥(limit F)} (hN : IsOpen N) (h1 : (1 : ↥(limit F)) ∈ N) :
    ∃ U : J, ∀ x : ↥(limit F), (limit.π F U) x = 1 → x ∈ N := by
  -- Length (61 lines; PORT_STANDARD rule 7): necessary — this already is the extracted general
  -- lemma (any cofiltered `ProfiniteGrp` limit of finite groups); the body is the
  -- product-topology basic-open computation plus one cofiltered lower bound, with no construction
  -- to fix. Mathlib has no such lemma at this pin (only
  -- `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`, which does not name the
  -- projections). Strategy direct, not circular.
  classical
  -- Identify `limit F` with the explicit `ProfiniteGrp.limitCone`.
  let t : Limits.LimitCone F := ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let iso := limit.isoLimitCone t
  -- `iso.hom` as a homeomorphism `limit F ≃ₜ (limitCone F).pt`.
  let homeo : ↥(limit F) ≃ₜ ↥((ProfiniteGrp.limitCone F).pt) :=
    { toFun := iso.hom
      invFun := iso.inv
      left_inv := fun x => by
        have hx := ProfiniteGrp.comp_apply iso.hom iso.inv x
        rw [iso.hom_inv_id, ProfiniteGrp.id_apply] at hx
        exact hx.symm
      right_inv := fun y => by
        have hy := ProfiniteGrp.comp_apply iso.inv iso.hom y
        rw [iso.inv_hom_id, ProfiniteGrp.id_apply] at hy
        exact hy.symm
      continuous_toFun := (ProfiniteGrp.Hom.hom iso.hom).continuous
      continuous_invFun := (ProfiniteGrp.Hom.hom iso.inv).continuous }
  -- The coordinate map into the ambient product.
  let Q : ↥(limit F) → ∀ U : J, ↥((F ⋙ forget₂ ProfiniteGrp Profinite).obj U) :=
    fun x => (iso.hom x).val
  -- `Q` reads off the layer projections.
  have hQ : ∀ (x : ↥(limit F)) (U : J), Q x U = (limit.π F U) x := by
    intro x U
    have hπ := congrFun (congrArg
      (fun m : (limit F ⟶ F.obj U) => ⇑(ProfiniteGrp.Hom.hom m))
        (limit.isoLimitCone_hom_π t U)) x
    simp only [ProfiniteGrp.comp_apply] at hπ
    exact hπ
  -- `Q` is inducing (subtype-val after the homeomorphism).
  have hind : Topology.IsInducing Q :=
    Topology.IsInducing.subtypeVal.comp homeo.isInducing
  -- Transport `N` to an open set of the product.
  obtain ⟨O, hOopen, hON⟩ := hind.isOpen_iff.mp hN
  have h1O : Q (1 : ↥(limit F)) ∈ O := by
    have h1' : (1 : ↥(limit F)) ∈ Q ⁻¹' O := by rw [hON]; exact h1
    exact h1'
  -- A basic open box around `Q 1`.
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hOopen (Q 1) h1O
  -- Cofilteredness: an object `U₀` with a morphism to each coordinate in `I`.
  obtain ⟨U₀, hU₀⟩ := IsCofiltered.inf_objs_exists I
  refine ⟨U₀, fun x hx => ?_⟩
  rw [← hON]
  change Q x ∈ O
  apply hpi
  rw [Set.mem_pi]
  intro a ha
  obtain ⟨m⟩ := hU₀ ha
  have hwa : limit.π F U₀ ≫ F.map m = limit.π F a := limit.w F m
  have hxa : (limit.π F a) x = (1 : ↥(F.obj a)) := by
    calc (limit.π F a) x
        = (limit.π F U₀ ≫ F.map m) x := by rw [hwa]
      _ = (F.map m) ((limit.π F U₀) x) := ProfiniteGrp.comp_apply _ _ x
      _ = (F.map m) (1 : ↥(F.obj U₀)) := by rw [hx]
      _ = 1 := map_one (ProfiniteGrp.Hom.hom (F.map m))
  have h1a : (limit.π F a) (1 : ↥(limit F)) = (1 : ↥(F.obj a)) :=
    map_one (ProfiniteGrp.Hom.hom (limit.π F a))
  have hone : Q x a = Q (1 : ↥(limit F)) a := by rw [hQ, hQ, hxa, h1a]
  have h1ua : Q (1 : ↥(limit F)) a ∈ u a := (hu a ha).2
  rw [hone]
  exact h1ua

omit [TotallyDisconnectedSpace G] in
/-- **Cofinality of the layer-projection kernels among open neighbourhoods of `1`.**
For the profinite topology `aSideTopology A j` (`j ≤ 0`) on `Ĥʲ(G,A)`, the kernels
`ker (tateProfiniteπ A j hj U)` form a neighbourhood basis of `0`: every open set
`W ∋ 1` in `Multiplicative Ĥʲ(G,A)` contains `Multiplicative.ofAdd '' ker(π_U)` for
a small enough `U`.  This is the structural half of the factorisation of a
character through a finite quotient. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem tateProfiniteπ_ker_cofinal (j : ℤ) (hj : j ≤ 0)
    (W : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
         Set (Multiplicative ↥(tateProfinite A j)))
    (hW : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j; IsOpen W)
    (hW1 : (1 : Multiplicative ↥(tateProfinite A j)) ∈ W) :
    ∃ U : OpenNormalSubgroup G, ∀ x : ↥(tateProfinite A j),
      (tateProfiniteπ A j hj U).hom x = 0 → Multiplicative.ofAdd x ∈ W := by
  -- Length (48 lines; PORT_STANDARD rule 7): necessary — transport of `W` along
  -- `aSideAddEquiv` (continuous by `tateProfiniteHomeomorphOfGrp`) to the cofiltered limit,
  -- then the general `limitπ_ker_nhds_basis` (extracted above) and back; the transport
  -- bookkeeping is the length.
  -- Strategy direct, not circular.
  classical
  have htop : aSideTopology A j = aSideTopologyNonpos A j hj := dite_eq_left hj
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopologyNonpos A j hj
  have hW' : IsOpen W := by
    have h := hW
    rwa [htop] at h
  have : Nonempty (OpenNormalSubgroup G) := inferInstance
  have : IsCofiltered (OpenNormalSubgroup G) :=
    { __ := (inferInstance : IsCofilteredOrEmpty (OpenNormalSubgroup G))
      nonempty := inferInstance }
  set F := tateProfiniteFiniteDiagram A j hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  have hfin : ∀ U : OpenNormalSubgroup G, Finite ↥(F.obj U) := fun U =>
    (finite_tateProfiniteLayer A U j : Finite ↥((tateProfiniteDiagram A j hj).obj U))
  -- continuity of the transport equivalence into the (transported) profinite topology
  have hcont_e : Continuous (⇑(aSideAddEquiv A j hj)) :=
    (tateProfiniteHomeomorphOfGrp (aSideAddEquiv A j hj)).symm.continuous
  -- The neighbourhood `N ∋ 1` in the limit, pulled back from `W`.
  have hρ : Continuous (fun y : ↥(limit F) =>
      Multiplicative.ofAdd (aSideAddEquiv A j hj (Additive.ofMul y))) :=
    continuous_ofAdd.comp (hcont_e.comp continuous_ofMul)
  have hNopen : IsOpen {y : ↥(limit F) |
      Multiplicative.ofAdd (aSideAddEquiv A j hj (Additive.ofMul y)) ∈ W} :=
    hW'.preimage hρ
  have h0 : aSideAddEquiv A j hj (Additive.ofMul (1 : ↥(limit F))) = 0 := by
    change aSideAddEquiv A j hj (0 : Additive ↥(tateProfiniteProfiniteGrp A j hj)) = 0
    exact map_zero _
  have h1N : (1 : ↥(limit F)) ∈ {y : ↥(limit F) |
      Multiplicative.ofAdd (aSideAddEquiv A j hj (Additive.ofMul y)) ∈ W} := by
    change Multiplicative.ofAdd (aSideAddEquiv A j hj
      (Additive.ofMul (1 : ↥(limit F)))) ∈ W
    rw [h0]
    exact hW1
  obtain ⟨U, hU⟩ := limitπ_ker_nhds_basis F hNopen h1N
  refine ⟨U, fun x hx => ?_⟩
  have hx' : (tateProfiniteπ A j hj U) x = 0 := hx
  have heq := tateProfiniteπ_eq_limitπ_Grp A j hj U x
  have hqy := heq ▸ hx'
  let z : ↥(limit F) :=
    Additive.toMul ((tateProfiniteTransportGrp A j hj).addEquiv.symm x)
  have hyW := hU z hqy
  simp only [Set.mem_ofPred_eq] at hyW
  have key : aSideAddEquiv A j hj (Additive.ofMul z) = x := by
    change aSideAddEquiv A j hj (Additive.ofMul (Additive.toMul
      ((tateProfiniteTransportGrp A j hj).addEquiv.symm x))) = x
    rw [ofMul_toMul]
    exact (tateProfiniteTransportGrp A j hj).addEquiv.apply_symm_apply x
  rw [key] at hyW
  exact hyW

/-- **Character extension through a finite quotient.**  If a `Circle`-valued
character `χ : M →* Circle` is trivial on the kernel of a homomorphism
`f : M →* N` into a *finite* abelian group `N`, then it factors and extends to a
character `ψ : N →* Circle` with `ψ ∘ f = χ`.  Concretely `χ` descends to a
character of the finite image `f.range ≤ N` (`χ` being trivial on `ker f`), and
that character extends to all of `N` because `Circle` is a divisible — hence
injective — abelian group.  This is the algebraic core of the surjectivity of the
comparison map; it uses no surjectivity of `f`.

Proved (`class-formations-8-3-1-2-1-4-2`): factor `χ` through the finite image
`f.range` via `MonoidHom.liftOfSurjective` on the surjective corestriction, then
extend the resulting character of `f.range` to all of `N` using
`MonoidHom.restrict_surjective` (restriction of characters into a group with
enough roots of unity is surjective; `Circle` has enough roots of unity). -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem circleChar_factor_extend {M N : Type*} [CommGroup M] [CommGroup N] [Finite N]
    (f : M →* N) (χ : M →* Circle) (h : ∀ m : M, f m = 1 → χ m = 1) :
    ∃ ψ : N →* Circle, ∀ m : M, ψ (f m) = χ m := by
  classical
  -- `N` is finite, so its exponent is nonzero; this powers the `Circle`
  -- enough-roots-of-unity instance used for the character extension below.
  have : NeZero (Monoid.exponent N) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  -- View `χ` as a `Circleˣ`-valued character (`Circle ≃* Circleˣ` via `toUnits`).
  set g : M →* Circleˣ := (toUnits (G := Circle)).toMonoidHom.comp χ with hg
  -- `g` is trivial on `ker (f.rangeRestrict) = ker f`, so it descends to the image.
  have hker : (f.rangeRestrict).ker ≤ g.ker := by
    intro m hm
    have hfm : f m = 1 :=
      MonoidHom.mem_ker.mp ((MonoidHom.ker_rangeRestrict f) ▸ hm)
    simp only [MonoidHom.mem_ker, hg, MonoidHom.comp_apply, h m hfm, map_one]
  -- Descend `g` to a character `φ` of the finite image subgroup `f.range ≤ N`.
  set φ : (f.range) →* Circleˣ :=
    (f.rangeRestrict.liftOfSurjective (f.rangeRestrict_surjective)) ⟨g, hker⟩ with hφ
  have hφg : ∀ m : M, φ (f.rangeRestrict m) = g m := fun m =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨g, hker⟩ m
  -- Extend `φ` from the subgroup `f.range` to all of the finite group `N`.
  -- `Circle` has enough roots of unity, so restriction of characters is surjective
  -- (`MonoidHom.restrict_surjective`); no surjectivity of `f` is used.
  -- BUMP: `MonoidHom.restrict` (domain restriction) is now `MonoidHom.domRestrict`;
  -- `MonoidHom.restrict_surjective` → `MonoidHom.domRestrict_surjective`.
  obtain ⟨Ψ, hΨ⟩ := MonoidHom.domRestrict_surjective (G := N) (M := Circle) f.range φ
  have hΨ' : Ψ.domRestrict f.range = φ := hΨ
  refine ⟨(toUnits (G := Circle)).symm.toMonoidHom.comp Ψ, fun m => ?_⟩
  have e1 : Ψ (f m) = φ (f.rangeRestrict m) := by
    have h2 := DFunLike.congr_fun hΨ' (f.rangeRestrict m)
    simpa only [MonoidHom.domRestrict_apply, MonoidHom.coe_rangeRestrict] using h2
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e1, hφg m, hg,
    MulEquiv.symm_apply_apply]

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the comparison map** `colim_U (Ĥʲ(G/U,Aᵁ))^∨ → (Ĥʲ(G,A))^∨`
(`class-formations-8-3-1-2-1-4`).  Every continuous character `χ` of the compact
limit `tateProfinite A j` factors through a finite quotient: by
`tateProfiniteChar_trivial_openSubgroup` it is trivial on an open subgroup `H`, by
`tateProfiniteπ_ker_cofinal` some `ker (tateProfiniteπ A j hj U) ⊆ H`, so `χ` is
trivial on that kernel; hence `χ` factors through the finite image
`Set.range (tateProfiniteπ A j hj U) ⊆ Ĥʲ(G/U, A^U)`.  Since `Circle` is a
divisible (hence injective) abelian group, the resulting character of the image
subgroup extends to a character `ψ` of the whole finite layer, and `χ` is the
comparison image of `colimit.ι … (op U) ψ`.  This is the analytic heart of the
transpose duality.

NOTE (`class-formations-8-3-1-2-1-7`): the earlier route via
`tateProfiniteπ_surjective` / `MonoidHom.liftOfSurjective` was REMOVED — the
deflation-limit layer projections are NOT surjective in negative degrees
(refuted counterexample `G = ℤ/4`, `A = ℤ`, `j = -2`, where the transition
`Ĥ⁻²(ℤ/4,ℤ) → Ĥ⁻²(ℤ/2,ℤ)` is the zero map onto a nonzero target).  The
corrected descent uses character extension from the (possibly proper) image
subgroup and is deferred to `class-formations-8-3-1-2-1-4`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
theorem tateProfiniteLayerPontryaginDualComparison_surjective (j : ℤ) (hj : j ≤ 0) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    Function.Surjective (tateProfiniteLayerPontryaginDualComparison A j hj) := by
  -- Length (~41 lines; PORT_STANDARD rule 7): necessary — four genuine steps (no small
  -- subgroups in `Circle`; a layer kernel inside the open subgroup; extension of the induced
  -- character over the finite layer; the colimit inclusion maps to `χ`), each already a
  -- lemma (`tateProfiniteChar_trivial_openSubgroup`, `tateProfiniteπ_ker_cofinal`,
  -- `circleChar_factor_extend`, `tateProfiniteLayerPontryaginDualComparison_ι_apply`);
  -- the rest is packaging. Strategy direct, not circular.
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  intro χ
  -- The continuous character of the compact limit underlying `χ`.
  set χ' : PontryaginDual (Multiplicative ↥(tateProfinite A j)) := Additive.toMul χ with hχ'
  -- `χ'` is trivial on an open subgroup `H` (no small subgroups in `Circle`).
  obtain ⟨H, hH⟩ := tateProfiniteChar_trivial_openSubgroup A j hj χ'
  -- Some finite-layer projection kernel is contained in `H`.
  obtain ⟨U, hU⟩ :=
    tateProfiniteπ_ker_cofinal A j hj (H : Set _) H.isOpen (one_mem H)
  -- Hence `χ'` (as a bare `MonoidHom`) is trivial on the kernel of the finite-layer
  -- projection `tateProfiniteπMulCont A j hj U`.
  have htriv : ∀ m : Multiplicative ↥(tateProfinite A j),
      (tateProfiniteπMulCont A j hj U).toMonoidHom m = 1 → χ'.toMonoidHom m = 1 := by
    intro m hm
    have hm1 : tateProfiniteπMulCont A j hj U m = 1 := hm
    rw [tateProfiniteπMulCont_apply] at hm1
    have hm0 := ofAdd_eq_one.mp hm1
    have hmem : m ∈ H := by
      have hin := hU (Multiplicative.toAdd m) hm0
      simpa using hin
    exact hH m hmem
  -- Extend the induced character of the finite image to the whole finite layer
  -- (`Circle` is divisible / injective).
  obtain ⟨ψ, hψ⟩ := circleChar_factor_extend
    (tateProfiniteπMulCont A j hj U).toMonoidHom χ'.toMonoidHom htriv
  -- Package `ψ` as an element of the layer dual (discrete source ⇒ continuous).
  let ψ' : PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)) :=
    { toMonoidHom := ψ, continuous_toFun := continuous_of_discreteTopology }
  refine ⟨colimit.ι (layerPontryaginDualFunctor A j hj) (Opposite.op U)
    (Additive.ofMul (α := PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A j hj).obj U)))
      ψ'), ?_⟩
  -- The comparison sends this colimit inclusion to the leg `ψ' ∘ π_U = χ'`.
  have key : tateProfiniteLayerPontryaginDualLeg A j hj U ψ' = χ' := by
    apply PontryaginDual.ext
    intro v
    simp only [tateProfiniteLayerPontryaginDualLeg, PontryaginDual.map_apply]
    exact hψ v
  rw [tateProfiniteLayerPontryaginDualComparison_ι_apply, toMul_ofMul, key, hχ', ofMul_toMul]

/-! ## The comparison equivalence (statement) -/

/-- **Pontryagin limit→colimit duality (statement).**  For a profinite group `G`,
`A : Rep ℤ G` finitely generated over `ℤ`, and a degree `j ≤ 0`, the Pontryagin
dual of the compact Tate group `tateProfinite A j` (the cofiltered deflation limit
of the finite discrete layers `Ĥʲ(G/U, A^U)`, carrying `aSideTopology A j`) is
topologically isomorphic to the *filtered colimit* of the layer duals
`(Ĥʲ(G/U, A^U))^∨`, a discrete torsion abelian group.

Both sides are discrete abelian groups (LHS: the Pontryagin dual of a
profinite/compact totally-disconnected group is discrete; RHS: a filtered colimit
of finite discrete groups), so continuity in either direction is automatic
(`continuous_of_discreteTopology`) and the comparison is a bare
`ContinuousMulEquiv`.

The underlying map (a continuous character of the compact limit factors through a
finite quotient `tateProfiniteπ A j hj U`, so it is pulled back from a layer dual)
and its bijectivity — the transpose of `finiteLayerPontryaginDualComparison_*`,
using the profinite Pontryagin-duality faithfulness of `PontryaginSeparation.lean`
— is deferred to `class-formations-8-3-1-2-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual-of-limit reconciliation, j ≤ 0)
noncomputable def tateProfiniteLayerPontryaginDualEquiv (j : ℤ) (hj : j ≤ 0) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    letI : TopologicalSpace (Multiplicative ↥(colimit (layerPontryaginDualFunctor A j hj))) := ⊥
    ContinuousMulEquiv (PontryaginDual (Multiplicative ↥(tateProfinite A j)))
      (Multiplicative ↥(colimit (layerPontryaginDualFunctor A j hj))) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  letI : TopologicalSpace (Multiplicative ↥(colimit (layerPontryaginDualFunctor A j hj))) := ⊥
  -- The RHS is discrete by fiat (`⊥`); the LHS is discrete because
  -- `Multiplicative ↥(tateProfinite A j)` is compact for `aSideTopology` and the
  -- Pontryagin dual of a compact group is discrete.
  haveI hcolDisc :
      DiscreteTopology (Multiplicative ↥(colimit (layerPontryaginDualFunctor A j hj))) :=
    ⟨rfl⟩
  have htop : aSideTopology A j = aSideTopologyNonpos A j hj := dite_eq_left hj
  haveI htg : IsTopologicalAddGroup ↥(tateProfinite A j) :=
    isTopologicalAddGroup_aSideTopology A j
  haveI hcs : @CompactSpace (Multiplicative ↥(tateProfinite A j)) (aSideTopology A j) := by
    rw [htop]; exact compactSpace_aSide A j hj
  haveI hdualDisc :
      DiscreteTopology (PontryaginDual (Multiplicative ↥(tateProfinite A j))) := inferInstance
  -- Bijectivity of the comparison (from the sibling children) yields an `AddEquiv`;
  -- transport it across `Additive`/`Multiplicative` and take `symm`.
  let e : (↥(colimit (layerPontryaginDualFunctor A j hj))) ≃+
      Additive (PontryaginDual (Multiplicative ↥(tateProfinite A j))) :=
    AddEquiv.ofBijective (tateProfiniteLayerPontryaginDualComparison A j hj).hom
      ⟨tateProfiniteLayerPontryaginDualComparison_injective A j hj,
       tateProfiniteLayerPontryaginDualComparison_surjective A j hj⟩
  { (AddEquiv.toMultiplicativeLeft e).symm with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

omit [TotallyDisconnectedSpace G] in
/-- **The inverse of `tateProfiniteLayerPontryaginDualEquiv` is the comparison map**
`tateProfiniteLayerPontryaginDualComparison` (read through `Additive`/`Multiplicative`).
The API consumers use instead of unfolding the equivalence. -/
theorem tateProfiniteLayerPontryaginDualEquiv_symm_apply (j : ℤ) (hj : j ≤ 0)
    (z : ↥(colimit (layerPontryaginDualFunctor A j hj))) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    letI : TopologicalSpace (Multiplicative ↥(colimit (layerPontryaginDualFunctor A j hj))) := ⊥
    (tateProfiniteLayerPontryaginDualEquiv A j hj).symm (Multiplicative.ofAdd z)
      = Additive.toMul (tateProfiniteLayerPontryaginDualComparison A j hj z) :=
  rfl

end ClassFieldTheory
