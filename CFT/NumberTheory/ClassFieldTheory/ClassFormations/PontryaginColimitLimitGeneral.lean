/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit


/-!
# Pontryagin dual of a positive-degree profinite Tate colimit (general `A`)

This module builds the general-`A` analogue of
`ContinuousCohomology.finiteLayerPontryaginDualEquiv`
(`PontryaginColimitLimit.lean`, specialised to `H²(G, ℤ)`), needed to discharge
the `i ≤ 0` regime of `cf:nakayama-tate-profinite`
(`class-formations-8-1`, where the module-side degree is `j = 2 - i ≥ 2 ≥ 1`).

Fix a profinite group `G`, a discrete `G`-module `A` finitely generated over `ℤ`
(`[Module.Finite ℤ A]`, `hA : IsDiscrete A`), and a degree `j ≥ 1`.  For such `j`
the positive-degree profinite Tate group `Ĥʲ(G, A) = Hʲ(G, A)` is the *filtered
colimit* of the finite discrete layers `Ĥʲ(G/U, A^U) = Hʲ(G/U, A^U)`
(`profinite-cohom:colim`, `tateProfinite_of_pos`) and carries the *discrete*
topology `aSideTopology A j = ⊥`.  Pontryagin duality turns this filtered colimit
of finite discrete groups into the *cofiltered limit* of the layer duals; that is
the content of `aLayerPontryaginDualEquiv`.

Everything mirrors the `H²(G, ℤ)` development declaration-for-declaration; the
only changes are the coefficient module (`A` in place of `Rep.trivial ℤ G ℤ`), the
degree (`j.toNat` in place of `2`), the colimit target (`tateProfinite A j` in
place of `hTwoProfiniteZ G`) and its topology (`aSideTopology A j` in place of
`hTwoProfiniteZTopology G`).  The generic character machinery
(`layerHomToMulCont`, `circleModule`) is reused directly from
`PontryaginColimitLimit.lean`.

All decls carry the anchor `blueprint.tex cf:nakayama-tate-profinite`
(`profinite-cohom:topology`(i) / `profinite-cohom:colim`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
  TateCohomology ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G) [Module.Finite ℤ A]

/-! ## Discreteness / finiteness of the positive-degree finite layers -/

-- blueprint.tex cf:nakayama-tate-profinite — discrete topology on the layers
instance instTopFiniteLayerGenCol (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    TopologicalSpace ↥((finiteLayerSystem A n).obj U) := ⊥

-- blueprint.tex cf:nakayama-tate-profinite — the layer topology is discrete
instance instDiscreteFiniteLayerGenCol (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    DiscreteTopology ↥((finiteLayerSystem A n).obj U) := ⟨rfl⟩

-- blueprint.tex cf:nakayama-tate-profinite — each positive layer `Hⁿ(G/U, A^U)` is finite
instance instFiniteFiniteLayerGenCol (n : ℕ) [NeZero n] (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Finite ↥((finiteLayerSystem A n).obj U) := by
  -- `(finiteLayerSystem A n).obj U = groupCohomology (Rep.quotientToInvariants A U.unop) n`.
  -- Positive-degree Tate agrees with ordinary cohomology
  -- (`tateCohomologyIsoGroupCohomology`, `NeZero n`), and the Tate layer is finite
  -- (`finite_tateProfiniteLayer`, since `A` is f.g. over `ℤ` and `G/U` is finite).
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have hfin : Finite ((_root_.tateCohomologyFunctor (n : ℤ)).obj
      (Rep.quotientToInvariants A (U.unop : Subgroup G))) :=
    finite_tateProfiniteLayer A U.unop (n : ℤ)
  have e := (forget (ModuleCat ℤ)).mapIso
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (U.unop : Subgroup G)) n)
  exact Finite.of_equiv _ e.toEquiv

/-! ## The degree-split topology on the colimit reduces to the discrete one -/

omit [TotallyDisconnectedSpace G] in
/-- For `j ≥ 1` the module-side topology `aSideTopology A j` is the discrete
topology `⊥`. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side discrete topology, `j ≥ 1`)
theorem aSideTopology_eq_bot (j : ℤ) (hj : 1 ≤ j) :
    aSideTopology A j = (⊥ : TopologicalSpace ↥(tateProfinite A j)) :=
  dite_eq_right (by omega)

omit [TotallyDisconnectedSpace G] in
/-- For `j ≥ 1` the module-side group `Ĥʲ(G, A)` is discrete for `aSideTopology`. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side discreteness, `j ≥ 1`)
theorem discreteTopology_aSide (j : ℤ) (hj : 1 ≤ j) :
    @DiscreteTopology ↥(tateProfinite A j) (aSideTopology A j) :=
  @DiscreteTopology.mk ↥(tateProfinite A j) (aSideTopology A j) (aSideTopology_eq_bot A j hj)

/-! ## The covariant dual diagram in `FiniteGrp` -/

/-- **The dual finite-layer diagram** `U ↦ Ĥʲ(G/U, A^U)^∨` as a covariant functor
`OpenNormalSubgroup G ⥤ FiniteGrp` (`j = ` degree, `n = j.toNat ≥ 1`).  Each value
is the Pontryagin dual of the finite discrete layer `Hⁿ(G/U, A^U)`
(finite, `instFiniteFiniteLayerGenCol`); a morphism `U ⟶ K` (i.e. `U ≤ K`) is sent to
`PontryaginDual.map` of the inflation transition `finiteLayerSystem` map (which
runs `op K ⟶ op U`), dualization reversing the arrow so the diagram is covariant
on `OpenNormalSubgroup G`.  General-`A` analogue of
`finiteLayerPontryaginDualFunctor`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual finite-layer diagram)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `Functor.mk` of `FiniteGrp.of`/`PontryaginDual.map` of known maps.
@[implicit_reducible]
noncomputable def aLayerPontryaginDualFunctor (n : ℕ) [NeZero n] :
    OpenNormalSubgroup G ⥤ FiniteGrp where
  obj U := FiniteGrp.of
    (PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U))))
  map {U K} f := FiniteGrp.ofHom
    (PontryaginDual.map
      (layerHomToMulCont ((finiteLayerSystem A n).map f.op))).toMonoidHom
  map_id U := by
    ext χ
    change PontryaginDual
      (Multiplicative ↥((finiteLayerSystem A n).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem A n).map (𝟙 U).op) y) = χ y
    simp only [op_id, CategoryTheory.Functor.map_id, layerHomToMulCont_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, ofAdd_toAdd]
  map_comp {U K L} f g := by
    ext χ
    change PontryaginDual
      (Multiplicative ↥((finiteLayerSystem A n).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem A n).map (f ≫ g).op) y)
      = χ (layerHomToMulCont ((finiteLayerSystem A n).map f.op)
            (layerHomToMulCont ((finiteLayerSystem A n).map g.op) y))
    congr 1
    simp only [op_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      layerHomToMulCont_apply, LinearMap.coe_comp, Function.comp_apply, toAdd_ofAdd]

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aLayerPontryaginDualFunctor_map_apply (n : ℕ) [NeZero n]
    {U K : OpenNormalSubgroup G} (f : U ⟶ K)
    (z : PontryaginDual
      (Multiplicative ↥((finiteLayerSystem A n).obj (op U)))) :
    (aLayerPontryaginDualFunctor A n).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem A n).map f.op)) z := rfl

/-- The dual finite-layer diagram viewed in `ProfiniteGrp` (each finite
`Ĥʲ(G/U, A^U)^∨` carries the discrete topology).  This is the diagram whose
cofiltered limit the blueprint identifies with `Ĥʲ(G, A)^∨`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual finite-layer diagram in `ProfiniteGrp`)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- a functor composite `F ⋙ forget₂`.
@[implicit_reducible]
noncomputable def aLayerPontryaginDualDiagram (n : ℕ) [NeZero n] :
    OpenNormalSubgroup G ⥤ ProfiniteGrp.{0} :=
  aLayerPontryaginDualFunctor A n ⋙ forget₂ FiniteGrp ProfiniteGrp

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aLayerPontryaginDualDiagram_map_apply (n : ℕ) [NeZero n]
    {U K : OpenNormalSubgroup G} (f : U ⟶ K)
    (z : PontryaginDual
      (Multiplicative ↥((finiteLayerSystem A n).obj (op U)))) :
    (aLayerPontryaginDualDiagram A n).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem A n).map f.op)) z := rfl

/-! ## The comparison map `Ĥʲ(G, A)^∨ → lim_U Ĥʲ(G/U, A^U)^∨` -/

/-- The colimit inclusion `Hⁿ(G/U, A^U) ⟶ Ĥʲ(G, A)` as a `ModuleCat ℤ` morphism
into `tateProfinite A j` (which equals the colimit for `j ≥ 1`,
`tateProfinite_of_pos`), `n = j.toNat`. -/
-- blueprint.tex cf:nakayama-tate-profinite (colimit inclusion of a finite layer)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- the composite `colimit.ι ≫ eqToHom`.
@[implicit_reducible]
noncomputable def aColimitLayerιHom (j : ℤ) (hj : 1 ≤ j) (U : OpenNormalSubgroup G) :
    (finiteLayerSystem A j.toNat).obj (op U) ⟶ tateProfinite A j :=
  colimit.ι (finiteLayerSystem A j.toNat) (op U) ≫
    eqToHom (tateProfinite_of_pos A j (by omega)).symm

private theorem eqToHom_hom_eqToHom_hom_gen {M N : ModuleCat.{0} ℤ} (h : M = N) (a : M) :
    (eqToHom h.symm).hom ((eqToHom h).hom a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

private theorem eqToHom_hom_eqToHom_hom_gen' {M N : ModuleCat.{0} ℤ} (h : M = N) (a : N) :
    (eqToHom h).hom ((eqToHom h.symm).hom a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

open scoped ContinuousCohomology in
/-- The `U`-leg of the comparison cone: `PontryaginDual.map` of the colimit
inclusion `Hⁿ(G/U, A^U) → Ĥʲ(G, A)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (comparison cone leg)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `PontryaginDual.map` of a known map.
@[implicit_reducible]
noncomputable def aLayerPontryaginDualLeg (j : ℤ) (hj : 1 ≤ j) (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    ContinuousMonoidHom (PontryaginDual (Multiplicative ↥(tateProfinite A j)))
      (PontryaginDual
        (Multiplicative ↥((finiteLayerSystem A j.toNat).obj (op U)))) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  haveI : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  PontryaginDual.map (layerHomToMulCont (aColimitLayerιHom A j hj U))

open scoped ContinuousCohomology in
/-- **The comparison map** `Ĥʲ(G, A)^∨ → lim_U Ĥʲ(G/U, A^U)^∨`: a continuous
character of the colimit `Ĥʲ(G, A)` restricts to a compatible family of layer
characters.  Cone compatibility is the dual of the colimit cocone identity. -/
-- blueprint.tex cf:nakayama-tate-profinite (comparison map to the limit)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- a `ContinuousMonoidHom` literal of known legs.
@[implicit_reducible]
noncomputable def aLayerPontryaginDualComparison (j : ℤ) (hj : 1 ≤ j) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    haveI : NeZero j.toNat := ⟨by omega⟩
    ContinuousMonoidHom (PontryaginDual (Multiplicative ↥(tateProfinite A j)))
      (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A j.toNat)) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  haveI : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  haveI : NeZero j.toNat := ⟨by omega⟩
  { toFun := fun χ =>
      ⟨fun U => aLayerPontryaginDualLeg A j hj U χ, by
        intro i i' π
        refine PontryaginDual.ext (fun y => ?_)
        have key := DFunLike.congr_fun
          (congrArg ModuleCat.Hom.hom
            (colimit.w (finiteLayerSystem A j.toNat) π.op))
          (Multiplicative.toAdd y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at key
        rw [aLayerPontryaginDualDiagram_map_apply]
        simp only [aLayerPontryaginDualLeg, PontryaginDual.map_apply,
          layerHomToMulCont_apply, aColimitLayerιHom, ModuleCat.hom_comp,
          LinearMap.coe_comp, Function.comp_apply]
        rw [toAdd_ofAdd, key]⟩
    map_one' := by
      apply Subtype.ext; funext U
      exact map_one (aLayerPontryaginDualLeg A j hj U)
    map_mul' := fun a b => by
      apply Subtype.ext; funext U
      exact map_mul (aLayerPontryaginDualLeg A j hj U) a b
    continuous_toFun := by
      apply continuous_induced_rng.mpr (continuous_pi _)
      intro U
      apply IsLocallyConstant.continuous
      exact (IsLocallyConstant.iff_continuous (aLayerPontryaginDualLeg A j hj U)).mpr
        (aLayerPontryaginDualLeg A j hj U).continuous_toFun }

/-! ## Bijectivity of the comparison map -/

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Joint surjectivity of the colimit inclusions.**  Every element of
`Ĥʲ(G, A) = colim_U Hⁿ(G/U, A^U)` is in the image of some finite-layer inclusion
`aColimitLayerιHom A j hj U`. -/
-- blueprint.tex cf:nakayama-tate-profinite (joint surjectivity of colimit legs)
theorem aColimitLayerιHom_jointly_surjective (j : ℤ) (hj : 1 ≤ j) (a : ↥(tateProfinite A j)) :
    ∃ (U : OpenNormalSubgroup G)
      (y : ↥((finiteLayerSystem A j.toNat).obj (op U))),
      (aColimitLayerιHom A j hj U).hom y = a := by
  obtain ⟨jj, y, hy⟩ := Concrete.colimit_exists_rep
    (finiteLayerSystem A j.toNat)
    ((eqToHom (tateProfinite_of_pos A j (by omega))).hom a)
  obtain ⟨U, rfl⟩ : ∃ U, op U = jj := ⟨jj.unop, rfl⟩
  refine ⟨U, y, ?_⟩
  have hy2 : (colimit.ι (finiteLayerSystem A j.toNat) (op U)).hom y
      = (eqToHom (tateProfinite_of_pos A j (by omega))).hom a := hy
  rw [aColimitLayerιHom, ModuleCat.hom_comp, LinearMap.comp_apply, hy2]
  exact eqToHom_hom_eqToHom_hom_gen (tateProfinite_of_pos A j (by omega)) a

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- The comparison map is **injective**: a character trivial on every finite layer
is trivial, since the layer inclusions are jointly surjective. -/
-- blueprint.tex cf:nakayama-tate-profinite (injectivity of the comparison map)
theorem aLayerPontryaginDualComparison_injective (j : ℤ) (hj : 1 ≤ j) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    Function.Injective (aLayerPontryaginDualComparison A j hj) := by
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  have : NeZero j.toNat := ⟨by omega⟩
  intro χ χ' h
  refine PontryaginDual.ext (fun a => ?_)
  obtain ⟨U, y, hy⟩ := aColimitLayerιHom_jointly_surjective A j hj (Multiplicative.toAdd a)
  have hval : aLayerPontryaginDualLeg A j hj U χ = aLayerPontryaginDualLeg A j hj U χ' :=
    congrFun (congrArg Subtype.val h) U
  have hval' := DFunLike.congr_fun hval (Multiplicative.ofAdd y)
  simpa only [aLayerPontryaginDualLeg,
    PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd, hy, ofAdd_toAdd]
    using hval'

/-! ## The colimit-descent character used for surjectivity -/

/-- View the `U`-component of a limit element as an honest Pontryagin-dual
character of the layer `Hⁿ(G/U, A^U)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (limit component as a layer character)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- the projection `z.val U`.
@[implicit_reducible]
noncomputable def aDualElt (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n))
    (U : OpenNormalSubgroup G) :
    PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj (op U))) :=
  z.val U

/-- The same as `aDualElt`, indexed by `jj : (OpenNormalSubgroup G)ᵒᵖ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (limit component, op-indexed)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- the projection `z.val jj.unop`.
@[implicit_reducible]
noncomputable def aDualEltOp (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n))
    (jj : (OpenNormalSubgroup G)ᵒᵖ) :
    PontryaginDual (Multiplicative ↥((finiteLayerSystem A n).obj jj)) :=
  z.val jj.unop

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aDualEltOp_op (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n))
    (U : OpenNormalSubgroup G) :
    aDualEltOp A n z (op U) = aDualElt A n z U := rfl

/-- The `jj`-th leg of the descent cocone attached to a limit element `z`. -/
-- blueprint.tex cf:nakayama-tate-profinite (descent cocone leg)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `ModuleCat.ofHom` of a known additive map.
@[implicit_reducible]
noncomputable def aDescCoconeLeg (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n))
    (jj : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerSystem A n).obj jj ⟶ circleModule :=
  ModuleCat.ofHom
    { toFun := fun x => (aDualEltOp A n z jj).toMonoidHom.toAdditiveRight x
      map_add' := (aDualEltOp A n z jj).toMonoidHom.toAdditiveRight.map_add
      map_smul' := fun (c : ℤ) x =>
        map_intCast_smul (aDualEltOp A n z jj).toMonoidHom.toAdditiveRight ℤ ℤ c x }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aDescCoconeLeg_apply (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n))
    (jj : (OpenNormalSubgroup G)ᵒᵖ)
    (x : ↥((finiteLayerSystem A n).obj jj)) :
    (aDescCoconeLeg A n z jj).hom x
      = Additive.ofMul ((aDualEltOp A n z jj) (Multiplicative.ofAdd x)) := rfl

/-- The descent cocone under `finiteLayerSystem` with apex `circleModule`,
assembled from a limit element `z`.  Cocone naturality is the cofiltered
compatibility `z.property`. -/
-- blueprint.tex cf:nakayama-tate-profinite (descent cocone)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- `Cocone.mk` of known legs.
@[implicit_reducible]
noncomputable def aDescCocone (n : ℕ) [NeZero n]
    (z : ProfiniteGrp.limit (aLayerPontryaginDualDiagram A n)) :
    Cocone (finiteLayerSystem A n) where
  pt := circleModule
  ι :=
    { app := aDescCoconeLeg A n z
      naturality := by
        intro i i' p
        ext x
        have hz2 : PontryaginDual.map
              (layerHomToMulCont ((finiteLayerSystem A n).map p))
              (aDualEltOp A n z i') = aDualEltOp A n z i := z.property p.unop
        have hz' := DFunLike.congr_fun hz2 (Multiplicative.ofAdd x)
        simp only [PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd] at hz'
        simp only [Functor.const_obj_map,
          ModuleCat.hom_comp, LinearMap.comp_apply]
        exact congrArg Additive.ofMul hz' }

/-- The descent character `Ĥʲ(G, A) → Additive Circle` induced by a limit element
`z` via the colimit universal property. -/
-- blueprint.tex cf:nakayama-tate-profinite (descent character as a module map)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- the composite `eqToHom ≫ colimit.desc`.
@[implicit_reducible]
noncomputable def aDescHom (j : ℤ) (hj : 1 ≤ j)
    (z : ProfiniteGrp.limit
      (haveI : NeZero j.toNat := ⟨by omega⟩; aLayerPontryaginDualDiagram A j.toNat)) :
    tateProfinite A j ⟶ circleModule :=
  haveI : NeZero j.toNat := ⟨by omega⟩
  eqToHom (tateProfinite_of_pos A j (by omega)) ≫
    colimit.desc (finiteLayerSystem A j.toNat) (aDescCocone A j.toNat z)

omit [TotallyDisconnectedSpace G] in
theorem aDescHom_aColimitLayerιHom (j : ℤ) (hj : 1 ≤ j)
    (z : ProfiniteGrp.limit
      (haveI : NeZero j.toNat := ⟨by omega⟩; aLayerPontryaginDualDiagram A j.toNat))
    (U : OpenNormalSubgroup G)
    (x : ↥((finiteLayerSystem A j.toNat).obj (op U))) :
    haveI : NeZero j.toNat := ⟨by omega⟩
    (aDescHom A j hj z).hom ((aColimitLayerιHom A j hj U).hom x)
      = Additive.ofMul ((aDualElt A j.toNat z U) (Multiplicative.ofAdd x)) := by
  have : NeZero j.toNat := ⟨by omega⟩
  rw [aColimitLayerιHom, aDescHom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [eqToHom_hom_eqToHom_hom_gen', ← ModuleCat.comp_apply, colimit.ι_desc]
  change (aDescCoconeLeg A j.toNat z (op U)).hom x = _
  rw [aDescCoconeLeg_apply, aDualEltOp_op]

open scoped ContinuousCohomology in
/-- The character of `Ĥʲ(G, A)` induced by a limit element `z`: the descent map
`aDescHom` read multiplicatively into `Circle`. -/
-- blueprint.tex cf:nakayama-tate-profinite (descent character)
-- PORT (PORT_STANDARD rule 2): `@[implicit_reducible]` — transparent wrapper,
-- a `ContinuousMonoidHom` literal of a known map.
@[implicit_reducible]
noncomputable def aDescCharacter (j : ℤ) (hj : 1 ≤ j)
    (z : ProfiniteGrp.limit
      (haveI : NeZero j.toNat := ⟨by omega⟩; aLayerPontryaginDualDiagram A j.toNat)) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    PontryaginDual (Multiplicative ↥(tateProfinite A j)) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  haveI : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  { toMonoidHom :=
      (show ↥(tateProfinite A j) →+ Additive Circle
        from (aDescHom A j hj z).hom.toAddMonoidHom).toMultiplicativeLeft
    continuous_toFun := continuous_of_discreteTopology }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem aDescCharacter_ofAdd (j : ℤ) (hj : 1 ≤ j)
    (z : ProfiniteGrp.limit
      (haveI : NeZero j.toNat := ⟨by omega⟩; aLayerPontryaginDualDiagram A j.toNat))
    (a : ↥(tateProfinite A j)) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    aDescCharacter A j hj z (Multiplicative.ofAdd a)
      = Additive.toMul ((aDescHom A j hj z).hom a) := by
  change Additive.toMul ((aDescHom A j hj z).hom.toAddMonoidHom a)
    = Additive.toMul ((aDescHom A j hj z).hom a)
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- The comparison map is **surjective**: every compatible family of layer
characters `z` is `aLayerPontryaginDualComparison A j hj (aDescCharacter A j hj z)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (surjectivity of the comparison map)
theorem aLayerPontryaginDualComparison_surjective (j : ℤ) (hj : 1 ≤ j) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    Function.Surjective (aLayerPontryaginDualComparison A j hj) := by
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  have : NeZero j.toNat := ⟨by omega⟩
  intro z
  refine ⟨aDescCharacter A j hj z, ?_⟩
  apply Subtype.ext; funext U
  change aLayerPontryaginDualLeg A j hj U (aDescCharacter A j hj z) = aDualElt A j.toNat z U
  refine PontryaginDual.ext (fun w => ?_)
  simp only [aLayerPontryaginDualLeg, PontryaginDual.map_apply, layerHomToMulCont_apply]
  rw [aDescCharacter_ofAdd, aDescHom_aColimitLayerιHom, ofAdd_toAdd]
  rfl

variable (hA : IsDiscrete A)

open scoped ContinuousCohomology in
/-- **Pontryagin colimit→limit duality (general `A`, `j ≥ 1`).**  For a profinite
group `G` and a discrete f.g. `G`-module `A`, the Pontryagin dual of the
positive-degree profinite Tate group `Ĥʲ(G, A)` (the filtered colimit of the
finite discrete layers `Hⁿ(G/U, A^U)`, `n = j.toNat`) is topologically isomorphic
to the cofiltered limit of the layer duals `Ĥʲ(G/U, A^U)^∨`.  The underlying map is
`aLayerPontryaginDualComparison`; both sides are compact Hausdorff (LHS: dual of a
discrete group; RHS: a `ProfiniteGrp` limit), so the continuous group bijection
upgrades to a homeomorphism via `Continuous.homeoOfEquivCompactToT2`.

General-`A` analogue of `finiteLayerPontryaginDualEquiv` — the `e3` reconciliation
required by `class-formations-8-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Pontryagin dual of the degree-`j` colimit)
noncomputable def aLayerPontryaginDualEquiv (j : ℤ) (hj : 1 ≤ j) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    haveI : NeZero j.toNat := ⟨by omega⟩
    ContinuousMulEquiv (PontryaginDual (Multiplicative ↥(tateProfinite A j)))
      (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A j.toNat)) :=
  letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  haveI : DiscreteTopology ↥(tateProfinite A j) := discreteTopology_aSide A j hj
  haveI : NeZero j.toNat := ⟨by omega⟩
  { Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _
        ⟨aLayerPontryaginDualComparison_injective A j hj,
         aLayerPontryaginDualComparison_surjective A j hj⟩)
      (aLayerPontryaginDualComparison A j hj).continuous_toFun with
    map_mul' := (aLayerPontryaginDualComparison A j hj).map_mul' }

/-! ## Cone-leg laws for `aLayerPontryaginDualEquiv` (STEP A e3 leg) -/

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- **FORWARD cone leg of `aLayerPontryaginDualEquiv`.**  The `U`-coordinate of the
comparison iso image `aLayerPontryaginDualEquiv A j hj χ` (an element of the
explicit `ProfiniteGrp.limit`) is the layer restriction `aLayerPontryaginDualLeg`.
`aLayerPontryaginDualEquiv` is `aLayerPontryaginDualComparison` upgraded to a
`ContinuousMulEquiv` (`Continuous.homeoOfEquivCompactToT2` of `Equiv.ofBijective`),
whose value is `⟨fun U => aLayerPontryaginDualLeg A j hj U χ, …⟩`, so this is `rfl`.
This is the A-side (`e3`) codomain cone leg required by STEP A
(`class-formations-10-1-2-1`), the general-`A` analogue of the leg-`U` identity
for `finiteLayerPontryaginDualEquiv` in `HMinusTwoAbelianization.lean`. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side e3 cone leg)
theorem aLayerPontryaginDualEquiv_val (j : ℤ) (hj : 1 ≤ j) (U : OpenNormalSubgroup G)
    (χ : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
      PontryaginDual (Multiplicative ↥(tateProfinite A j))) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    haveI : NeZero j.toNat := ⟨by omega⟩
    (aLayerPontryaginDualEquiv A j hj χ).val U = aLayerPontryaginDualLeg A j hj U χ :=
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- **FORWARD cone leg, `ProfiniteGrp.limitCone` projection form.**  Reads the
`U`-coordinate of `aLayerPontryaginDualEquiv A j hj χ` via the explicit
`ProfiniteGrp.limitCone` projection `(…).π.app U` (the shape `limit.isoLimitCone_inv_π`
reduces the categorical `limit.π` to), yielding the layer restriction. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side e3 cone leg, limitCone projection)
theorem limitConeπ_aLayerPontryaginDualEquiv (j : ℤ) (hj : 1 ≤ j)
    (U : OpenNormalSubgroup G)
    (χ : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
      PontryaginDual (Multiplicative ↥(tateProfinite A j))) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    haveI : NeZero j.toNat := ⟨by omega⟩
    (ProfiniteGrp.limitCone (aLayerPontryaginDualDiagram A j.toNat)).π.app U
        (aLayerPontryaginDualEquiv A j hj χ)
      = aLayerPontryaginDualLeg A j hj U χ :=
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- **SYMM (`e3add`) cone leg of `aLayerPontryaginDualEquiv`.**  Applying the A-side
layer restriction `aLayerPontryaginDualLeg` to the `symm` image of a limit element
`z` recovers the `U`-coordinate `z.val U` of `z`.  This is the codomain cone leg of
the `e3add = (aLayerPontryaginDualEquiv A (2 - i) _).symm` transport used in
`nakayamaTateProfiniteNonpos` (`Reciprocity.lean`).  Immediate from
`aLayerPontryaginDualEquiv_val` with `χ = (…).symm z` and `apply_symm_apply`. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side e3add cone leg)
theorem aLayerPontryaginDualLeg_symm_apply (j : ℤ) (hj : 1 ≤ j)
    (U : OpenNormalSubgroup G)
    (z : letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
      haveI : NeZero j.toNat := ⟨by omega⟩
      ProfiniteGrp.limit (aLayerPontryaginDualDiagram A j.toNat)) :
    letI : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
    haveI : NeZero j.toNat := ⟨by omega⟩
    aLayerPontryaginDualLeg A j hj U ((aLayerPontryaginDualEquiv A j hj).symm z)
      = z.val U := by
  let : TopologicalSpace ↥(tateProfinite A j) := aSideTopology A j
  have : NeZero j.toNat := ⟨by omega⟩
  have h := aLayerPontryaginDualEquiv_val A j hj U ((aLayerPontryaginDualEquiv A j hj).symm z)
  rw [(aLayerPontryaginDualEquiv A j hj).apply_symm_apply] at h
  exact h.symm

end ClassFieldTheory
