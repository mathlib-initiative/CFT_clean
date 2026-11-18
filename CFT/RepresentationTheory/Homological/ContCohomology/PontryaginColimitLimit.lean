/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HTwoProfiniteZ

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

-- `PontryaginDual`/`Circle` used to arrive transitively through the `import Mathlib` of
-- `ContinuousCohomology.UniversalNorms`, which now imports only what it needs.
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Pontryagin dual of the profinite `H²(G, ℤ)` colimit as a cofiltered limit

For a profinite group `G` the continuous cohomology `H²(G, ℤ)` is the *filtered
colimit* over the open normal subgroups `U` of the finite discrete torsion groups
`H²(G/U, ℤ)` (`profinite-cohom:colim`, `tateProfinite_of_pos`).  Pontryagin
duality turns this filtered colimit of finite discrete groups into the
*cofiltered limit* of the duals.  This module scaffolds the target and comparison
map of that duality — mirroring the abelianization-limit construction
`abelianizedFiniteQuotientFunctor`/`abelianizedDiagram`/`toAbelianizedLimit`/
`continuousMulEquivAbelianizedLimit` in `Group.Abelianization.lean` — and *states* the
comparison equivalence `finiteLayerPontryaginDualEquiv` with its proof deferred to
`foundations-14-3-4-2-2`.

Everything is oriented **covariantly** on `OpenNormalSubgroup G`: dualizing
reverses the arrows of the opposite-category `finiteLayerSystem`, so the dual
diagram runs in the same direction as `abelianizedDiagram`.

All decls carry the anchor `blueprint.tex foundations:H-2-ab (profinite remark)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite TateCohomology

namespace ContinuousCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Discreteness / finiteness of the degree-2 finite layers -/

/-- `Rep.trivial ℤ G ℤ` is finitely generated over `ℤ` (its underlying module is
`ℤ`).  Needed to invoke the finite-layer finiteness `finite_tateProfiniteLayer`. -/
instance : Module.Finite ℤ (Rep.trivial ℤ G ℤ) :=
  inferInstanceAs (Module.Finite ℤ ℤ)

-- blueprint.tex foundations:H-2-ab (profinite remark) — discrete topology on the layers
instance instTopFiniteLayerTwo (U : (OpenNormalSubgroup G)ᵒᵖ) :
    TopologicalSpace ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj U) := ⊥

-- blueprint.tex foundations:H-2-ab (profinite remark) — the layer topology is discrete
instance instDiscreteFiniteLayerTwo (U : (OpenNormalSubgroup G)ᵒᵖ) :
    DiscreteTopology ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj U) := ⟨rfl⟩

-- blueprint.tex foundations:H-2-ab (profinite remark) — each layer `H²(G/U, ℤ)` is finite
instance instFiniteFiniteLayerTwo (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Finite ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj U) := by
  -- `(finiteLayerSystem A 2).obj U = groupCohomology (Rep.quotientToInvariants A U.unop) 2`.
  -- Positive-degree Tate agrees with ordinary cohomology
  -- (`tateCohomologyIsoGroupCohomology`), and the Tate layer is finite
  -- (`finite_tateProfiniteLayer`, since `A = trivial ℤ G ℤ` is f.g. and `G/U`
  -- is finite).
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have hfin : Finite ((_root_.tateCohomologyFunctor 2).obj
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U.unop : Subgroup G))) :=
    finite_tateProfiniteLayer (Rep.trivial ℤ G ℤ) U.unop 2
  have e := (forget (ModuleCat ℤ)).mapIso
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U.unop : Subgroup G)) 2)
  exact Finite.of_equiv _ e.toEquiv

/-! ## Turning `ModuleCat ℤ` maps of layers into continuous multiplicative maps -/

/-- A `ModuleCat ℤ` morphism between two (discrete, topologized) modules, viewed
as a `ContinuousMonoidHom` on the multiplicative groups.  Continuity is automatic
because the source carries the discrete topology. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
def layerHomToMulCont {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] (g : X ⟶ Y) :
    ContinuousMonoidHom (Multiplicative ↥X) (Multiplicative ↥Y) where
  toMonoidHom := AddMonoidHom.toMultiplicative g.hom.toAddMonoidHom
  continuous_toFun := continuous_of_discreteTopology

@[simp] theorem layerHomToMulCont_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] (g : X ⟶ Y) (x : Multiplicative ↥X) :
    layerHomToMulCont g x = Multiplicative.ofAdd (g.hom (Multiplicative.toAdd x)) := rfl

/-! ## The covariant dual diagram in `FiniteGrp` -/

/-- **The dual finite-layer diagram** `U ↦ H²(G/U, ℤ)^∨` as a covariant functor
`OpenNormalSubgroup G ⥤ FiniteGrp`.  Each value is the Pontryagin dual of the
finite discrete layer `H²(G/U, ℤ)` (finite, `instFiniteFiniteLayerTwo`); a
morphism `U ⟶ K` (i.e. `U ≤ K`) is sent to `PontryaginDual.map` of the inflation
transition `finiteLayerSystem` map (which runs `op K ⟶ op U`), dualization
reversing the arrow so the diagram is covariant on `OpenNormalSubgroup G` —
matching the direction of `abelianizedDiagram`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def finiteLayerPontryaginDualFunctor :
    OpenNormalSubgroup G ⥤ FiniteGrp where
  obj U := FiniteGrp.of
    (PontryaginDual (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))))
  map {U K} f := FiniteGrp.ofHom
    (PontryaginDual.map
      (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op))).toMonoidHom
  map_id U := by
    ext χ
    change PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map (𝟙 U).op) y) = χ y
    simp only [op_id, CategoryTheory.Functor.map_id, layerHomToMulCont_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, ofAdd_toAdd]
  map_comp {U K L} f g := by
    ext χ
    change PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))) at χ
    refine PontryaginDual.ext (fun y => ?_)
    simp only [FiniteGrp.ofHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
    change χ (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map (f ≫ g).op) y)
      = χ (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op)
            (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map g.op) y))
    congr 1
    simp only [op_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      layerHomToMulCont_apply, LinearMap.coe_comp, Function.comp_apply, toAdd_ofAdd]

omit [TotallyDisconnectedSpace G] in
@[simp] theorem finiteLayerPontryaginDualFunctor_map_apply {U K : OpenNormalSubgroup G}
    (f : U ⟶ K)
    (z : PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)))) :
    (finiteLayerPontryaginDualFunctor G).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op)) z := rfl

/-- The dual finite-layer diagram viewed in `ProfiniteGrp` (each finite `H²(G/U,
ℤ)^∨` carries the discrete topology).  This is the diagram whose cofiltered limit
the blueprint identifies with `H²(G, ℤ)^∨`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def finiteLayerPontryaginDualDiagram :
    OpenNormalSubgroup G ⥤ ProfiniteGrp.{0} :=
  finiteLayerPontryaginDualFunctor G ⋙ forget₂ FiniteGrp ProfiniteGrp

omit [TotallyDisconnectedSpace G] in
@[simp] theorem finiteLayerPontryaginDualDiagram_map_apply {U K : OpenNormalSubgroup G}
    (f : U ⟶ K)
    (z : PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)))) :
    (finiteLayerPontryaginDualDiagram G).map f z
      = PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op)) z := rfl

/-! ## The comparison map `H²(G, ℤ)^∨ → lim_U H²(G/U, ℤ)^∨` -/

omit [TotallyDisconnectedSpace G] in
/-- `H²(G, ℤ)` is the colimit of the degree-`2` finite layers (`tateProfinite_of_pos` at the
natural-number index `2`, so that the `eqToHom`s below compose with `colimit.ι`/`colimit.desc`
of `finiteLayerSystem (Rep.trivial ℤ G ℤ) 2` on the nose). -/
theorem hTwoProfiniteZ_eq_colimit :
    hTwoProfiniteZ G = colimit (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) :=
  tateProfinite_of_pos (Rep.trivial ℤ G ℤ) 2 (by norm_num)

/-- The colimit inclusion `H²(G/U, ℤ) ⟶ H²(G, ℤ)` as a `ModuleCat ℤ` morphism
into `hTwoProfiniteZ G` (which equals the colimit, `tateProfinite_of_pos`). -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def colimitLayerιHom (U : OpenNormalSubgroup G) :
    (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U) ⟶ hTwoProfiniteZ G :=
  colimit.ι (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) (op U) ≫
    eqToHom (hTwoProfiniteZ_eq_colimit G).symm

open scoped ContinuousCohomology in
/-- The `U`-leg of the comparison cone: `PontryaginDual.map` of the colimit
inclusion `H²(G/U, ℤ) → H²(G, ℤ)`, a continuous character of `H²(G, ℤ)` restricted
to the layer `H²(G/U, ℤ)`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def finiteLayerPontryaginDualLeg (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    ContinuousMonoidHom (PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
      (PontryaginDual
        (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)))) :=
  letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  haveI : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  PontryaginDual.map (layerHomToMulCont (colimitLayerιHom G U))

open scoped ContinuousCohomology in
/-- **The comparison map** `H²(G, ℤ)^∨ → lim_U H²(G/U, ℤ)^∨`: a continuous
character of the colimit `H²(G, ℤ)` restricts to a compatible family of layer
characters.  Cone compatibility is the dual of the colimit cocone identity
`finiteLayerSystem.map φ ≫ colimit.ι = colimit.ι`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
noncomputable def finiteLayerPontryaginDualComparison :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    ContinuousMonoidHom (PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
      (ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :=
  letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  haveI : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  { toFun := fun χ =>
      ⟨fun U => finiteLayerPontryaginDualLeg G U χ, by
        intro i j π
        -- `F.map π (leg i χ) = leg j χ` from `colimit.w`.
        refine PontryaginDual.ext (fun y => ?_)
        have key := DFunLike.congr_fun
          (congrArg ModuleCat.Hom.hom
            (colimit.w (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) π.op))
          (Multiplicative.toAdd y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at key
        rw [finiteLayerPontryaginDualDiagram_map_apply]
        simp only [finiteLayerPontryaginDualLeg, PontryaginDual.map_apply,
          layerHomToMulCont_apply, colimitLayerιHom, ModuleCat.hom_comp,
          LinearMap.coe_comp, Function.comp_apply]
        rw [toAdd_ofAdd, key]⟩
    map_one' := by
      apply Subtype.ext; funext U
      exact map_one (finiteLayerPontryaginDualLeg G U)
    map_mul' := fun a b => by
      apply Subtype.ext; funext U
      exact map_mul (finiteLayerPontryaginDualLeg G U) a b
    continuous_toFun := by
      apply continuous_induced_rng.mpr (continuous_pi _)
      intro U
      -- The leg is continuous into the (discrete) natural Pontryagin-dual topology,
      -- hence locally constant, hence continuous into the ProfiniteGrp target
      -- topology (also discrete).
      apply IsLocallyConstant.continuous
      exact (IsLocallyConstant.iff_continuous (finiteLayerPontryaginDualLeg G U)).mpr
        (finiteLayerPontryaginDualLeg G U).continuous_toFun }

omit [TotallyDisconnectedSpace G] in
/-- The `U`-component of the comparison map is the `U`-leg — the API at the intended unfolding
point of `finiteLayerPontryaginDualComparison`. -/
theorem finiteLayerPontryaginDualComparison_apply_val
    (χ : letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
      PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
    (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    (finiteLayerPontryaginDualComparison G χ).val U = finiteLayerPontryaginDualLeg G U χ :=
  rfl

/-! ## Bijectivity of the comparison map -/

/-- Cancellation of a pair of inverse `eqToHom`s at the element level. -/
private theorem eqToHom_hom_eqToHom_hom {M N : ModuleCat.{0} ℤ} (h : M = N) (a : M) :
    (eqToHom h.symm).hom ((eqToHom h).hom a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

private theorem eqToHom_hom_eqToHom_hom' {M N : ModuleCat.{0} ℤ} (h : M = N) (a : N) :
    (eqToHom h).hom ((eqToHom h.symm).hom a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

omit [TotallyDisconnectedSpace G] in
/-- **Joint surjectivity of the colimit inclusions.**  Every element of
`H²(G, ℤ) = colim_U H²(G/U, ℤ)` is in the image of some finite-layer inclusion
`colimitLayerιHom G U` (the colimit is filtered, so its inclusions are jointly
surjective — `Concrete.colimit_exists_rep`; the `eqToHom` to `hTwoProfiniteZ` is an
iso). -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
theorem colimitLayerιHom_jointly_surjective (a : ↥(hTwoProfiniteZ G)) :
    ∃ (U : OpenNormalSubgroup G)
      (y : ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))),
      (colimitLayerιHom G U).hom y = a := by
  obtain ⟨j, y, hy⟩ := Concrete.colimit_exists_rep
    (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2)
    ((eqToHom (hTwoProfiniteZ_eq_colimit G)).hom a)
  obtain ⟨U, rfl⟩ : ∃ U, op U = j := ⟨j.unop, rfl⟩
  refine ⟨U, y, ?_⟩
  have hy2 : (colimit.ι (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) (op U)).hom y
      = (eqToHom (hTwoProfiniteZ_eq_colimit G)).hom a := hy
  rw [colimitLayerιHom, ModuleCat.hom_comp, LinearMap.comp_apply, hy2]
  exact eqToHom_hom_eqToHom_hom (hTwoProfiniteZ_eq_colimit G) a

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- The comparison map is **injective**: a character trivial on every finite layer
is trivial, since the layer inclusions are jointly surjective. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
theorem finiteLayerPontryaginDualComparison_injective :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    Function.Injective (finiteLayerPontryaginDualComparison G) := by
  let : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  have : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  intro χ χ' h
  refine PontryaginDual.ext (fun a => ?_)
  obtain ⟨U, y, hy⟩ := colimitLayerιHom_jointly_surjective G (Multiplicative.toAdd a)
  have hval : finiteLayerPontryaginDualLeg G U χ = finiteLayerPontryaginDualLeg G U χ' := by
    rw [← finiteLayerPontryaginDualComparison_apply_val,
      ← finiteLayerPontryaginDualComparison_apply_val, h]
  have hval' := DFunLike.congr_fun hval (Multiplicative.ofAdd y)
  simpa only [finiteLayerPontryaginDualLeg,
    PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd, hy, ofAdd_toAdd]
    using hval'

/-! ## The colimit-descent character used for surjectivity -/

/-- `Additive Circle` as a `ℤ`-module object, the target of the descent character. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def circleModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Additive Circle)

/-- View the `U`-component of a limit element as an honest Pontryagin-dual
character of the layer `H²(G/U, ℤ)` (definitionally the same element, but with
`FunLike` available). -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def dualElt
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (U : OpenNormalSubgroup G) :
    PontryaginDual (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))) :=
  z.val U

/-- The same as `dualElt`, but indexed by `j : (OpenNormalSubgroup G)ᵒᵖ` so the
character's domain is literally `H²(G/U, ℤ)` for `j = op U` — convenient as a
cocone leg on `finiteLayerSystem`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
noncomputable def dualEltOp
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (j : (OpenNormalSubgroup G)ᵒᵖ) :
    PontryaginDual (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj j)) :=
  z.val j.unop

omit [TotallyDisconnectedSpace G] in
@[simp] theorem dualEltOp_op
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (U : OpenNormalSubgroup G) :
    dualEltOp G z (op U) = dualElt G z U := rfl

/-- The `j`-th leg of the descent cocone attached to a limit element `z`: the
character `z.val (unop j)` of the layer `H²(G/U, ℤ)`, read as an additive map into
`Additive Circle` (`MonoidHom.toAdditiveRight`). -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def descCoconeLeg
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (j : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj j ⟶ circleModule :=
  ModuleCat.ofHom
    { toFun := fun x => (dualEltOp G z j).toMonoidHom.toAdditiveRight x
      map_add' := (dualEltOp G z j).toMonoidHom.toAdditiveRight.map_add
      map_smul' := fun (c : ℤ) x =>
        map_intCast_smul (dualEltOp G z j).toMonoidHom.toAdditiveRight ℤ ℤ c x }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem descCoconeLeg_apply
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (j : (OpenNormalSubgroup G)ᵒᵖ)
    (x : ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj j)) :
    (descCoconeLeg G z j).hom x
      = Additive.ofMul ((dualEltOp G z j) (Multiplicative.ofAdd x)) := rfl

/-- The descent cocone under `finiteLayerSystem` with apex `circleModule`,
assembled from a limit element `z`.  Cocone naturality is exactly the cofiltered
compatibility `z.property` of `z`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
@[implicit_reducible]
noncomputable def descCocone
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :
    Cocone (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) where
  pt := circleModule
  ι :=
    { app := descCoconeLeg G z
      naturality := by
        intro i i' p
        ext x
        -- `z.property` for the morphism `p.unop : i'.unop ⟶ i.unop`, viewed as an
        -- equality of layer characters (Pontryagin duals).
        have hz2 : PontryaginDual.map
              (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map p))
              (dualEltOp G z i') = dualEltOp G z i := z.property p.unop
        have hz' := DFunLike.congr_fun hz2 (Multiplicative.ofAdd x)
        simp only [PontryaginDual.map_apply, layerHomToMulCont_apply, toAdd_ofAdd] at hz'
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          ModuleCat.hom_comp, LinearMap.comp_apply, descCoconeLeg_apply]
        exact congrArg Additive.ofMul hz' }

/-- The descent character `H²(G, ℤ) → Additive Circle` induced by a limit element
`z` via the colimit universal property (`colimit.desc`), transported along the
`eqToHom : H²(G, ℤ) ≅ colimit`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
noncomputable def descHom
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :
    hTwoProfiniteZ G ⟶ circleModule :=
  eqToHom (hTwoProfiniteZ_eq_colimit G) ≫
    colimit.desc (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2) (descCocone G z)

omit [TotallyDisconnectedSpace G] in
theorem descHom_colimitLayerιHom
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (U : OpenNormalSubgroup G)
    (x : ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))) :
    (descHom G z).hom ((colimitLayerιHom G U).hom x)
      = Additive.ofMul ((dualElt G z U) (Multiplicative.ofAdd x)) := by
  rw [colimitLayerιHom, descHom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [eqToHom_hom_eqToHom_hom', ← ModuleCat.comp_apply, colimit.ι_desc]
  change (descCoconeLeg G z (op U)).hom x = _
  rw [descCoconeLeg_apply, dualEltOp_op]

open scoped ContinuousCohomology in
/-- The character of `H²(G, ℤ)` induced by a limit element `z`: the descent map
`descHom G z` read multiplicatively into `Circle` (continuous since the domain is
discrete). -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
noncomputable def descCharacter
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)) :=
  letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  haveI : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  { toMonoidHom :=
      (show ↥(hTwoProfiniteZ G) →+ Additive Circle
        from (descHom G z).hom.toAddMonoidHom).toMultiplicativeLeft
    continuous_toFun := continuous_of_discreteTopology }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem descCharacter_ofAdd
    (z : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
    (a : ↥(hTwoProfiniteZ G)) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    descCharacter G z (Multiplicative.ofAdd a) = Additive.toMul ((descHom G z).hom a) :=
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped ContinuousCohomology in
/-- The comparison map is **surjective**: every compatible family of layer
characters `z` is `finiteLayerPontryaginDualComparison G (descCharacter G z)`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
theorem finiteLayerPontryaginDualComparison_surjective :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    Function.Surjective (finiteLayerPontryaginDualComparison G) := by
  let : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  have : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  intro z
  refine ⟨descCharacter G z, ?_⟩
  apply Subtype.ext; funext U
  rw [finiteLayerPontryaginDualComparison_apply_val]
  change finiteLayerPontryaginDualLeg G U (descCharacter G z) = dualElt G z U
  refine PontryaginDual.ext (fun w => ?_)
  simp only [finiteLayerPontryaginDualLeg, PontryaginDual.map_apply, layerHomToMulCont_apply]
  rw [descCharacter_ofAdd, descHom_colimitLayerιHom, ofAdd_toAdd]
  rfl

open scoped ContinuousCohomology in
/-- **Pontryagin colimit→limit duality (statement).**  For a profinite group `G`,
the Pontryagin dual of the continuous cohomology `H²(G, ℤ)` (the filtered colimit
of the finite discrete layers `H²(G/U, ℤ)`) is topologically isomorphic to the
cofiltered limit of the layer duals `H²(G/U, ℤ)^∨`.  The underlying map is
`finiteLayerPontryaginDualComparison`; the proof (dual of a filtered colimit of
finite discrete groups is the cofiltered limit of the duals) is deferred to
`foundations-14-3-4-2-2`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark)
noncomputable def finiteLayerPontryaginDualEquiv :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    ContinuousMulEquiv (PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
      (ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :=
  letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
  haveI : DiscreteTopology ↥(hTwoProfiniteZ G) := ⟨rfl⟩
  -- Both sides are compact Hausdorff (LHS: Pontryagin dual of a discrete group;
  -- RHS: a `ProfiniteGrp` limit), so the continuous group bijection
  -- `finiteLayerPontryaginDualComparison` is automatically a homeomorphism.
  { Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _
        ⟨finiteLayerPontryaginDualComparison_injective G,
         finiteLayerPontryaginDualComparison_surjective G⟩)
      (finiteLayerPontryaginDualComparison G).continuous_toFun with
    map_mul' := (finiteLayerPontryaginDualComparison G).map_mul' }

omit [TotallyDisconnectedSpace G] in
/-- The `U`-component of `finiteLayerPontryaginDualEquiv` is the `U`-leg — the API at the intended
unfolding point of the definition (its underlying map is `finiteLayerPontryaginDualComparison`). -/
theorem finiteLayerPontryaginDualEquiv_apply_val
    (χ : letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
      PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
    (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    (finiteLayerPontryaginDualEquiv G χ).val U = finiteLayerPontryaginDualLeg G U χ :=
  rfl

end ContinuousCohomology
